/-
Copyright (c) 2026 Ayomide Adekoya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ayomide Adekoya
-/
module

public meta import Lean.Elab.Tactic.Ext
public meta import Lean.Elab.Tactic.RCases
public meta import Lean.Meta.Tactic.TryThis
public import Batteries.Tactic.SeqFocus
public import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The `ext?` tactic

`ext? pat*` does what `ext pat*` does, and suggests tactics that do the same without searching for
`@[ext]` theorems, for example `refine funext fun x ↦ funext fun y ↦ ?_`. The suggestion names
every extensionality theorem that `ext` applied.

`ext?` runs `ext` and, separately, a copy of `ext`'s search that records which theorem it applied
to each goal and how it introduced variables. It prints that record as a `refine` term with `?_`
for the goals left open. Introductions that `fun` cannot express (patterns such as `⟨a, b⟩`,
`rfl` or `(a | b)`) become `rintro` steps, run on the right goals with `<;>`.

Before suggesting anything, `ext?` parses the printed text and runs it on the original goal. The
suggestion is shown only if this leaves exactly the goals `ext` leaves: same hypotheses, same
names, same targets, in the same order. (Without patterns `ext` introduces inaccessible names such
as `a✝`, which cannot be written in source; the suggestion uses `fun _ ↦`, whose names are also
inaccessible.) Otherwise `ext?` warns and shows no suggestion.
-/

public meta section

open Lean Meta Elab Tactic Term Parser.Tactic Lean.Elab.Tactic.Ext

namespace Mathlib.Tactic.ExtQuestion

/-- One argument of the theorem application that `apply` builds inside `ext`. -/
structure Arg where
  /-- Whether the binder is explicit. -/
  explicit : Bool
  /-- Whether this argument became a new goal (otherwise unification assigned it). -/
  hole : Bool
  deriving Inhabited

/-- What `ext` did to one goal. -/
inductive Step where
  /-- `ext` stopped: this goal is one of the goals `ext` leaves. -/
  | leaf
  /-- `ext` applied the theorem `lem`. `args` describes the application and `kids` are the steps
  for the new goals, in the order `ext` returns them. -/
  | ext (lem : Name) (args : Array Arg) (kids : Array Step)
  /-- No patterns were left, so `ext` ran `intros`, which introduced `n > 0` binders. -/
  | intros (n : Nat) (kid : Step)
  /-- `ext` ran `rintro pat`; `kids` are the steps for the goals `rintro` produced. -/
  | rintro (pat : TSyntax `rcasesPat) (kids : Array Step)
  deriving Inhabited

/-! ## Recording what `ext` does

`recExtN`, `recExt1` and `recIntros` follow `Lean.Elab.Tactic.Ext.withExtN`, `withExt1` and
`tryIntros` step for step, and build a `Step` instead of calling a continuation. If they ever drift
from `ext`, the check in `replacement` catches it and no suggestion is shown. -/

/-- Describe the arguments of `e = lem a₁ … aₙ`, built by `MVarId.apply` with new goals `gs`. -/
def argLayout (e : Expr) (gs : List MVarId) : MetaM (Name × Array Arg) := do
  let .const lem _ := e.getAppFn
    | throwError "expected `ext` to apply a theorem, got{indentExpr e}"
  let mut fnTy ← inferType e.getAppFn
  let mut out := #[]
  let mut holes := #[]
  for a in e.getAppArgs do
    let .forallE _ _ b bi ← whnf fnTy
      | throwError "unexpected type for `{.ofConstName lem}`"
    let hole := a.isMVar && gs.contains a.mvarId!
    if hole then holes := holes.push a.mvarId!
    out := out.push { explicit := bi.isExplicit, hole }
    fnTy := b.instantiate1 a
  unless holes.toList == gs do
    throwError "the new goals of `{.ofConstName lem}` are not arguments of the application"
  return (lem, out)

mutual

/-- Follows `Lean.Elab.Tactic.Ext.tryIntros`. -/
partial def recIntros (g : MVarId) (pats : List (TSyntax `rcasesPat)) (depth : Nat) :
    TermElabM Step := do
  match pats with
  | [] =>
    let (fvs, g) ← g.intros
    let s ← recExtN g [] depth false
    return if fvs.isEmpty then s else .intros fvs.size s
  | p :: ps =>
    unless (← g.withContext g.getType').isForall do return ← recExtN g pats depth false
    let gs ← RCases.rintro #[p] none g
    return .rintro p (← gs.toArray.mapM (recIntros · ps depth))

/-- Follows `Lean.Elab.Tactic.Ext.withExt1`; `depth` is passed on to `recExtN`. -/
partial def recExt1 (g : MVarId) (pats : List (TSyntax `rcasesPat)) (depth : Nat) :
    TermElabM Step := do
  let gs ← applyExtTheoremAt g
  let some e ← getExprMVarAssignment? g | throwError "`ext` did not assign the goal"
  let (lem, args) ← argLayout e gs
  return .ext lem args (← gs.toArray.mapM (recIntros · pats depth))

/-- Follows `Lean.Elab.Tactic.Ext.withExtN`. -/
partial def recExtN (g : MVarId) (pats : List (TSyntax `rcasesPat)) (depth : Nat)
    (failIfUnchanged : Bool) : TermElabM Step :=
  match depth with
  | 0 => pure .leaf
  | depth + 1 =>
    if failIfUnchanged then recExt1 g pats depth
    else try recExt1 g pats depth catch _ => pure .leaf

end

/-! ## Printing the record -/

/-- The binder `fun x ↦` that does what `rintro pat` does, if there is one. -/
def funBinder? (pat : TSyntax `rcasesPat) : Option Term :=
  match pat with
  | `(rcasesPat| _) => some (Unhygienic.run `(_))
  | `(rcasesPat| $x:ident) => if x.getId == `rfl then none else some x
  | _ => none

/-- Sequence tactics into one tactic, for use after `<;>`. -/
def seqTac (ts : Array (TSyntax `tactic)) : MetaM (TSyntax `tactic) :=
  match ts with
  | #[] => `(tactic| skip)
  | #[t] => pure t
  | ts => `(tactic| ($ts;*))

/-- Follow `head` by the tactics `conts[i]` for the `i`-th goal it produces. -/
def combine (head : TSyntax `tactic) (conts : Array (Array (TSyntax `tactic))) :
    MetaM (Array (TSyntax `tactic)) := do
  if conts.all (·.isEmpty) then return #[head]
  if let #[c] := conts then return #[head] ++ c
  let same := conts.all fun c => c.size == conts[0]!.size &&
    (c.zip conts[0]!).all fun (a, b) => a.raw.structEq b.raw
  if same then return #[← `(tactic| $head <;> $(← seqTac conts[0]!))]
  let conts ← conts.mapM seqTac
  return #[← `(tactic| $head <;> [$conts;*])]

/-- The `fun` binders for a run of introductions that `fun` can do (`intros`, `rintro x` and
`rintro _`), and the step after them. -/
partial def funChain (s : Step) (acc : Array Term) : Array Term × Step :=
  match s with
  | .intros n kid => funChain kid (acc ++ Array.replicate n (Unhygienic.run `(_)))
  | .rintro pat #[kid] =>
    match funBinder? pat with
    | some b => funChain kid (acc.push b)
    | none => (acc, s)
  | s => (acc, s)

/-- Merge `rintro p` followed by `rintro q` on the only resulting goal into `rintro p q`. -/
partial def rintroChain (s : Step) (acc : Array (TSyntax `rcasesPat)) :
    Array (TSyntax `rcasesPat) × Array Step :=
  match s with
  | .rintro pat #[kid@(.rintro ..)] => rintroChain kid (acc.push pat)
  | .rintro pat kids => (acc.push pat, kids)
  | s => (acc, #[s])

/-- The shortest name that refers to `lem` here. Local declarations count: in the proof of
`Matrix.IsHermitian.ext`, `ext` is that theorem, not `Matrix.ext`. -/
def identFor (lem : Name) : TermElabM Ident := do
  let names := [← unresolveNameGlobal lem, ← unresolveNameGlobal lem (fullNames := true)]
  for n in names do
    if let some (.const c _) ← try resolveId? (mkIdent n) catch _ => pure none then
      if c == lem then return mkIdent n
  return mkIdent (`_root_ ++ lem)

/-- `lem a₁ … aₙ`, with `kids` in place of the arguments that became goals, `_` for the other
explicit arguments, and `@` if an implicit argument became a goal. -/
def appTerm (lem : Name) (args : Array Arg) (kids : Array Term) : TermElabM Term := do
  let f ← identFor lem
  let useAt := args.any fun a => a.hole && !a.explicit
  let mut out : Array Term := #[]
  let mut i := 0
  for a in args do
    if a.hole then
      out := out.push kids[i]!
      i := i + 1
    else if useAt || a.explicit then
      out := out.push (← `(_))
  if useAt then `(@$f $out*)
  else if out.isEmpty then pure f
  else `($f $out*)

mutual

/-- The term to put in place of a goal that `ext` handled as in `s`, with `?_` for goals. The
state collects, for each `?_` in order, the tactics that must still run on that goal (none for a
goal that `ext` leaves). With `useFun`, introductions that `fun` can do are written as `fun`. -/
partial def termOf (useFun : Bool) (s : Step) :
    StateT (Array (Array (TSyntax `tactic))) TermElabM Term := do
  match s with
  | .leaf =>
    modify (·.push #[])
    `(?_)
  | .ext lem args kids => appTerm lem args (← kids.mapM (termOf useFun))
  | s =>
    let (bs, rest) := if useFun then funChain s #[] else (#[], s)
    if bs.isEmpty then
      modify (·.push (← scriptOf useFun s))
      `(?_)
    else
      `(fun $bs* ↦ $(← termOf useFun rest))

/-- Tactics that do to a single goal what `ext` did as in `s`. -/
partial def scriptOf (useFun : Bool) (s : Step) : TermElabM (Array (TSyntax `tactic)) := do
  match s with
  | .leaf => return #[]
  | .ext .. =>
    let (t, conts) ← (termOf useFun s).run #[]
    combine (← `(tactic| refine $t)) conts
  | .intros _ kid => return #[← `(tactic| intros)] ++ (← scriptOf useFun kid)
  | .rintro .. =>
    let (pats, kids) := rintroChain s #[]
    let pats ← pats.mapM fun p => `(rintroPat| $p:rcasesPat)
    combine (← `(tactic| rintro $pats*)) (← kids.mapM (scriptOf useFun))

end

/-! ## Checking the suggestion -/

/-- What two goals must share to count as the same goal: hypotheses (name, type, value) and target,
with the local context's free variables replaced by de Bruijn indices and universe levels
normalized. An inaccessible name (`a✝`)
counts only as inaccessible: it cannot be written in source, so `fun _ ↦` is as close as text gets
to the anonymous variables that `ext` introduces. -/
abbrev GoalKey := List (Option Name × Expr × Option Expr) × Expr

/-- `e` with every universe level normalized, so that `max (max u v) w` and `max u v w` agree. -/
def normLevels (e : Expr) : Expr :=
  e.replace fun
    | .sort l => some (.sort l.normalize)
    | .const n ls => some (.const n (ls.map (·.normalize)))
    | _ => none

/-- The `GoalKey` of `g`. This only reads the metavariable context: abstracting with
`mkForallFVars` instead would assign metavariables that occur in the goal (such as other goals). -/
def goalKey (g : MVarId) : MetaM GoalKey := g.withContext do
  let decls := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d
  let fvars := decls.map (·.toExpr)
  let mut hyps := #[]
  for h : i in [:decls.size] do
    let d := decls[i]
    let name := if d.userName.hasMacroScopes then none else some d.userName
    let ty := normLevels <| (← instantiateMVars d.type).abstractRange i fvars
    let val ← d.value?.mapM fun v => do
      return normLevels <| (← instantiateMVars v).abstractRange i fvars
    hyps := hyps.push (name, ty, val)
  return (hyps.toList, normLevels <| (← instantiateMVars (← g.getType)).abstract fvars)

/-- The unsolved goals among `gs`, as `GoalKey`s. -/
def goalKeys (gs : List MVarId) : MetaM (List GoalKey) := do
  (← gs.filterM fun g => return !(← g.isAssigned)).mapM goalKey

/-- The first place where `a` and `b` differ, if they do. -/
partial def firstDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  match a, b with
  | .app f x, .app g y => (firstDiff f g).orElse fun _ => firstDiff x y
  | .lam _ t x _, .lam _ u y _ | .forallE _ t x _, .forallE _ u y _ =>
    (firstDiff t u).orElse fun _ => firstDiff x y
  | .letE _ t v x _, .letE _ u w y _ =>
    (firstDiff t u).orElse fun _ => (firstDiff v w).orElse fun _ => firstDiff x y
  | .mdata _ x, .mdata _ y | .proj _ _ x, .proj _ _ y => firstDiff x y
  | _, _ => some (a, b)

/-- Where the goals `a` and `b`, of the same length, first differ. -/
def keyDiff (a b : List GoalKey) : MessageData :=
  let terms := (a.zip b).flatMap fun ((h₁, t₁), (h₂, t₂)) =>
    ((h₁.zip h₂).flatMap fun ((_, x, _), (_, y, _)) => [(x, y)]) ++ [(t₁, t₂)]
  match terms.findSome? fun (x, y) => firstDiff x y with
  | some (x, y) => m!"first difference: {x} vs {y}"
  | none => m!"they differ in hypothesis names or count"

/-- `n goal` or `n goals`. -/
def goalCount (n : Nat) : MessageData :=
  if n == 1 then m!"1 goal" else m!"{n} goals"

/-- The unsolved goals among `gs`, counted and printed now (a `MessageData` for goals would be
printed later, in another state). `ext` can return a goal that it has already assigned (core
`ext x rfl` does); such goals are only counted, since they are not goals anymore. -/
def showGoals (gs : List MVarId) : MetaM MessageData := do
  let unsolved ← gs.filterM fun g => return !(← g.isAssigned)
  let assigned := gs.length - unsolved.length
  let note := if assigned == 0 then m!"" else
    m!" (it also returned {goalCount assigned} that {if assigned == 1 then "is" else "are"} \
      already assigned)"
  if unsolved.isEmpty then return m!"{goalCount 0}{note}"
  return m!"{goalCount unsolved.length}{note}:\
    {indentD (.ofFormat (.joinSep (← unsolved.mapM ppGoal) "\n\n"))}"

/-- Parse `text` the way it will be pasted: as the tactic block of a `by`. -/
def parseTacticSeq (text : String) : CoreM Syntax := do
  let body := "\n".intercalate (text.splitOn "\n" |>.map ("  " ++ ·))
  match Parser.runParserCategory (← getEnv) `term s!"by\n{body}" with
  | .ok stx => pure stx[1]
  | .error e => throwError "cannot parse it: {e}"

/-- Print `seq`, parse the text the way it will be pasted, run it on `g` and check that it leaves
exactly the goals `extKeys` that `ext` leaves. -/
def check (g : MVarId) (seq : TSyntax ``tacticSeq) (extKeys : List GoalKey)
    (extShown : MessageData) : TacticM Unit := do
  let text := toString (← PrettyPrinter.ppCategory ``tacticSeq seq)
  setGoals [g]
  evalTactic (← parseTacticSeq text)
  let gs ← getUnsolvedGoals
  let keys ← goalKeys gs
  unless keys == extKeys do
    let diff := if keys.length == extKeys.length then m!"\n{keyDiff extKeys keys}" else m!""
    throwError "it leaves different goals than `ext`:{indentD text}\n\
      `ext` leaves {extShown}\nthe replacement leaves {← showGoals gs}{diff}"

/-- The replacement for `ext pats : depth` on `g` that passes `check`. The `fun` form comes first
(`refine funext fun x ↦ ?_`). Its binder types are elaborated from the theorem, and can differ from
the ones `ext` gets by `intro` (by a beta-redex, say), so the second form writes every
introduction as the `rintro` or `intros` that `ext` ran. -/
def replacement (g : MVarId) (pats : Array (TSyntax `rcasesPat)) (depth : Nat)
    (extKeys : List GoalKey) (extShown : MessageData) : TacticM (TSyntax ``tacticSeq) := do
  let s ← saveState
  let step ← g.withContext <| recExtN g pats.toList depth true
  s.restore
  let render (useFun : Bool) : TacticM (TSyntax ``tacticSeq) := do
    `(tacticSeq| $(← g.withContext <| scriptOf useFun step)*)
  let funForm ← render true
  let introForm ← render false
  try
    check g funForm extKeys extShown
    return funForm
  catch e =>
    if introForm.raw.structEq funForm.raw then throw e
    check g introForm extKeys extShown
    return introForm

end Mathlib.Tactic.ExtQuestion

open Mathlib.Tactic.ExtQuestion

/--
`ext? pat*` does what `ext pat*` does, and suggests tactics that do the same without searching for
`@[ext]` theorems, naming each extensionality theorem used:
```
example (f g : ℕ → ℕ → ℕ) : f = g := by
  ext? x y
  -- Try this: refine funext fun x ↦ funext fun y ↦ ?_
```
The suggestion is checked before it is shown: run on the original goal, it leaves exactly the goals
that `ext pat*` leaves. `ext? pat* : n` is `ext pat* : n`.
-/
syntax (name := extQuestion) "ext?" (colGt ppSpace rintroPat)* (" : " num)? : tactic

elab_rules : tactic
  | `(tactic| ext?%$tk $pats* $[: $n]?) => do
    let pats := RCases.expandRIntroPats pats
    let depth := n.map (·.getNat) |>.getD 100
    let g ← getMainGoal
    let s0 ← saveState
    let (used, gs) ← g.withContext <| extCore g pats.toList depth
    let extGoals := gs.toList.map (·.1)
    let extKeys ← goalKeys extGoals
    let extShown ← showGoals extGoals
    let sExt ← saveState
    s0.restore
    let r : Except Exception _ ←
      try pure (.ok (← replacement g pats depth extKeys extShown)) catch e => pure (.error e)
    sExt.restore (restoreInfo := true)
    replaceMainGoal extGoals
    if RCases.linter.unusedRCasesPattern.get (← getOptions) && used < pats.size then
      let unused := MessageData.andList <| pats[used...*].toList.map (m!"`{·}`")
      Linter.logLint RCases.linter.unusedRCasesPattern (mkNullNode pats[used...*].toArray)
        m!"`ext?` did not consume the patterns {unused}"
    match r with
    | .ok seq => TryThis.addSuggestion tk seq (origSpan? := ← getRef)
    | .error e => logWarningAt tk m!"`ext?` found no replacement: {e.toMessageData}"
