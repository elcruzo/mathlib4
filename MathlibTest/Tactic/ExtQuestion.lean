module
import Mathlib.Tactic.ExtQuestion
import Mathlib.Data.Set.Defs

/-!
Each `ext?` example closes the goals it leaves, after checking them with `guard_target`. The next
example runs the suggested text by hand on the same goal and checks the same goals, so the
suggestion is tested by something other than `ext?`'s own check.
-/

variable {α β γ δ : Type}

/-! The example from the issue -/

/-- info: Try this:
  [apply] refine funext fun x ↦ funext fun y ↦ ?_ -/
#guard_msgs in
example (f g : α → β → γ) (h : ∀ x y, f x y = g x y) : f = g := by
  ext? x y
  guard_target =ₛ f x y = g x y
  exact h x y

example (f g : α → β → γ) (h : ∀ x y, f x y = g x y) : f = g := by
  refine funext fun x ↦ funext fun y ↦ ?_
  guard_target =ₛ f x y = g x y
  exact h x y

/-! Without patterns `ext` introduces inaccessible names, and so does the suggestion. -/

/-- info: Try this:
  [apply] refine funext fun _ ↦ funext fun _ ↦ ?_ -/
#guard_msgs in
example (f g : α → β → γ) (h : ∀ x y, f x y = g x y) : f = g := by
  ext?
  exact h ‹_› ‹_›

/-! Depth -/

/-- info: Try this:
  [apply] refine funext fun x ↦ ?_ -/
#guard_msgs in
example (f g : α → β → γ) (h : ∀ x, f x = g x) : f = g := by
  ext? x : 1
  guard_target =ₛ f x = g x
  exact h x

/-! Several goals -/

/-- info: Try this:
  [apply] refine Prod.ext ?_ ?_ -/
#guard_msgs in
example (p q : α × β) (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q := by
  ext?
  · guard_target =ₛ p.1 = q.1
    exact h₁
  · guard_target =ₛ p.2 = q.2
    exact h₂

/-- info: Try this:
  [apply] refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_) -/
#guard_msgs in
example (p q : (α → β) × (α → γ)) (h₁ : ∀ x, p.1 x = q.1 x) (h₂ : ∀ x, p.2 x = q.2 x) :
    p = q := by
  ext? x
  · guard_target =ₛ p.1 x = q.1 x
    exact h₁ x
  · guard_target =ₛ p.2 x = q.2 x
    exact h₂ x

/-! `rintro` patterns that `fun` cannot express -/

/--
info: Try this:
  [apply]
    refine funext ?_
    rintro ⟨a, b⟩
-/
#guard_msgs (whitespace := lax) in
example (f g : α × β → γ) (h : ∀ a b, f (a, b) = g (a, b)) : f = g := by
  ext? ⟨a, b⟩
  guard_target =ₛ f (a, b) = g (a, b)
  exact h a b

example (f g : α × β → γ) (h : ∀ a b, f (a, b) = g (a, b)) : f = g := by
  refine funext ?_
  rintro ⟨a, b⟩
  guard_target =ₛ f (a, b) = g (a, b)
  exact h a b

/--
info: Try this:
  [apply]
    refine funext ?_
    rintro (a | b)
-/
#guard_msgs (whitespace := lax) in
example (f g : α ⊕ β → γ) (h₁ : ∀ a, f (.inl a) = g (.inl a))
    (h₂ : ∀ b, f (.inr b) = g (.inr b)) : f = g := by
  ext? (a | b)
  · guard_target =ₛ f (.inl a) = g (.inl a)
    exact h₁ a
  · guard_target =ₛ f (.inr b) = g (.inr b)
    exact h₂ b

/-! A pattern, then more extensionality on the result -/

/--
info: Try this:
  [apply]
    refine funext ?_
    rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_
-/
#guard_msgs (whitespace := lax) in
example (f g : α × β → γ × δ) (h₁ : ∀ a b, (f (a, b)).1 = (g (a, b)).1)
    (h₂ : ∀ a b, (f (a, b)).2 = (g (a, b)).2) : f = g := by
  ext? ⟨a, b⟩
  · guard_target =ₛ (f (a, b)).1 = (g (a, b)).1
    exact h₁ a b
  · guard_target =ₛ (f (a, b)).2 = (g (a, b)).2
    exact h₂ a b

/--
info: Try this:
  [apply]
    refine funext ?_
    rintro ⟨a, b⟩
    refine funext fun _ ↦ ?_
-/
#guard_msgs (whitespace := lax) in
example (f g : α × β → γ → δ) (h : ∀ a b c, f (a, b) c = g (a, b) c) : f = g := by
  ext? ⟨a, b⟩
  exact h a b ‹_›

/-! The same pattern on several goals uses `<;>`; different steps use `<;> [t₁; t₂]`. -/

/-- info: Try this:
  [apply] refine Prod.ext (funext ?_) (funext ?_) <;> rintro ⟨a, b⟩ -/
#guard_msgs in
example (p q : (α × β → γ) × (α × β → δ)) (h₁ : ∀ a b, p.1 (a, b) = q.1 (a, b))
    (h₂ : ∀ a b, p.2 (a, b) = q.2 (a, b)) : p = q := by
  ext? ⟨a, b⟩
  · guard_target =ₛ p.1 (a, b) = q.1 (a, b)
    exact h₁ a b
  · guard_target =ₛ p.2 (a, b) = q.2 (a, b)
    exact h₂ a b

/--
info: Try this:
  [apply] refine Prod.ext (funext ?_) (funext ?_) <;>
    [(rintro ⟨a, b⟩; refine Prod.ext ?_ ?_); rintro ⟨a, b⟩]
-/
#guard_msgs (whitespace := lax) in
example (p q : (α × β → γ × δ) × (α × β → γ)) (h₁ : ∀ a b, (p.1 (a, b)).1 = (q.1 (a, b)).1)
    (h₂ : ∀ a b, (p.1 (a, b)).2 = (q.1 (a, b)).2) (h₃ : ∀ a b, p.2 (a, b) = q.2 (a, b)) :
    p = q := by
  ext? ⟨a, b⟩
  · guard_target =ₛ (p.1 (a, b)).1 = (q.1 (a, b)).1
    exact h₁ a b
  · guard_target =ₛ (p.1 (a, b)).2 = (q.1 (a, b)).2
    exact h₂ a b
  · guard_target =ₛ p.2 (a, b) = q.2 (a, b)
    exact h₃ a b

example (p q : (α × β → γ × δ) × (α × β → γ)) (h₁ : ∀ a b, (p.1 (a, b)).1 = (q.1 (a, b)).1)
    (h₂ : ∀ a b, (p.1 (a, b)).2 = (q.1 (a, b)).2) (h₃ : ∀ a b, p.2 (a, b) = q.2 (a, b)) :
    p = q := by
  refine Prod.ext (funext ?_) (funext ?_) <;>
    [(rintro ⟨a, b⟩; refine Prod.ext ?_ ?_); rintro ⟨a, b⟩]
  · guard_target =ₛ (p.1 (a, b)).1 = (q.1 (a, b)).1
    exact h₁ a b
  · guard_target =ₛ (p.1 (a, b)).2 = (q.1 (a, b)).2
    exact h₂ a b
  · guard_target =ₛ p.2 (a, b) = q.2 (a, b)
    exact h₃ a b

/-! Theorem arguments: explicit ones fixed by the goal are `_`; an implicit goal needs `@`. -/

structure T where
  n : Nat

@[ext] theorem T.ext' (x y : T) (h : x.n = y.n) : x = y := by cases x; cases y; cases h; rfl

/-- info: Try this:
  [apply] refine T.ext' _ _ ?_ -/
#guard_msgs in
example (x y : T) (h : x.n = y.n) : x = y := by
  ext?
  guard_target =ₛ x.n = y.n
  exact h

structure U where
  n : Nat

@[ext] theorem U.ext' {x y : U} {h : x.n = y.n} : x = y := by cases x; cases y; cases h; rfl

/-- info: Try this:
  [apply] refine @U.ext' _ _ ?_ -/
#guard_msgs in
example (x y : U) (h : x.n = y.n) : x = y := by
  ext?
  guard_target =ₛ x.n = y.n
  exact h

/-! Sets -/

/-- info: Try this:
  [apply] refine Set.ext fun x ↦ ?_ -/
#guard_msgs in
example (s t : Set α) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext? x
  guard_target =ₛ x ∈ s ↔ x ∈ t
  exact h x

/-! The goal mentions another goal `?n`. Checking the suggestion must not assign `?n`. -/

/-- info: Try this:
  [apply] refine funext fun x ↦ ?_ -/
#guard_msgs in
example (k : Nat) : ∃ n : Nat, (fun _ : Nat ↦ n + 0) = fun _ ↦ n := by
  refine ⟨?n, ?h⟩
  case h =>
    ext? x
    exact Nat.add_zero _
  case n => exact k

/-! Unused patterns are reported as for `ext`. -/

/--
warning: `ext?` did not consume the patterns `y`

Note: This linter can be disabled with `set_option linter.unusedRCasesPattern false`
---
info: Try this:
  [apply] refine funext fun x ↦ ?_
-/
#guard_msgs in
example (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  ext? x y
  exact h x

/-! When the replacement leaves other goals than `ext`, `ext?` warns and suggests nothing. Here
core `ext x rfl` returns a goal it has already assigned and drops its subgoal, so the kernel rejects
the proof (lean4#16997); the replacement keeps that subgoal. -/

/--
warning: `ext?` did not consume the patterns `rfl`

Note: This linter can be disabled with `set_option linter.unusedRCasesPattern false`
---
warning: `ext?` found no replacement: it leaves different goals than `ext`:
    refine funext ?_
    rintro x
`ext` leaves 0 goals (it also returned 1 goal that is already assigned)
the replacement leaves 1 goal:
  α β γ δ : Type
  f g : Nat → Nat → Nat
  x : Nat
  ⊢ f x = g x
---
error: (kernel) declaration has metavariables '_private.MathlibTest.Tactic.ExtQuestion.0._example'
-/
#guard_msgs in
example (f g : Nat → Nat → Nat) : f = g := by
  ext? x rfl

/-! Failures are those of `ext`. -/

/--
error: No applicable extensionality theorem found for type
  Nat

Note: Extensionality theorems can be registered by marking them with the `[ext]` attribute
-/
#guard_msgs in
example (a b : Nat) : a = b := by
  ext?
