import Mathlib

/-- An expression with one copy of the base at each leaf. -/
inductive ZhangLComplexity.Expr where
  | x
  | add (left right : ZhangLComplexity.Expr)
  | mul (left right : ZhangLComplexity.Expr)

def ZhangLComplexity.Expr.leaves : ZhangLComplexity.Expr → ℕ
  | .x => 1
  | .add left right => leaves left + leaves right
  | .mul left right => leaves left + leaves right

def ZhangLComplexity.value (l : ℕ) : ZhangLComplexity.Expr → ℕ
  | .x => l
  | .add left right => value l left + value l right
  | .mul left right => value l left * value l right

/-- The least number of copies needed to express a positive multiple of the base. -/
noncomputable def ZhangLComplexity.complexity (l n : ℕ) : ℕ :=
  sInf {k | ∃ e : ZhangLComplexity.Expr, e.leaves = k ∧ ZhangLComplexity.value l e = n}

/-- The positive multiples whose complexity increases by one at each multiplication by the base. -/
def ZhangLComplexity.stableSet (l : ℕ) : Set ℕ :=
  {n | 0 < n ∧ l ∣ n ∧ ∀ m : ℕ,
    ZhangLComplexity.complexity l (l ^ m * n) = m + ZhangLComplexity.complexity l n}

def wishpool_target_prop : Prop :=
  ∀ l : ℕ, 1 < l → ∀ n : ℕ, 0 < n → l ∣ n →
    ∃ m₀ : ℕ, l ^ m₀ * n ∈ ZhangLComplexity.stableSet l
