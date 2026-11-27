/-- A square integer matrix of order `n` with entries `1` and `-1` and
pairwise orthogonal rows. -/
def IsSignOrthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i i' : Fin n, i ≠ i' → ∑ j : Fin n, H i j * H i' j = 0

/-- Hadamard conjecture: for every positive integer `k` there is a Hadamard matrix
of order `4 * k`. -/
def Hypothesis : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsSignOrthogonal H