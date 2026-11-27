/-- The Erdős–Ulam problem: there is a dense subset of the Euclidean plane
all of whose pairwise Euclidean distances are rational numbers. -/
def Hypothesis : Prop :=
  ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
    Dense S ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q : ℝ)