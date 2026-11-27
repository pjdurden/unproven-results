/-- A Jordan curve in the Euclidean plane (identified with `ℂ`): the image of the
unit circle under a continuous injective map. -/
def IsJordanCurve (J : Set ℂ) : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = J

/-- `a, b, c, d` are the vertices, in counterclockwise order, of a nondegenerate square:
the side vector `b - a` is nonzero, and the other vertices are obtained from it by
rotation by a quarter turn. Every nondegenerate square in the plane arises this way. -/
def IsSquare4 (a b c d : ℂ) : Prop :=
  a ≠ b ∧ d - a = Complex.I * (b - a) ∧ c - b = Complex.I * (b - a)

/-- Inscribed square conjecture (Toeplitz): every Jordan curve in the plane contains
the four vertices of some nondegenerate square. -/
def Hypothesis : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J →
    ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J, IsSquare4 a b c d