/-- Prime power conjecture: every finite projective plane has prime power order. -/
def Hypothesis : Prop :=
  ∀ (P L : Type) [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L],
    IsPrimePow (Configuration.ProjectivePlane.order P L)