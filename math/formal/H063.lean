/-- Position on the circle of circumference one, at time `t`, of a runner with constant
speed `s` that starts at the origin at time zero. -/
def runnerPos (s t : ℝ) : UnitAddCircle := ((t * s : ℝ) : UnitAddCircle)

/-- Lonely runner conjecture: for any number `k` of runners with pairwise distinct constant
real speeds, starting together on the unit circle, each runner is at some time at (arc)
distance at least `1 / k` from all the others. -/
def Hypothesis : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℝ), Function.Injective v →
    ∀ i : Fin k, ∃ t : ℝ, 0 ≤ t ∧
      ∀ j : Fin k, j ≠ i →
        (1 : ℝ) / (k : ℝ) ≤ dist (runnerPos (v i) t) (runnerPos (v j) t)