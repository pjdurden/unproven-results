-- @@ Hyp
/-!
Swampland de Sitter conjecture (Obied–Ooguri–Spodyneiko–Vafa 2018), qualitative form.

A `World` is the low-energy effective field theory (EFT) of a theory of quantum gravity:
`n` real scalar fields with a flat field-space metric, a scalar potential `V` (in Planck
units with reduced Planck mass `Mpl`), minimally coupled to Einstein gravity in a flat
FRW universe. The fields also record one cosmological background solution `φ(t), H(t)`.
These fields satisfy the Klein–Gordon equations and the Friedmann constraint.
They are modelling assumptions only. They say nothing about de Sitter vacua.

The hypothesis says there is no metastable de Sitter vacuum: no point of field space is a
local minimum of `V` with strictly positive vacuum energy. Any positive potential energy
must therefore roll.
-/

/-- Low-energy EFT of a quantum-gravity theory: scalar fields plus gravity, together with
one FRW background solution. -/
structure World : Type where
  /-- number of real scalar fields (moduli) -/
  n : ℕ
  /-- scalar potential on field space `ℝⁿ` (flat metric) -/
  V : (Fin n → ℝ) → ℝ
  V_smooth : ContDiff ℝ 2 V
  /-- reduced Planck mass -/
  Mpl : ℝ
  Mpl_pos : 0 < Mpl
  /-- a homogeneous cosmological field trajectory -/
  φ : ℝ → Fin n → ℝ
  /-- Hubble rate along that trajectory -/
  H : ℝ → ℝ
  φ_smooth : ContDiff ℝ 2 φ
  /-- Klein–Gordon equations in FRW: `φᵢ'' + 3 H φᵢ' + ∂ᵢV(φ) = 0` -/
  KG : ∀ t (i : Fin n),
    deriv (deriv (fun s => φ s i)) t + 3 * H t * deriv (fun s => φ s i) t
      + fderiv ℝ V (φ t) (Pi.single i 1) = 0
  /-- Friedmann constraint: `3 Mpl² H² = ½ |φ'|² + V(φ)` -/
  friedmann : ∀ t,
    3 * Mpl ^ 2 * H t ^ 2 = (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2 + V (φ t)

/-- No metastable de Sitter vacuum: no local minimum of the potential has positive
vacuum energy. -/
def Hypothesis (w : World) : Prop :=
  ¬ ∃ p : Fin w.n → ℝ, IsLocalMin w.V p ∧ 0 < w.V p

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 0, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 0,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  rintro ⟨p, _, hp⟩
  simp at hp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  simp only [Hypothesis, not_not]
  exact ⟨0, isLocalMin_const, by norm_num⟩

-- @@ Stmt
/-- De Sitter equilibria are unstable: whenever the background field is momentarily at rest
and unaccelerated while the universe expands or contracts (`H ≠ 0`), the field sits at a
critical point of `V` with vacuum energy `3 Mpl² H²`, and arbitrarily close to it there are
field values of strictly lower potential energy. -/
def Result (w : World) : Prop :=
  ∀ t₀ : ℝ, w.H t₀ ≠ 0 →
    (∀ i, deriv (fun s => w.φ s i) t₀ = 0 ∧ deriv (deriv (fun s => w.φ s i)) t₀ = 0) →
      w.V (w.φ t₀) = 3 * w.Mpl ^ 2 * w.H t₀ ^ 2 ∧
      fderiv ℝ w.V (w.φ t₀) = 0 ∧
      ∀ ε > 0, ∃ q, dist q (w.φ t₀) < ε ∧ w.V q < w.V (w.φ t₀)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw t₀ hH hrest
  -- Step 1: Klein–Gordon gives vanishing directional derivatives along basis vectors
  have hcrit : ∀ i, fderiv ℝ w.V (w.φ t₀) (Pi.single i 1) = 0 := by
    intro i
    have h := w.KG t₀ i
    rw [(hrest i).2, (hrest i).1] at h
    simpa using h
  -- Step 2: the full derivative vanishes
  have hzero_app : ∀ x, fderiv ℝ w.V (w.φ t₀) x = 0 := by
    intro x
    have hx : x = ∑ i, x i • (Pi.single i (1:ℝ) : Fin w.n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp [hcrit]
  have hzero : fderiv ℝ w.V (w.φ t₀) = 0 :=
    ContinuousLinearMap.ext (fun x => by rw [hzero_app x, ContinuousLinearMap.zero_apply])
  -- Step 3: Friedmann constraint with vanishing kinetic energy
  have hsum : (∑ i, (deriv (fun s => w.φ s i) t₀) ^ 2) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [(hrest i).1]; ring)
  have hf := w.friedmann t₀
  rw [hsum] at hf
  have hV : w.V (w.φ t₀) = 3 * w.Mpl ^ 2 * w.H t₀ ^ 2 := by linarith
  -- Step 4: positivity of the vacuum energy
  have hH2 : 0 < w.H t₀ ^ 2 := by
    have := mul_self_pos.mpr hH
    nlinarith
  have hM2 : 0 < w.Mpl ^ 2 := by
    have := w.Mpl_pos
    positivity
  have hprod : 0 < 3 * w.Mpl ^ 2 * w.H t₀ ^ 2 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) hM2) hH2
  have hVpos : 0 < w.V (w.φ t₀) := by linarith
  refine ⟨hV, hzero, ?_⟩
  -- Step 5: the hypothesis forbids a local minimum here
  intro ε hε
  by_contra hcon
  push_neg at hcon
  have hmin : IsLocalMin w.V (w.φ t₀) := by
    show ∀ᶠ y in nhds (w.φ t₀), w.V (w.φ t₀) ≤ w.V y
    exact Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun y hy => hcon y hy⟩
  exact hw ⟨w.φ t₀, hmin, hVpos⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  obtain ⟨_, _, h3⟩ := h 0 (by show (1:ℝ) ≠ 0; norm_num) (fun i => i.elim0)
  obtain ⟨q, _, hq⟩ := h3 1 one_pos
  simp at hq
