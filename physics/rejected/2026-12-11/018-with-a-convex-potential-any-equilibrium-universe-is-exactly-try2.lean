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
/-- In a world whose potential is convex, any equilibrium (frozen-field) cosmological
solution is exactly Minkowski: the Hubble rate vanishes and the vacuum energy is zero. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V →
    (∀ t, w.φ t = w.φ 0) →
    ∀ t, w.H t = 0 ∧ w.V (w.φ t) = 0

-- @@ Proof
lemma convex_line_min (g : ℝ → ℝ) (hg : HasDerivAt g 0 0)
    (hc : ∀ s : ℝ, 0 < s → s ≤ 1 → g s ≤ (1 - s) * g 0 + s * g 1) : g 0 ≤ g 1 := by
  by_contra hlt
  have hlt' : g 1 < g 0 := lt_of_not_ge hlt
  have hcpos : 0 < g 0 - g 1 := by linarith
  rw [hasDerivAt_iff_isLittleO] at hg
  have h2 := hg.def (show (0:ℝ) < (g 0 - g 1) / 2 by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h2
  have hs0 : (0:ℝ) < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hs1 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hsε : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  set s := min (ε / 2) (1 / 2) with hsdef
  have hd : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith
  have key := hball hd
  simp only [smul_zero, sub_zero, Real.norm_eq_abs] at key
  rw [abs_of_pos hs0] at key
  have hconv := hc s hs0 (by linarith)
  have hk := (abs_le.mp key).1
  have e2 : (g 0 - g 1) / 2 * s = (s * (g 0 - g 1)) / 2 := by ring
  have e1 : (1 - s) * g 0 + s * g 1 = g 0 - s * (g 0 - g 1) := by ring
  rw [e2] at hk
  rw [e1] at hconv
  have hp := mul_pos hs0 hcpos
  linarith

lemma convex_crit_min {n : ℕ} (V : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ)
    (hd : DifferentiableAt ℝ V p) (hconv : ConvexOn ℝ Set.univ V)
    (hcomp : ∀ i, fderiv ℝ V p (Pi.single i 1) = 0) (q : Fin n → ℝ) : V p ≤ V q := by
  have hzero : fderiv ℝ V p = 0 := by
    refine ContinuousLinearMap.ext (fun v => ?_)
    have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : Fin n → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [hcomp]
  have e0 : p + (0:ℝ) • (q - p) = p := by simp
  have e1 : p + (1:ℝ) • (q - p) = q := by simp
  have hline : HasDerivAt (fun s : ℝ => p + s • (q - p)) (q - p) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (q - p)).const_add p
  have hV' : HasFDerivAt V (0 : (Fin n → ℝ) →L[ℝ] ℝ) (p + (0:ℝ) • (q - p)) := by
    rw [e0, ← hzero]
    exact hd.hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => V (p + s • (q - p)))
      ((0 : (Fin n → ℝ) →L[ℝ] ℝ) (q - p)) 0 := by
    first
      | exact hV'.comp_hasDerivAt (0:ℝ) hline
      | exact hV'.comp_hasDerivAt hline
  have h3' : HasDerivAt (fun s : ℝ => V (p + s • (q - p))) 0 0 := by
    have hz : ((0 : (Fin n → ℝ) →L[ℝ] ℝ) (q - p)) = 0 := rfl
    rw [hz] at h3
    exact h3
  have hc : ∀ s : ℝ, 0 < s → s ≤ 1 →
      (fun s : ℝ => V (p + s • (q - p))) s ≤ (1 - s) * (fun s : ℝ => V (p + s • (q - p))) 0
        + s * (fun s : ℝ => V (p + s • (q - p))) 1 := by
    intro s hs0 hs1
    show V (p + s • (q - p)) ≤ (1 - s) * V (p + (0:ℝ) • (q - p))
        + s * V (p + (1:ℝ) • (q - p))
    have el : p + s • (q - p) = (1 - s) • p + s • q := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [e0, e1, el]
    have := hconv.2 (Set.mem_univ p) (Set.mem_univ q) (by linarith : (0:ℝ) ≤ 1 - s)
      hs0.le (by ring : 1 - s + s = 1)
    simp only [smul_eq_mul] at this
    exact this
  have h : V (p + (0:ℝ) • (q - p)) ≤ V (p + (1:ℝ) • (q - p)) :=
    convex_line_min (fun s : ℝ => V (p + s • (q - p))) h3' hc
  rw [e0, e1] at h
  exact h

lemma static_crit (w : World) (hstatic : ∀ t, w.φ t = w.φ 0) (i : Fin w.n) :
    fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0 := by
  have h := w.KG 0 i
  have h1 : (fun s => w.φ s i) = fun _ => w.φ 0 i := funext fun s => by rw [hstatic s]
  rw [h1] at h
  simpa using h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp
  unfold Result
  intro hconv hstatic t
  have hyp' : ¬ ∃ p : Fin w.n → ℝ, IsLocalMin w.V p ∧ 0 < w.V p := hyp
  have hdiff : DifferentiableAt ℝ w.V (w.φ 0) :=
    (w.V_smooth.differentiable (by norm_num)) _
  have hle := convex_crit_min w.V (w.φ 0) hdiff hconv (static_crit w hstatic)
  have hmin : IsLocalMin w.V (w.φ 0) :=
    (isMinOn_iff.mpr fun x _ => hle x).isLocalMin Filter.univ_mem
  have hVp : w.V (w.φ 0) ≤ 0 := not_lt.mp fun hpos => hyp' ⟨_, hmin, hpos⟩
  have hderiv : ∀ i, deriv (fun s => w.φ s i) t = 0 := by
    intro i
    rw [show (fun s => w.φ s i) = fun _ => w.φ 0 i from
      funext fun s => by rw [hstatic s]]
    exact deriv_const _ _
  have hsum : (∑ i, (deriv (fun s => w.φ s i) t) ^ 2) = 0 := by simp [hderiv]
  have h := w.friedmann t
  rw [hsum, zero_div, zero_add, hstatic t] at h
  have hM : 0 < 3 * w.Mpl ^ 2 := by have := w.Mpl_pos; positivity
  have hH2 : w.H t ^ 2 ≤ 0 := by
    by_contra hc
    have hc' : 0 < w.H t ^ 2 := lt_of_not_ge hc
    have := mul_pos hM hc'
    linarith
  have hsq : w.H t ^ 2 = 0 := le_antisymm hH2 (sq_nonneg _)
  have hHt : w.H t = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
  refine ⟨hHt, ?_⟩
  rw [hstatic t, ← h, hHt]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  have := (h (convexOn_const (3:ℝ) convex_univ) (fun _ => rfl) 0).1
  exact one_ne_zero this
