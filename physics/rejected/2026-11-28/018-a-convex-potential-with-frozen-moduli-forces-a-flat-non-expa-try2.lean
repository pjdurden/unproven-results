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
/-- Static de Sitter no-go for convex potentials: if the scalar potential is convex and the
cosmological background has frozen moduli, then the universe does not expand (`H ≡ 0`) and
the vacuum energy at the frozen point vanishes. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V → (∀ t, w.φ t = w.φ 0) →
    ∀ t, w.H t = 0 ∧ w.V (w.φ 0) = 0

-- @@ Proof
lemma convex_crit_min {n : ℕ} (V : (Fin n → ℝ) → ℝ) (hV : ConvexOn ℝ Set.univ V)
    (p : Fin n → ℝ) (hdiff : DifferentiableAt ℝ V p) (hz : ∀ d, fderiv ℝ V p d = 0)
    (y : Fin n → ℝ) : V p ≤ V y := by
  have hl : HasDerivAt (fun s : ℝ => p + s • (y - p)) (y - p) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (y - p)).const_add p
  have hg : HasDerivAt (fun s : ℝ => V (p + s • (y - p))) (fderiv ℝ V p (y - p)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) hdiff.hasFDerivAt hl (by simp)
  rw [hz] at hg
  have hT : Filter.Tendsto (slope (fun s : ℝ => V (p + s • (y - p))) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono _ (fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)))
  have hev : Filter.Eventually
      (fun s => slope (fun s : ℝ => V (p + s • (y - p))) 0 s ≤ V y - V p)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0:ℝ))
      (Iio_mem_nhds (one_pos : (0:ℝ) < 1))] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hs0' : (0:ℝ) < s := hs0
    have hs1' : s < 1 := hs1
    have hc := hV.2 (Set.mem_univ p) (Set.mem_univ y)
      (by linarith : (0:ℝ) ≤ 1 - s) hs0'.le (by ring)
    have e : (1 - s) • p + s • y = p + s • (y - p) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [e, smul_eq_mul, smul_eq_mul] at hc
    simp only [slope_def_field, zero_smul, add_zero, sub_zero]
    rw [div_le_iff₀ hs0']
    nlinarith [hc]
  exact sub_nonneg.mp (le_of_tendsto hT hev)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hconv hstat
  have hfun : ∀ i, (fun s => w.φ s i) = fun _ => w.φ 0 i :=
    fun i => funext fun s => by rw [hstat s]
  have hd1 : ∀ i t, deriv (fun s => w.φ s i) t = 0 := by
    intro i t
    rw [hfun i]
    exact deriv_const t _
  have hgrad : ∀ i, fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0 := by
    intro i
    have k := w.KG 0 i
    rw [hfun i] at k
    simpa using k
  have hzero : ∀ d : Fin w.n → ℝ, fderiv ℝ w.V (w.φ 0) d = 0 := by
    intro d
    have hd : d = ∑ i, d i • (Pi.single i (1:ℝ) : Fin w.n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hd, map_sum]
    simp [hgrad]
  have hdiff : DifferentiableAt ℝ w.V (w.φ 0) :=
    w.V_smooth.differentiable two_ne_zero _
  have hmin := convex_crit_min w.V hconv (w.φ 0) hdiff hzero
  have hloc : IsLocalMin w.V (w.φ 0) := Filter.Eventually.of_forall hmin
  have hV0 : w.V (w.φ 0) ≤ 0 := by
    by_contra hc
    exact hH ⟨w.φ 0, hloc, not_le.mp hc⟩
  intro t
  have hf : 3 * w.Mpl ^ 2 * w.H t ^ 2 = w.V (w.φ 0) := by
    have k := w.friedmann t
    rw [hstat t] at k
    simp only [hd1] at k
    have hs : (∑ i : Fin w.n, (0:ℝ) ^ 2) / 2 = 0 := by simp
    linarith
  have hMpl : 0 < w.Mpl ^ 2 := pow_pos w.Mpl_pos 2
  have hH2 : w.H t ^ 2 = 0 := by
    have h2 : 0 ≤ w.H t ^ 2 := sq_nonneg _
    have h3 : w.H t ^ 2 ≤ 0 := by
      by_contra hc
      have hc' : 0 < w.H t ^ 2 := not_le.mp hc
      nlinarith [mul_pos hMpl hc']
    linarith
  have hHt : w.H t = 0 := by simpa using hH2
  refine ⟨hHt, ?_⟩
  rw [hH2, mul_zero] at hf
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 1, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ _ => by simp,
            friedmann := fun _ => by norm_num }, ?_⟩
  intro hR
  have h := (hR (convexOn_const (3:ℝ) convex_univ) (fun _ => rfl) 0).1
  norm_num at h
