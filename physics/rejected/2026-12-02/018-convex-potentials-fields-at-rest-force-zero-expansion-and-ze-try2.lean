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
/-- In a convex potential, any instant at which all fields are at rest (zero velocity and
zero acceleration) has zero Hubble rate and zero vacuum energy. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V →
    ∀ t : ℝ, (∀ i : Fin w.n, deriv (fun s => w.φ s i) t = 0 ∧
                deriv (deriv (fun s => w.φ s i)) t = 0) →
      w.H t = 0 ∧ w.V (w.φ t) = 0

-- @@ Proof
lemma clm_zero_of_partials {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ)
    (h : ∀ i, L (Pi.single i 1) = 0) (v : Fin n → ℝ) : L v = 0 := by
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp [h]

lemma convex_min_of_fderiv_zero {n : ℕ} (V : (Fin n → ℝ) → ℝ) (hd : Differentiable ℝ V)
    (hconv : ConvexOn ℝ Set.univ V) (p : Fin n → ℝ) (h0 : ∀ v, fderiv ℝ V p v = 0)
    (q : Fin n → ℝ) : V p ≤ V q := by
  have hc : HasDerivAt (fun s : ℝ => p + s • (q - p)) ((1:ℝ) • (q - p)) 0 :=
    ((hasDerivAt_id (0:ℝ)).smul_const (q - p)).const_add p
  have hVd : HasFDerivAt V (fderiv ℝ V p) (p + (0:ℝ) • (q - p)) := by
    simpa using (hd p).hasFDerivAt
  have hgd : HasDerivAt (fun s : ℝ => V (p + s • (q - p)))
      (fderiv ℝ V p ((1:ℝ) • (q - p))) 0 :=
    hVd.comp_hasDerivAt (0:ℝ) hc
  rw [h0] at hgd
  rw [hasDerivAt_iff_tendsto_slope] at hgd
  have ht : Filter.Tendsto (slope (fun s : ℝ => V (p + s • (q - p))) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hgd.mono_left (nhdsWithin_mono (0:ℝ)
      (fun x hx => Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hx).ne'))
  have hev : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0),
      slope (fun s : ℝ => V (p + s • (q - p))) 0 s ≤ V q - V p := by
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0:ℝ) < 1)))] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hs0' : 0 < s := hs0
    have hs1' : s < 1 := hs1
    have he : p + s • (q - p) = (1 - s) • p + s • q := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hcv := hconv.2 (Set.mem_univ p) (Set.mem_univ q)
      (by linarith : (0:ℝ) ≤ 1 - s) hs0'.le (by ring : (1 - s) + s = 1)
    simp only [smul_eq_mul] at hcv
    rw [slope_def_field, div_le_iff₀ (by linarith : (0:ℝ) < s - 0)]
    simp only [zero_smul, add_zero, sub_zero, he]
    nlinarith [hcv]
  have := le_of_tendsto ht hev
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw hconv t hrest
  have hgrad : ∀ i, fderiv ℝ w.V (w.φ t) (Pi.single i 1) = 0 := by
    intro i
    have h := w.KG t i
    rw [(hrest i).1, (hrest i).2] at h
    simpa using h
  have hd : Differentiable ℝ w.V :=
    w.V_smooth.differentiable (by first | norm_num | simp | exact two_ne_zero)
  have hzero : ∀ v, fderiv ℝ w.V (w.φ t) v = 0 := clm_zero_of_partials _ hgrad
  have hmin : IsLocalMin w.V (w.φ t) :=
    Filter.Eventually.of_forall
      (fun q => convex_min_of_fderiv_zero w.V hd hconv (w.φ t) hzero q)
  have hV : w.V (w.φ t) ≤ 0 := by
    by_contra hpos
    exact hw ⟨w.φ t, hmin, not_le.mp hpos⟩
  have hf := w.friedmann t
  have hs : ∑ i, (deriv (fun s => w.φ s i) t) ^ 2 = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [(hrest i).1]; ring)
  rw [hs] at hf
  have hM : 0 < w.Mpl ^ 2 := pow_pos w.Mpl_pos 2
  have hnn : 0 ≤ 3 * w.Mpl ^ 2 * w.H t ^ 2 := by positivity
  have hV0 : w.V (w.φ t) = 0 := by linarith
  refine ⟨?_, hV0⟩
  have h3 : 3 * w.Mpl ^ 2 * w.H t ^ 2 = 0 := by linarith
  have hpos3 : 0 < 3 * w.Mpl ^ 2 := mul_pos (by norm_num) hM
  have hH2 : w.H t ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left (ne_of_gt hpos3)
  exact (pow_eq_zero_iff two_ne_zero).mp hH2

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 1, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ _ => by simp,
            friedmann := fun _ => by norm_num }, ?_⟩
  intro h
  have h1 := (h (convexOn_const 3 convex_univ) 0 (fun i => ⟨by simp, by simp⟩)).1
  norm_num at h1
