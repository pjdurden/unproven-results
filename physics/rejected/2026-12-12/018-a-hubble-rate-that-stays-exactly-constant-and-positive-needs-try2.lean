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
/-- Eternal exact de Sitter expansion (constant positive Hubble rate) forces the fields to be
frozen at a critical point of the potential, with vacuum energy `3 Mpl² H₀²`, and that point
is not a local minimum: the de Sitter phase sits on a hilltop or saddle. -/
def Result (w : World) : Prop :=
  ∀ H0 : ℝ, 0 < H0 → (∀ t, w.H t = H0) →
    (∀ t, w.φ t = w.φ 0) ∧
    (∀ i, fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0) ∧
    w.V (w.φ 0) = 3 * w.Mpl ^ 2 * H0 ^ 2 ∧
    ¬ IsLocalMin w.V (w.φ 0)

-- @@ Proof
lemma clm_apply_sum {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : Fin n → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc L v = L (∑ i, v i • (Pi.single i (1:ℝ) : Fin n → ℝ)) := congrArg L hv
    _ = ∑ i, v i * L (Pi.single i 1) := by simp [map_sum, map_smul, smul_eq_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp H0 hH0 hH
  have hc : ∀ i, ContDiff ℝ 2 (fun s => w.φ s i) := fun i => contDiff_pi.mp w.φ_smooth i
  have hd1 : ∀ i, Differentiable ℝ (fun s => w.φ s i) :=
    fun i => (hc i).differentiable (by norm_num)
  have hd2 : ∀ i, Differentiable ℝ (deriv (fun s => w.φ s i)) :=
    fun i => (hc i).differentiable_deriv_two
  have hVd : Differentiable ℝ w.V := w.V_smooth.differentiable (by norm_num)
  -- Step 1-3: the velocity vanishes
  have hvel : ∀ t i, deriv (fun s => w.φ s i) t = 0 := by
    intro t
    have hφ' : HasDerivAt w.φ (fun i => deriv (fun s => w.φ s i) t) t :=
      hasDerivAt_pi.mpr (fun i => (hd1 i t).hasDerivAt)
    have hVφ : HasDerivAt (fun y => w.V (w.φ y))
        (fderiv ℝ w.V (w.φ t) (fun i => deriv (fun s => w.φ s i) t)) t :=
      HasFDerivAt.comp_hasDerivAt (f := w.φ) (x := t) (hVd (w.φ t)).hasFDerivAt hφ'
    have hsq : ∀ i, HasDerivAt (fun s => (deriv (fun s' => w.φ s' i) s) ^ 2)
        (deriv (deriv (fun s' => w.φ s' i)) t * deriv (fun s' => w.φ s' i) t
          + deriv (fun s' => w.φ s' i) t * deriv (deriv (fun s' => w.φ s' i)) t) t := by
      intro i
      have h := (hd2 i t).hasDerivAt
      have e : (fun s => (deriv (fun s' => w.φ s' i) s) ^ 2)
          = (fun s => deriv (fun s' => w.φ s' i) s * deriv (fun s' => w.φ s' i) s) := by
        funext s; ring
      rw [e]; exact h.mul h
    have hkin0 : HasDerivAt (fun y => ∑ i, (deriv (fun s' => w.φ s' i) y) ^ 2)
        (∑ i, (deriv (deriv (fun s' => w.φ s' i)) t * deriv (fun s' => w.φ s' i) t
          + deriv (fun s' => w.φ s' i) t * deriv (deriv (fun s' => w.φ s' i)) t)) t := by
      have hs := HasDerivAt.sum (u := Finset.univ) (fun i _ => hsq i)
      have e : (fun y => ∑ i, (deriv (fun s' => w.φ s' i) y) ^ 2)
          = ∑ i : Fin w.n, (fun s => (deriv (fun s' => w.φ s' i) s) ^ 2) := by
        funext y
        first
          | (rw [Finset.sum_apply]; done)
          | simp [Finset.sum_apply]
      rw [e]; exact hs
    have hkin := hkin0.div_const 2
    have hρ : HasDerivAt
        (fun y => (∑ i, (deriv (fun s' => w.φ s' i) y) ^ 2) / 2 + w.V (w.φ y))
        ((∑ i, (deriv (deriv (fun s' => w.φ s' i)) t * deriv (fun s' => w.φ s' i) t
          + deriv (fun s' => w.φ s' i) t * deriv (deriv (fun s' => w.φ s' i)) t)) / 2
          + fderiv ℝ w.V (w.φ t) (fun i => deriv (fun s => w.φ s i) t)) t :=
      hkin.add hVφ
    have h0 : HasDerivAt
        (fun y => (∑ i, (deriv (fun s' => w.φ s' i) y) ^ 2) / 2 + w.V (w.φ y)) 0 t := by
      have e : (fun y => (∑ i, (deriv (fun s' => w.φ s' i) y) ^ 2) / 2 + w.V (w.φ y))
          = fun _ => 3 * w.Mpl ^ 2 * H0 ^ 2 := by
        funext s
        have := w.friedmann s
        rw [hH s] at this
        exact this.symm
      rw [e]; exact hasDerivAt_const t _
    have hzero : (∑ i, (deriv (deriv (fun s' => w.φ s' i)) t * deriv (fun s' => w.φ s' i) t
          + deriv (fun s' => w.φ s' i) t * deriv (deriv (fun s' => w.φ s' i)) t)) / 2
        + fderiv ℝ w.V (w.φ t) (fun i => deriv (fun s => w.φ s i) t) = 0 := hρ.unique h0
    have hexp : fderiv ℝ w.V (w.φ t) (fun i => deriv (fun s => w.φ s i) t)
        = ∑ i, deriv (fun s => w.φ s i) t * fderiv ℝ w.V (w.φ t) (Pi.single i 1) :=
      clm_apply_sum _ _
    have hk : ∀ i, fderiv ℝ w.V (w.φ t) (Pi.single i 1)
        = -(deriv (deriv (fun s => w.φ s i)) t) - 3 * H0 * deriv (fun s => w.φ s i) t := by
      intro i
      have := w.KG t i
      rw [hH t] at this
      linarith
    have hsum : ∑ i, (deriv (fun s => w.φ s i) t) ^ 2 * (3 * H0) = 0 := by
      have e : ∑ i, (deriv (fun s => w.φ s i) t) ^ 2 * (3 * H0)
          = -((∑ i, (deriv (deriv (fun s => w.φ s i)) t * deriv (fun s => w.φ s i) t
                + deriv (fun s => w.φ s i) t * deriv (deriv (fun s => w.φ s i)) t)) / 2
              + ∑ i, deriv (fun s => w.φ s i) t
                  * fderiv ℝ w.V (w.φ t) (Pi.single i 1)) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hk i]; ring
      rw [e, ← hexp]
      linarith [hzero]
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (sq_nonneg (deriv (fun s => w.φ s j) t))
        (by linarith : (0:ℝ) ≤ 3 * H0))).mp hsum i (Finset.mem_univ i)
    have h3 : (3 * H0) ≠ 0 := (by linarith : (0:ℝ) < 3 * H0).ne'
    rcases mul_eq_zero.mp hi with h | h
    · simpa using h
    · exact absurd h h3
  -- Step 3: the fields are frozen
  have hfrozen : ∀ t, w.φ t = w.φ 0 := by
    intro t
    funext i
    exact is_const_of_deriv_eq_zero (hd1 i) (fun s => hvel s i) t 0
  -- Step 4: critical point
  have hcrit : ∀ i, fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0 := by
    intro i
    have hdz : deriv (fun s => w.φ s i) = fun _ => 0 := funext (fun s => hvel s i)
    have := w.KG 0 i
    rw [hdz] at this
    simpa using this
  -- Step 5: positive vacuum energy
  have hval : w.V (w.φ 0) = 3 * w.Mpl ^ 2 * H0 ^ 2 := by
    have := w.friedmann 0
    have hs : ∑ i, (deriv (fun s => w.φ s i) 0) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [hvel 0 i])
    rw [hs, hH 0] at this
    linarith
  have hpos : 0 < w.V (w.φ 0) := by
    rw [hval]
    have := w.Mpl_pos
    positivity
  -- Step 6: not a minimum, by the hypothesis
  refine ⟨hfrozen, hcrit, hval, ?_⟩
  intro hmin
  exact hyp ⟨w.φ 0, hmin, hpos⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  exact (h 1 one_pos (fun _ => rfl)).2.2.2 isLocalMin_const
