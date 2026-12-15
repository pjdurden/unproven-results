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
/-- Kinetic energy of the scalar fields at time `t`. -/
def kin {n : ℕ} (φ : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2

/-- Equation of state `w = pressure / energy density = (K - V) / (K + V)`. -/
def eos {n : ℕ} (V : (Fin n → ℝ) → ℝ) (φ : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (kin φ t - V (φ t)) / (kin φ t + V (φ t))

/-- In a one-field universe, during any era of positive potential energy, if the equation of
state equals `-1` at two moments, then in between it is always `-1`, the field is frozen,
and the squared Hubble rate is constant. -/
def Result (w : World) : Prop :=
  w.n = 1 → ∀ t1 t2 : ℝ, t1 < t2 →
    (∀ t ∈ Set.Icc t1 t2, 0 < w.V (w.φ t)) →
    eos w.V w.φ t1 = -1 → eos w.V w.φ t2 = -1 →
    ∀ t ∈ Set.Icc t1 t2,
      eos w.V w.φ t = -1 ∧ w.φ t = w.φ t1 ∧ w.H t ^ 2 = w.H t1 ^ 2

-- @@ Proof
open Set Filter Topology

/-! ### Gronwall estimates -/

lemma gron (e e' : ℝ → ℝ) (K a b : ℝ) (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt e (e' t) t)
    (h : ∀ t ∈ Icc a b, e' t ≤ K * e t) (h0 : e a ≤ 0) : e b ≤ 0 := by
  have hp : ∀ t, HasDerivAt (fun x : ℝ => e x * Real.exp (-K * x))
      ((e' t - K * e t) * Real.exp (-K * t)) t := by
    intro t
    have a1 : HasDerivAt (fun x : ℝ => -K * x) (-K) t :=
      ((hasDerivAt_id' t).const_mul (-K)).congr_deriv (by ring)
    have a2 : HasDerivAt (fun x : ℝ => Real.exp (-K * x)) (Real.exp (-K * t) * (-K)) t :=
      a1.exp
    exact ((hd t).mul a2).congr_deriv (by ring)
  have anti : AntitoneOn (fun x : ℝ => e x * Real.exp (-K * x)) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t _ => (hp t).continuousAt.continuousWithinAt
    · exact fun t _ => (hp t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hp t).deriv]
      have h2 := h t (interior_subset ht)
      have h3 := mul_nonneg (by linarith : 0 ≤ K * e t - e' t) (Real.exp_pos (-K * t)).le
      nlinarith [h3]
  have h5 : e b * Real.exp (-K * b) ≤ e a * Real.exp (-K * a) :=
    anti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h6 : e a * Real.exp (-K * a) ≤ 0 := by
    nlinarith [mul_nonneg (neg_nonneg.2 h0) (Real.exp_pos (-K * a)).le]
  by_contra hc
  have hc' := not_le.1 hc
  have h7 := mul_pos hc' (Real.exp_pos (-K * b))
  linarith

lemma gron_left (e e' : ℝ → ℝ) (K a b : ℝ) (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt e (e' t) t)
    (h : ∀ t ∈ Icc a b, -(K * e t) ≤ e' t) (h0 : e b ≤ 0) : e a ≤ 0 := by
  have d : ∀ t, HasDerivAt (fun x : ℝ => e (-x)) (-e' (-t)) t := by
    intro t
    have hn : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
    exact (HasDerivAt.comp t (hd (-t)) hn).congr_deriv (by ring)
  have b1 : ∀ t ∈ Icc (-b) (-a), -e' (-t) ≤ K * e (-t) := by
    intro t ht
    have h1 := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  have h00 : e (-(-b)) ≤ 0 := by rw [neg_neg]; exact h0
  have r : e (-(-a)) ≤ 0 :=
    gron (fun x : ℝ => e (-x)) (fun x : ℝ => -e' (-x)) K (-b) (-a) (by linarith) d b1 h00
  rwa [neg_neg] at r

/-! ### The scalar argument -/

lemma core (U U1 f f1 f2 H : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hU : ∀ x, HasDerivAt U (U1 x) x)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (KG : ∀ t, f2 t + 3 * H t * f1 t + U1 (f t) = 0)
    (Fr : ∀ t, 3 * M ^ 2 * H t ^ 2 = (f1 t) ^ 2 / 2 + U (f t))
    (hno : ¬ ∃ x, IsLocalMin U x ∧ 0 < U x)
    (t1 t2 : ℝ) (h12 : t1 < t2) (hpos : ∀ t ∈ Icc t1 t2, 0 < U (f t))
    (h1 : f1 t1 = 0) (h2 : f1 t2 = 0) :
    ∀ t ∈ Icc t1 t2, f1 t = 0 ∧ f t = f t1 ∧ H t ^ 2 = H t1 ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have cf1 : Continuous f1 := continuous_iff_continuousAt.2 fun t => (hf1 t).continuousAt
  have cU : Continuous U := continuous_iff_continuousAt.2 fun t => (hU t).continuousAt
  obtain ⟨s, hs, hsmin⟩ := (isCompact_Icc (a := t1) (b := t2)).exists_isMinOn
    (nonempty_Icc.2 h12.le) (cU.comp cf).continuousOn
  have hmin : ∀ t ∈ Icc t1 t2, U (f s) ≤ U (f t) :=
    fun t ht => isMinOn_iff.1 hsmin t ht
  -- the field is at rest where the visited potential is lowest
  have hfs : f1 s = 0 := by
    by_cases e1 : s = t1
    · rw [e1]; exact h1
    by_cases e2 : s = t2
    · rw [e2]; exact h2
    have hs' : Icc t1 t2 ∈ 𝓝 s :=
      Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm e1)) (lt_of_le_of_ne hs.2 e2)
    by_cases hmax : ∀ t ∈ Icc t1 t2, f t ≤ f s
    · have ev : ∀ᶠ t in 𝓝 s, f t ≤ f s := by
        filter_upwards [hs'] with t ht
        exact hmax t ht
      have hl : IsLocalMax f s := ev
      exact hl.hasDerivAt_eq_zero (hf s)
    by_cases hmn : ∀ t ∈ Icc t1 t2, f s ≤ f t
    · have ev : ∀ᶠ t in 𝓝 s, f s ≤ f t := by
        filter_upwards [hs'] with t ht
        exact hmn t ht
      have hl : IsLocalMin f s := ev
      exact hl.hasDerivAt_eq_zero (hf s)
    exfalso
    simp only [not_forall, not_le] at hmax hmn
    obtain ⟨b, hb, hbs⟩ := hmax
    obtain ⟨a, ha, has⟩ := hmn
    have hsub : Icc (f a) (f b) ⊆ f '' Icc t1 t2 :=
      (isPreconnected_Icc.image f cf.continuousOn).Icc_subset
        (mem_image_of_mem f ha) (mem_image_of_mem f hb)
    have ev : ∀ᶠ y in 𝓝 (f s), U (f s) ≤ U y := by
      filter_upwards [Icc_mem_nhds has hbs] with y hy
      obtain ⟨t, ht, rfl⟩ := hsub hy
      exact hmin t ht
    exact hno ⟨f s, ev, hpos s hs⟩
  -- the excess energy and its rate of change
  have he : ∀ t, HasDerivAt (fun x : ℝ => f1 x * f1 x / 2 + U (f x) - U (f s))
      (-(3 * H t * (f1 t * f1 t))) t := by
    intro t
    have a1 : HasDerivAt (fun x : ℝ => f1 x * f1 x / 2)
        ((f2 t * f1 t + f1 t * f2 t) / 2) t := ((hf1 t).mul (hf1 t)).div_const 2
    have a2 : HasDerivAt (fun x : ℝ => U (f x)) (U1 (f t) * f1 t) t :=
      HasDerivAt.comp t (hU (f t)) (hf t)
    exact ((a1.add a2).sub_const (U (f s))).congr_deriv
      (by linear_combination (f1 t) * KG t)
  -- a bound on the Hubble rate from the Friedmann constraint
  have cE : Continuous (fun t : ℝ => (f1 t) ^ 2 / 2 + U (f t)) :=
    ((cf1.pow 2).div_const 2).add (cU.comp cf)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t1) (b := t2)).exists_bound_of_continuousOn
    cE.continuousOn
  have hM2 : 0 < M ^ 2 := by positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ t ∈ Icc t1 t2, -L ≤ 3 * H t ∧ 3 * H t ≤ L := by
    refine ⟨B / M ^ 2 + 3, fun t ht => ?_⟩
    have b1 : (f1 t) ^ 2 / 2 + U (f t) ≤ B := (le_abs_self _).trans (hB t ht)
    have b2 : 3 * H t ^ 2 ≤ B / M ^ 2 := by
      rw [le_div_iff₀ hM2]
      have := Fr t
      nlinarith [this, b1]
    constructor
    · nlinarith [sq_nonneg (2 * H t + 1), sq_nonneg (2 * H t - 1)]
    · nlinarith [sq_nonneg (2 * H t + 1), sq_nonneg (2 * H t - 1)]
  have hL0 : 0 ≤ L := by
    have := hL s hs
    linarith [this.1, this.2]
  have up : ∀ t ∈ Icc t1 t2, -(3 * H t * (f1 t * f1 t))
      ≤ (2 * L) * (f1 t * f1 t / 2 + U (f t) - U (f s)) := by
    intro t ht
    have q := hmin t ht
    have l := hL t ht
    have p1 := mul_nonneg (by linarith [l.1] : 0 ≤ 3 * H t + L) (mul_self_nonneg (f1 t))
    have p2 := mul_nonneg hL0 (sub_nonneg.2 q)
    nlinarith [p1, p2]
  have dn : ∀ t ∈ Icc t1 t2, -((2 * L) * (f1 t * f1 t / 2 + U (f t) - U (f s)))
      ≤ -(3 * H t * (f1 t * f1 t)) := by
    intro t ht
    have q := hmin t ht
    have l := hL t ht
    have p1 := mul_nonneg (by linarith [l.2] : 0 ≤ L - 3 * H t) (mul_self_nonneg (f1 t))
    have p2 := mul_nonneg hL0 (sub_nonneg.2 q)
    nlinarith [p1, p2]
  have es : f1 s * f1 s / 2 + U (f s) - U (f s) ≤ 0 := by
    rw [hfs]; linarith
  have rest : ∀ t ∈ Icc t1 t2, f1 t = 0 := by
    intro t ht
    have et : f1 t * f1 t / 2 + U (f t) - U (f s) ≤ 0 := by
      rcases le_total s t with h | h
      · exact gron (fun x : ℝ => f1 x * f1 x / 2 + U (f x) - U (f s))
          (fun x : ℝ => -(3 * H x * (f1 x * f1 x))) (2 * L) s t h he
          (fun x hx => up x ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩) es
      · exact gron_left (fun x : ℝ => f1 x * f1 x / 2 + U (f x) - U (f s))
          (fun x : ℝ => -(3 * H x * (f1 x * f1 x))) (2 * L) t s h he
          (fun x hx => dn x ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩) es
    have q := hmin t ht
    exact mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
  intro t ht
  have hconst : f t = f t1 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f1 h cf.continuousOn
        (fun x _ => hf x)
      have h0 : f1 c = 0 := rest c ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have h3 : (f t - f t1) / (t - t1) = 0 := hc'.symm.trans h0
      rcases div_eq_zero_iff.1 h3 with h4 | h4
      · linarith
      · exfalso; linarith
  refine ⟨rest t ht, hconst, ?_⟩
  have F1 := Fr t
  have F2 := Fr t1
  rw [rest t ht, hconst] at F1
  rw [h1] at F2
  have hne : 3 * M ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (F1.trans F2.symm)

/-! ### Passing between `Fin 1 → ℝ` and `ℝ` -/

lemma single_one (i : Fin 1) : (Pi.single i (1 : ℝ) : Fin 1 → ℝ) = fun _ => 1 := by
  funext j
  have h : j = i := Subsingleton.elim j i
  subst h
  simp

lemma line_deriv (V : (Fin 1 → ℝ) → ℝ) (hV : Differentiable ℝ V) (x : ℝ) (i : Fin 1) :
    HasDerivAt (fun y : ℝ => V (fun _ => y))
      (fderiv ℝ V (fun _ => x) (Pi.single i 1)) x := by
  rw [single_one i]
  have hc : HasDerivAt (fun y : ℝ => (fun _ : Fin 1 => y)) (fun _ => (1 : ℝ)) x :=
    hasDerivAt_pi.2 (fun _ => hasDerivAt_id' x)
  have hl : HasFDerivAt V (fderiv ℝ V (fun _ => x))
      ((fun y : ℝ => (fun _ : Fin 1 => y)) x) := (hV (fun _ => x)).hasFDerivAt
  exact hl.comp_hasDerivAt x hc

lemma eos_alg (K V : ℝ) (hK : 0 ≤ K) (hV : 0 < V) :
    (K - V) / (K + V) = -1 ↔ K = 0 := by
  have hne : K + V ≠ 0 := (by linarith : 0 < K + V).ne'
  rw [div_eq_iff hne]
  constructor <;> intro h <;> linarith

lemma eos_iff (V : (Fin 1 → ℝ) → ℝ) (φ : ℝ → Fin 1 → ℝ) (t : ℝ) (hv : 0 < V (φ t)) :
    eos V φ t = -1 ↔ deriv (fun s => φ s 0) t = 0 := by
  have hk : kin φ t = (deriv (fun s => φ s 0) t) ^ 2 / 2 := by
    unfold kin
    rw [Fin.sum_univ_one]
  unfold eos
  rw [hk, eos_alg _ _ (by positivity) hv]
  constructor
  · intro h
    have h2 : (deriv (fun s => φ s 0) t) ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 h2
  · intro h
    rw [h]; norm_num

lemma main1 (V : (Fin 1 → ℝ) → ℝ) (Vs : ContDiff ℝ 2 V) (M : ℝ) (hM : 0 < M)
    (φ : ℝ → Fin 1 → ℝ) (H : ℝ → ℝ) (φs : ContDiff ℝ 2 φ)
    (KG : ∀ t (i : Fin 1),
      deriv (deriv (fun s => φ s i)) t + 3 * H t * deriv (fun s => φ s i) t
        + fderiv ℝ V (φ t) (Pi.single i 1) = 0)
    (Fr : ∀ t, 3 * M ^ 2 * H t ^ 2
      = (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2 + V (φ t))
    (hyp : ¬ ∃ p : Fin 1 → ℝ, IsLocalMin V p ∧ 0 < V p)
    (t1 t2 : ℝ) (h12 : t1 < t2) (hpos : ∀ t ∈ Icc t1 t2, 0 < V (φ t))
    (h1 : eos V φ t1 = -1) (h2 : eos V φ t2 = -1) :
    ∀ t ∈ Icc t1 t2, eos V φ t = -1 ∧ φ t = φ t1 ∧ H t ^ 2 = H t1 ^ 2 := by
  have hφ : ∀ t, φ t = fun _ => φ t 0 := by
    intro t
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rfl
  have Vd : Differentiable ℝ V := Vs.differentiable (by norm_num)
  have fs : ContDiff ℝ 2 (fun s => φ s 0) := contDiff_pi.1 φs 0
  have fd : Differentiable ℝ (fun s => φ s 0) := fs.differentiable (by norm_num)
  have fs' : ContDiff ℝ (1 + 1) (fun s => φ s 0) := by
    rw [one_add_one_eq_two]; exact fs
  have fs1 : ContDiff ℝ 1 (deriv (fun s => φ s 0)) := (contDiff_succ_iff_deriv.1 fs').2.2
  have fd1 : Differentiable ℝ (deriv (fun s => φ s 0)) := fs1.differentiable (by norm_num)
  have hno : ¬ ∃ x : ℝ, IsLocalMin (fun y : ℝ => V (fun _ => y)) x
      ∧ 0 < (fun y : ℝ => V (fun _ => y)) x := by
    rintro ⟨x, hx, hx0⟩
    have hx' : ∀ᶠ y in 𝓝 x, V (fun _ => x) ≤ V (fun _ => y) := hx
    have ht : Tendsto (fun p : Fin 1 → ℝ => p 0) (𝓝 (fun _ => x)) (𝓝 x) :=
      (continuous_apply (0 : Fin 1)).tendsto (fun _ => x)
    have ev : ∀ᶠ p in 𝓝 (fun _ : Fin 1 => x), V (fun _ => x) ≤ V p := by
      filter_upwards [ht.eventually hx'] with p hp
      have e : (fun _ : Fin 1 => p 0) = p := by
        funext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        rfl
      have hp' : V (fun _ => x) ≤ V (fun _ : Fin 1 => p 0) := hp
      exact hp'.trans (le_of_eq (congrArg V e))
    exact hyp ⟨fun _ => x, ev, hx0⟩
  have KG' : ∀ t, deriv (deriv (fun s => φ s 0)) t + 3 * H t * deriv (fun s => φ s 0) t
      + (fun x : ℝ => fderiv ℝ V (fun _ => x) (Pi.single (0 : Fin 1) 1)) (φ t 0) = 0 := by
    intro t
    have h := KG t 0
    rw [hφ t] at h
    exact h
  have Fr' : ∀ t, 3 * M ^ 2 * H t ^ 2 = (deriv (fun s => φ s 0) t) ^ 2 / 2
      + (fun y : ℝ => V (fun _ => y)) (φ t 0) := by
    intro t
    have h := Fr t
    rw [Fin.sum_univ_one, hφ t] at h
    exact h
  have hpos' : ∀ t ∈ Icc t1 t2, 0 < (fun y : ℝ => V (fun _ => y)) (φ t 0) := by
    intro t ht
    have h := hpos t ht
    rw [hφ t] at h
    exact h
  have r1 := (eos_iff V φ t1 (hpos t1 (left_mem_Icc.2 h12.le))).1 h1
  have r2 := (eos_iff V φ t2 (hpos t2 (right_mem_Icc.2 h12.le))).1 h2
  have key := core (fun y : ℝ => V (fun _ => y))
    (fun x : ℝ => fderiv ℝ V (fun _ => x) (Pi.single (0 : Fin 1) 1))
    (fun s => φ s 0) (deriv (fun s => φ s 0)) (deriv (deriv (fun s => φ s 0))) H M hM
    (fun x => line_deriv V Vd x 0) (fun t => (fd t).hasDerivAt)
    (fun t => (fd1 t).hasDerivAt) KG' Fr' hno t1 t2 h12 hpos' r1 r2
  intro t ht
  obtain ⟨k1, k2, k3⟩ := key t ht
  refine ⟨(eos_iff V φ t (hpos t ht)).2 k1, ?_, k3⟩
  have k2' : φ t 0 = φ t1 0 := k2
  funext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  exact k2'

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w
  obtain ⟨n, V, Vs, M, hM, φ, H, φs, KG, Fr⟩ := w
  intro hyp hn
  have hn' : n = 1 := hn
  subst hn'
  intro t1 t2 h12 hpos h1 h2
  exact main1 V Vs M hM φ H φs KG Fr hyp t1 t2 h12 hpos h1 h2

/-! ### An exact oscillating solution in a well of positive energy -/

def uu (t : ℝ) : ℝ := Real.sinh t + Real.sin t
def vv (t : ℝ) : ℝ := Real.sinh t - Real.sin t
def uu1 (t : ℝ) : ℝ := Real.cosh t + Real.cos t
def vv1 (t : ℝ) : ℝ := Real.cosh t - Real.cos t

lemma duu (t : ℝ) : HasDerivAt uu (uu1 t) t :=
  (Real.hasDerivAt_sinh t).add (Real.hasDerivAt_sin t)

lemma dvv (t : ℝ) : HasDerivAt vv (vv1 t) t :=
  (Real.hasDerivAt_sinh t).sub (Real.hasDerivAt_sin t)

lemma duu1 (t : ℝ) : HasDerivAt uu1 (vv t) t :=
  ((Real.hasDerivAt_cosh t).add (Real.hasDerivAt_cos t)).congr_deriv (by unfold vv; ring)

lemma dvv1 (t : ℝ) : HasDerivAt vv1 (uu t) t :=
  ((Real.hasDerivAt_cosh t).sub (Real.hasDerivAt_cos t)).congr_deriv (by unfold uu; ring)

lemma sinh_big (t : ℝ) (ht : 3 < t) : 1 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 := Real.add_one_le_exp t
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma uu_pos (t : ℝ) (ht : 3 < t) : 0 < uu t := by
  unfold uu
  linarith [sinh_big t ht, Real.neg_one_le_sin t]

lemma vv_pos (t : ℝ) (ht : 3 < t) : 0 < vv t := by
  unfold vv
  linarith [sinh_big t ht, Real.sin_le_one t]

def g (t : ℝ) : ℝ := (Real.log (uu t) - Real.log (vv t)) / 2
def g1 (t : ℝ) : ℝ := (uu1 t / uu t - vv1 t / vv t) / 2
def g2 (t : ℝ) : ℝ :=
  (vv t / uu t - (uu1 t / uu t) ^ 2 - uu t / vv t + (vv1 t / vv t) ^ 2) / 2
def hh (t : ℝ) : ℝ := (uu1 t / uu t + vv1 t / vv t) / 2

lemma dg (t : ℝ) (ht : 3 < t) : HasDerivAt g (g1 t) t :=
  (((duu t).log (uu_pos t ht).ne').sub ((dvv t).log (vv_pos t ht).ne')).div_const 2

lemma dg1 (t : ℝ) (ht : 3 < t) : HasDerivAt g1 (g2 t) t := by
  have hu : uu t ≠ 0 := (uu_pos t ht).ne'
  have hv : vv t ≠ 0 := (vv_pos t ht).ne'
  have h := (((duu1 t).div (duu t) hu).sub ((dvv1 t).div (dvv t) hv)).div_const 2
  refine h.congr_deriv ?_
  unfold g2
  have e1 : (vv t * uu t - uu1 t * uu1 t) / uu t ^ 2 = vv t / uu t - (uu1 t / uu t) ^ 2 := by
    field_simp
  have e2 : (uu t * vv t - vv1 t * vv1 t) / vv t ^ 2 = uu t / vv t - (vv1 t / vv t) ^ 2 := by
    field_simp
  rw [e1, e2]
  ring

lemma g2_cont (t : ℝ) (ht : 3 < t) : ContinuousAt g2 t := by
  have hu : uu t ≠ 0 := (uu_pos t ht).ne'
  have hv : vv t ≠ 0 := (vv_pos t ht).ne'
  have cu := (duu t).continuousAt
  have cv := (dvv t).continuousAt
  have cu1 := (duu1 t).continuousAt
  have cv1 := (dvv1 t).continuousAt
  exact ((((cv.div cu hu).sub ((cu1.div cu hu).pow 2)).sub (cu.div cv hv)).add
    ((cv1.div cv hv).pow 2)).div_const 2

lemma exp_g (t : ℝ) (ht : 3 < t) : Real.exp (2 * g t) = uu t / vv t := by
  have e : 2 * g t = Real.log (uu t) - Real.log (vv t) := by unfold g; ring
  rw [e, Real.exp_sub, Real.exp_log (uu_pos t ht), Real.exp_log (vv_pos t ht)]

lemma exp_neg_g (t : ℝ) (ht : 3 < t) : Real.exp (-(2 * g t)) = vv t / uu t := by
  have e : -(2 * g t) = Real.log (vv t) - Real.log (uu t) := by unfold g; ring
  rw [e, Real.exp_sub, Real.exp_log (uu_pos t ht), Real.exp_log (vv_pos t ht)]

lemma KGg (t : ℝ) : g2 t + 2 * hh t * g1 t + (uu t / vv t - vv t / uu t) / 2 = 0 := by
  unfold g2 hh g1
  ring

lemma Frg (t : ℝ) (ht : 3 < t) :
    hh t ^ 2 = g1 t ^ 2 + (uu t / vv t + vv t / uu t) / 2 := by
  have hu : uu t ≠ 0 := (uu_pos t ht).ne'
  have hv : vv t ≠ 0 := (vv_pos t ht).ne'
  have k : uu1 t * vv1 t = (uu t ^ 2 + vv t ^ 2) / 2 := by
    unfold uu1 vv1 uu vv
    linear_combination Real.cosh_sq t - Real.sin_sq_add_cos_sq t
  have e1 : hh t ^ 2 - g1 t ^ 2 = (uu1 t / uu t) * (vv1 t / vv t) := by
    unfold hh g1
    ring
  have e2 : (uu1 t / uu t) * (vv1 t / vv t) = (uu t / vv t + vv t / uu t) / 2 := by
    rw [div_mul_div_comm, k, div_add_div _ _ hv hu, div_div, div_div,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

/-! Gluing a solution to its time reflection. -/

lemma glue (a b a' b' : ℝ → ℝ)
    (ha : ∀ s, 0 ≤ s → HasDerivAt a (a' s) s) (hb : ∀ s, s ≤ 0 → HasDerivAt b (b' s) s)
    (h0 : a 0 = b 0) (h0' : a' 0 = b' 0) (s : ℝ) :
    HasDerivAt (fun x : ℝ => if 0 ≤ x then a x else b x)
      (if 0 ≤ s then a' s else b' s) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have ev : (fun x : ℝ => if 0 ≤ x then a x else b x) =ᶠ[𝓝 s] b := by
      filter_upwards [Iio_mem_nhds h] with x hx
      have hx' : x < 0 := hx
      exact if_neg (not_le.2 hx')
    exact ((hb s h.le).congr_of_eventuallyEq ev).congr_deriv (if_neg (not_le.2 h)).symm
  · subst h
    have r : HasDerivWithinAt (fun x : ℝ => if 0 ≤ x then a x else b x) (a' 0) (Ici 0) 0 :=
      (ha 0 le_rfl).hasDerivWithinAt.congr (fun x hx => if_pos hx) (if_pos le_rfl)
    have l0 : ∀ x ∈ Iic (0 : ℝ), (fun x : ℝ => if 0 ≤ x then a x else b x) x = b x := by
      intro x hx
      have hx' : x ≤ 0 := hx
      rcases lt_or_eq_of_le hx' with h1 | h1
      · exact if_neg (not_le.2 h1)
      · rw [h1]
        exact (if_pos le_rfl).trans h0
    have l1 : HasDerivWithinAt (fun x : ℝ => if 0 ≤ x then a x else b x) (b' 0) (Iic 0) 0 :=
      (hb 0 le_rfl).hasDerivWithinAt.congr l0 (l0 0 (mem_Iic.2 le_rfl))
    have l : HasDerivWithinAt (fun x : ℝ => if 0 ≤ x then a x else b x) (a' 0) (Iic 0) 0 := by
      rw [h0']; exact l1
    have u := l.union r
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at u
    exact u.congr_deriv (if_pos le_rfl).symm
  · have ev : (fun x : ℝ => if 0 ≤ x then a x else b x) =ᶠ[𝓝 s] a := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      have hx' : 0 < x := hx
      exact if_pos hx'.le
    exact ((ha s h.le).congr_of_eventuallyEq ev).congr_deriv (if_pos h.le).symm

lemma shA (a : ℝ → ℝ) (d r s : ℝ) (h : HasDerivAt a d (r + s)) :
    HasDerivAt (fun x : ℝ => a (r + x)) d s := by
  have h2 : HasDerivAt (fun x : ℝ => r + x) 1 s := (hasDerivAt_id' s).const_add r
  exact (HasDerivAt.comp s h h2).congr_deriv (by ring)

lemma shS (a : ℝ → ℝ) (d r s : ℝ) (h : HasDerivAt a d (r - s)) :
    HasDerivAt (fun x : ℝ => a (r - x)) (-d) s := by
  have h2 : HasDerivAt (fun x : ℝ => r - x) (-1) s := (hasDerivAt_id' s).const_sub r
  exact (HasDerivAt.comp s h h2).congr_deriv (by ring)

def F0 (r s : ℝ) : ℝ := if 0 ≤ s then g (r + s) else g (r - s)
def F1 (r s : ℝ) : ℝ := if 0 ≤ s then g1 (r + s) else -g1 (r - s)
def F2 (r s : ℝ) : ℝ := if 0 ≤ s then g2 (r + s) else g2 (r - s)
def HH (r s : ℝ) : ℝ := if 0 ≤ s then 2 / 3 * hh (r + s) else -(2 / 3 * hh (r - s))

lemma dF0 (r : ℝ) (hr : 3 < r) (h0 : g1 r = 0) (s : ℝ) :
    HasDerivAt (F0 r) (F1 r s) s :=
  glue (fun s => g (r + s)) (fun s => g (r - s)) (fun s => g1 (r + s))
    (fun s => -g1 (r - s))
    (fun s hs => shA g (g1 (r + s)) r s (dg (r + s) (by linarith)))
    (fun s hs => shS g (g1 (r - s)) r s (dg (r - s) (by linarith)))
    (by simp) (by simp [h0]) s

lemma dF1 (r : ℝ) (hr : 3 < r) (h0 : g1 r = 0) (s : ℝ) :
    HasDerivAt (F1 r) (F2 r s) s :=
  glue (fun s => g1 (r + s)) (fun s => -g1 (r - s)) (fun s => g2 (r + s))
    (fun s => g2 (r - s))
    (fun s hs => shA g1 (g2 (r + s)) r s (dg1 (r + s) (by linarith)))
    (fun s hs => ((shS g1 (g2 (r - s)) r s (dg1 (r - s) (by linarith))).neg).congr_deriv
      (neg_neg _))
    (by simp [h0]) (by simp) s

/-- Continuity of `a (r + |s|)` for a function `a` continuous beyond `3`. -/
lemma cont_shift (a : ℝ → ℝ) (r : ℝ) (hr : 3 < r)
    (ha : ∀ t, 3 < t → ContinuousAt a t) : Continuous (fun s : ℝ => a (r + |s|)) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have c1 : ContinuousAt (fun x : ℝ => r + |x|) s :=
    (continuous_const.add continuous_abs).continuousAt
  have c2 : ContinuousAt a ((fun x : ℝ => r + |x|) s) :=
    ha (r + |s|) (by linarith [abs_nonneg s])
  have c3 : ContinuousAt (a ∘ (fun x : ℝ => r + |x|)) s := ContinuousAt.comp c2 c1
  exact c3

lemma cF2 (r : ℝ) (hr : 3 < r) : Continuous (F2 r) := by
  have e : F2 r = fun s => g2 (r + |s|) := by
    funext s
    unfold F2
    by_cases h : 0 ≤ s
    · rw [if_pos h, abs_of_nonneg h]
    · rw [if_neg h, abs_of_neg (not_le.1 h), sub_eq_add_neg]
  rw [e]
  exact cont_shift g2 r hr g2_cont

lemma c2_of (f f1 f2 : ℝ → ℝ) (h1 : ∀ s, HasDerivAt f (f1 s) s)
    (h2 : ∀ s, HasDerivAt f1 (f2 s) s) (hc : Continuous f2) : ContDiff ℝ 2 f := by
  have e1 : deriv f = f1 := funext fun s => (h1 s).deriv
  have e2 : deriv f1 = f2 := funext fun s => (h2 s).deriv
  have c1 : ContDiff ℝ 1 f1 :=
    contDiff_one_iff_deriv.2 ⟨fun s => (h2 s).differentiableAt, by rw [e2]; exact hc⟩
  have c2 : ContDiff ℝ (1 + 1) f := by
    refine contDiff_succ_iff_deriv.2 ⟨fun s => (h1 s).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by
        first
          | simp
          | exact WithTop.one_ne_top
          | exact WithTop.coe_ne_top
          | decide)
    · rw [e1]; exact c1
  rwa [one_add_one_eq_two] at c2

/-- The potential `cosh (2 φ) / 2`, with a minimum of positive energy at the origin. -/
def VV : (Fin 1 → ℝ) → ℝ := fun p => (Real.exp (2 * p 0) + Real.exp (-(2 * p 0))) / 4

lemma VV_smooth : ContDiff ℝ 2 VV := by
  have z : ContDiff ℝ 2 (fun p : Fin 1 → ℝ => p 0) := by
    first
      | fun_prop
      | exact contDiff_apply ℝ ℝ (0 : Fin 1)
  have a : ContDiff ℝ 2 (fun p : Fin 1 → ℝ => 2 * p 0) := by
    first
      | fun_prop
      | exact contDiff_const.mul z
  have b : ContDiff ℝ 2 (fun p : Fin 1 → ℝ => -(2 * p 0)) := by
    first
      | fun_prop
      | exact a.neg
  have c : ContDiff ℝ 2
      (fun p : Fin 1 → ℝ => (Real.exp (2 * p 0) + Real.exp (-(2 * p 0))) / 4) := by
    first
      | fun_prop
      | exact (a.exp.add b.exp).div_const 4
  exact c

lemma VV_pos (p : Fin 1 → ℝ) : 0 < VV p := by
  unfold VV
  positivity

lemma VV_line (x : ℝ) :
    VV (fun _ => x) = (Real.exp (2 * x) + Real.exp (-(2 * x))) / 4 := rfl

lemma VV_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => VV (fun _ => y))
    ((Real.exp (2 * x) - Real.exp (-(2 * x))) / 2) x := by
  have a : HasDerivAt (fun y : ℝ => 2 * y) 2 x :=
    ((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring)
  have b : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := a.neg
  have a' : HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (Real.exp (2 * x) * 2) x := a.exp
  have b' : HasDerivAt (fun y : ℝ => Real.exp (-(2 * y))) (Real.exp (-(2 * x)) * (-2)) x :=
    b.exp
  have e : (fun y : ℝ => VV (fun _ => y))
      = fun y : ℝ => (Real.exp (2 * y) + Real.exp (-(2 * y))) / 4 := rfl
  rw [e]
  exact ((a'.add b').div_const 4).congr_deriv (by ring)

lemma KG_ex (r : ℝ) (hr : 3 < r) (h0 : g1 r = 0) (t : ℝ) (i : Fin 1) :
    deriv (deriv (fun s => F0 r s)) t + 3 * HH r t * deriv (fun s => F0 r s) t
      + fderiv ℝ VV (fun _ => F0 r t) (Pi.single i 1) = 0 := by
  have e1 : deriv (fun s => F0 r s) = F1 r := funext fun s => (dF0 r hr h0 s).deriv
  have e2 : deriv (F1 r) t = F2 r t := (dF1 r hr h0 t).deriv
  have Vd : Differentiable ℝ VV := VV_smooth.differentiable (by norm_num)
  have e3 := (line_deriv VV Vd (F0 r t) i).unique (VV_deriv (F0 r t))
  rw [e1, e2, e3]
  by_cases h : 0 ≤ t
  · have hT : 3 < r + t := by linarith
    simp only [F2, HH, F1, F0, if_pos h]
    rw [exp_g _ hT, exp_neg_g _ hT]
    linear_combination KGg (r + t)
  · have hT : 3 < r - t := by linarith [not_le.1 h]
    simp only [F2, HH, F1, F0, if_neg h]
    rw [exp_g _ hT, exp_neg_g _ hT]
    linear_combination KGg (r - t)

lemma Fr_ex (r : ℝ) (hr : 3 < r) (h0 : g1 r = 0) (t : ℝ) :
    3 * Real.sqrt (3 / 8) ^ 2 * HH r t ^ 2
      = (∑ _i : Fin 1, (deriv (fun s => F0 r s) t) ^ 2) / 2 + VV (fun _ => F0 r t) := by
  have e1 : deriv (fun s => F0 r s) = F1 r := funext fun s => (dF0 r hr h0 s).deriv
  have e2 : Real.sqrt (3 / 8) ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_one, e1, e2, VV_line]
  by_cases h : 0 ≤ t
  · have hT : 3 < r + t := by linarith
    simp only [HH, F1, F0, if_pos h]
    rw [exp_g _ hT, exp_neg_g _ hT]
    linear_combination (1 / 2) * Frg (r + t) hT
  · have hT : 3 < r - t := by linarith [not_le.1 h]
    simp only [HH, F1, F0, if_neg h]
    rw [exp_g _ hT, exp_neg_g _ hT]
    linear_combination (1 / 2) * Frg (r - t) hT

lemma g_zero (t : ℝ) (h : Real.sin t = 0) : g t = 0 := by
  unfold g uu vv
  rw [h]
  simp

/-- Between two zeros of the field there is a moment of rest. -/
lemma rest_between (a b : ℝ) (ha : 3 < a) (hab : a < b) (h1 : Real.sin a = 0)
    (h2 : Real.sin b = 0) : ∃ c, a < c ∧ c < b ∧ g1 c = 0 := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g1 hab
    (fun x hx => (dg x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => dg x (ha.trans hx.1))
  refine ⟨c, hc.1, hc.2, ?_⟩
  rw [hc', g_zero a h1, g_zero b h2]
  simp

/-- The field is moving at time `2 π`. -/
lemma moving : g1 (2 * Real.pi) ≠ 0 := by
  have hp := Real.pi_gt_three
  have hS : 0 < Real.sinh (2 * Real.pi) :=
    lt_trans one_pos (sinh_big (2 * Real.pi) (by linarith))
  have e : g1 (2 * Real.pi) = 1 / Real.sinh (2 * Real.pi) := by
    unfold g1 uu1 vv1 uu vv
    rw [Real.sin_two_pi, Real.cos_two_pi, add_zero, sub_zero]
    ring
  rw [e]
  exact (one_div_pos.2 hS).ne'

theorem needs : ∃ w, ¬ Result w := by
  have hp := Real.pi_gt_three
  obtain ⟨r, hr1, hr2, hr0⟩ := rest_between Real.pi (2 * Real.pi) hp (by linarith)
    Real.sin_pi Real.sin_two_pi
  obtain ⟨q, hq1, hq2, hq0⟩ := rest_between (2 * Real.pi) (Real.pi + 2 * Real.pi)
    (by linarith) (by linarith) Real.sin_two_pi
    (by rw [Real.sin_add_two_pi]; exact Real.sin_pi)
  have hr : 3 < r := by linarith
  refine ⟨{ n := 1, V := VV, V_smooth := VV_smooth, Mpl := Real.sqrt (3 / 8),
            Mpl_pos := Real.sqrt_pos.2 (by norm_num),
            φ := fun s _ => F0 r s, H := HH r,
            φ_smooth := contDiff_pi.2
              (fun _ => c2_of (F0 r) (F1 r) (F2 r) (dF0 r hr hr0) (dF1 r hr hr0) (cF2 r hr)),
            KG := fun t i => KG_ex r hr hr0 t i,
            friedmann := fun t => Fr_ex r hr hr0 t }, ?_⟩
  intro hR
  have ed : ∀ t, 0 ≤ t → deriv (fun s => F0 r s) t = g1 (r + t) := by
    intro t ht
    have h1 : deriv (fun s => F0 r s) t = F1 r t := (dF0 r hr hr0 t).deriv
    rw [h1]
    unfold F1
    exact if_pos ht
  have ei : ∀ t, eos VV (fun s (_ : Fin 1) => F0 r s) t = -1
      ↔ deriv (fun s => F0 r s) t = 0 :=
    fun t => eos_iff VV (fun s (_ : Fin 1) => F0 r s) t (VV_pos _)
  have s1 : r + (q - r) = q := by ring
  have s2 : r + (2 * Real.pi - r) = 2 * Real.pi := by ring
  have a1 : eos VV (fun s (_ : Fin 1) => F0 r s) 0 = -1 := by
    rw [ei, ed 0 le_rfl, add_zero]
    exact hr0
  have a2 : eos VV (fun s (_ : Fin 1) => F0 r s) (q - r) = -1 := by
    rw [ei, ed (q - r) (by linarith), s1]
    exact hq0
  have a3 := hR rfl 0 (q - r) (by linarith) (fun t _ => VV_pos _) a1 a2
    (2 * Real.pi - r) ⟨by linarith, by linarith⟩
  have a4 : eos VV (fun s (_ : Fin 1) => F0 r s) (2 * Real.pi - r) = -1 := a3.1
  rw [ei, ed (2 * Real.pi - r) (by linarith), s2] at a4
  exact moving a4
