-- @@ Hyp
/-! Fuzzy dark matter (Hui, Ostriker, Tremaine, Witten 2016).
    SI constants (CODATA exact or recommended values). -/
def hbar : ℝ := 1.054571817e-34        -- J s
def cLight : ℝ := 299792458            -- m / s
def eV : ℝ := 1.602176634e-19          -- J
def kpc : ℝ := 3.0856775814913673e19   -- m

/-- A model world: one candidate dark-matter particle species and the
    galactic setting it lives in. The fields are only modelling data and
    sanity assumptions. Nothing about the hypothesis is built in. -/
structure World : Type where
  /-- twice the spin of the dark-matter particle (spin = twiceSpin / 2) -/
  twiceSpin : ℕ
  /-- rest mass of the particle, in eV (m c² / eV) -/
  massEV : ℝ
  massEV_pos : 0 < massEV
  /-- fraction of the total dark-matter density made of this species -/
  fraction : ℝ
  fraction_nonneg : 0 ≤ fraction
  fraction_le_one : fraction ≤ 1
  /-- typical speed of the particles in galactic halos (m/s) -/
  vHalo : ℝ
  vHalo_pos : 0 < vHalo
  vHalo_lt_c : vHalo < cLight

/-- Non-relativistic de Broglie wavelength λ = 2πħ / (m v),
    with m = massEV · eV / c², in metres. -/
def deBroglie (w : World) : ℝ :=
  2 * Real.pi * hbar * cLight ^ 2 / (w.massEV * eV * w.vHalo)

/-- The claim: all of dark matter is a boson (integer spin) with mass
    between 1e-22 and 1e-20 eV, and its de Broglie wavelength in galactic
    halos is on the kiloparsec scale (taken here as 0.1 kpc to 10 kpc). -/
def Hypothesis (w : World) : Prop :=
  Even w.twiceSpin ∧
  w.fraction = 1 ∧
  (1e-22 ≤ w.massEV ∧ w.massEV ≤ 1e-20) ∧
  (kpc / 10 ≤ deBroglie w ∧ deBroglie w ≤ 10 * kpc)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨⟨0, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  unfold Hypothesis deBroglie
  dsimp only
  refine ⟨⟨0, rfl⟩, rfl, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · unfold kpc hbar cLight eV
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.pi_gt_three, Real.pi_le_four]
  · unfold kpc hbar cLight eV
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [Real.pi_gt_three, Real.pi_le_four]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.2.1
  dsimp only at h1
  norm_num at h1

-- @@ Stmt
/-- Physical space, coordinates in metres. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Component along `e` of the velocity field of the matter wave `ψ` at `x`:
    (hbar / m) * Im (dψ(e) / ψ), with m = massEV * eV / c^2. -/
def waveFlow (w : World) (ψ : Space → ℂ) (x e : Space) : ℝ :=
  hbar / (w.massEV * eV / cLight ^ 2) * (fderiv ℝ ψ x e / ψ x).im

/-- Component along `e` of the mass-weighted mean velocity of all dark matter:
    a share `fraction` moves with the wave, and the rest has an arbitrary
    velocity field `u`. -/
def darkFlow (w : World) (ψ : Space → ℂ) (u : Space → Space) (x e : Space) : ℝ :=
  w.fraction * waveFlow w ψ x e + (1 - w.fraction) * ∑ i : Fin 3, u x i * e i

/-- Circulation of the dark matter flow around the loop `γ`, in m^2 / s. -/
def circulation (w : World) (ψ : Space → ℂ) (u : Space → Space) (γ : ℝ → Space) : ℝ :=
  ∫ t in (0:ℝ)..1, darkFlow w ψ u (γ t) (deriv γ t)

/-- Length of the loop `γ`, in metres. -/
def loopLength (γ : ℝ → Space) : ℝ :=
  ∫ t in (0:ℝ)..1, ‖deriv γ t‖

/-- Nonzero circulation of dark matter around a closed loop is at least
    1.2 kpc km/s, and if the flow on the loop is nowhere faster than the
    typical halo speed, then the loop is at least 0.1 kpc long. -/
def Result (w : World) : Prop :=
  ∀ (ψ : Space → ℂ) (u : Space → Space) (γ : ℝ → Space),
    ContDiff ℝ 1 ψ → ContDiff ℝ 1 γ → Function.Periodic γ 1 →
    (∀ t, ψ (γ t) ≠ 0) →
    circulation w ψ u γ ≠ 0 →
    1.2 * kpc * 1000 ≤ |circulation w ψ u γ| ∧
    ((∀ t, |darkFlow w ψ u (γ t) (deriv γ t)| ≤ w.vHalo * ‖deriv γ t‖) →
      kpc / 10 ≤ loopLength γ)

-- @@ Proof
lemma hbar_pos : 0 < hbar := by unfold hbar; norm_num
lemma cLight_pos : 0 < cLight := by unfold cLight; norm_num
lemma eV_pos : 0 < eV := by unfold eV; norm_num
lemma kpc_pos : 0 < kpc := by unfold kpc; norm_num

/-- The circulation quantum h / m. -/
def quantum (w : World) : ℝ :=
  2 * Real.pi * hbar * cLight ^ 2 / (w.massEV * eV)

lemma quantum_pos (w : World) : 0 < quantum w := by
  have h1 := hbar_pos
  have h2 := cLight_pos
  have h3 := eV_pos
  have h4 := w.massEV_pos
  have h5 := Real.pi_pos
  unfold quantum
  exact div_pos (by positivity) (mul_pos h4 h3)

/-- Phase winding: a closed nonvanishing curve has integer winding. -/
lemma winding (g q : ℝ → ℂ) (hq : Continuous q)
    (hg : ∀ t, HasDerivAt g (g t * q t) t) (h1 : g 1 = g 0) (h0 : g 0 ≠ 0) :
    ∃ n : ℤ, ∫ t in (0:ℝ)..1, (q t).im = 2 * Real.pi * (n : ℝ) := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℂ, F = fun s => ∫ t in (0:ℝ)..s, q t := ⟨_, rfl⟩
  have hF : ∀ s, HasDerivAt F (q s) s := by
    intro s
    rw [hFdef]
    exact (hq.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF0 : F 0 = 0 := by
    subst hFdef
    exact intervalIntegral.integral_same
  have hF1 : ∫ t in (0:ℝ)..1, q t = F 1 := by
    subst hFdef
    rfl
  have hG : ∀ s, HasDerivAt (fun s => g s * Complex.exp (-F s)) 0 s := by
    intro s
    have a1 : HasDerivAt (fun s => -F s) (-(q s)) s := by
      have a0 := (hF s).neg
      exact a0
    have a2 := a1.cexp
    have a3 := (hg s).mul a2
    have a4 : HasDerivAt (fun s => g s * Complex.exp (-F s))
        (g s * q s * Complex.exp (-F s) + g s * (Complex.exp (-F s) * -(q s))) s := a3
    have a5 : g s * q s * Complex.exp (-F s)
        + g s * (Complex.exp (-F s) * -(q s)) = 0 := by ring
    rw [a5] at a4
    exact a4
  have hc : g 1 * Complex.exp (-F 1) = g 0 * Complex.exp (-F 0) :=
    is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt)
      (fun s => (hG s).deriv) 1 0
  rw [h1, hF0, neg_zero, Complex.exp_zero, mul_one] at hc
  have he : Complex.exp (-F 1) = 1 :=
    mul_left_cancel₀ h0 (by rw [hc, mul_one])
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
  refine ⟨-n, ?_⟩
  have hi : IntervalIntegrable q MeasureTheory.volume 0 1 := hq.intervalIntegrable 0 1
  have h3 : ∫ t in (0:ℝ)..1, (q t).im = (∫ t in (0:ℝ)..1, q t).im :=
    Complex.imCLM.intervalIntegral_comp_comm hi
  have h4 : F 1 = ((2 * Real.pi * ((-n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination -hn
  rw [h3, hF1, h4, Complex.mul_I_im, Complex.ofReal_re]

/-- The circulation of the wave is an integer multiple of h / m. -/
lemma wave_circ (w : World) (ψ : Space → ℂ) (γ : ℝ → Space)
    (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1)
    (h0 : ∀ t, ψ (γ t) ≠ 0) :
    ∃ n : ℤ, ∫ t in (0:ℝ)..1, waveFlow w ψ (γ t) (deriv γ t) = (n : ℝ) * quantum w := by
  have hγd : Differentiable ℝ γ := (contDiff_one_iff_deriv.1 hγ).1
  have hγc : Continuous (deriv γ) := (contDiff_one_iff_deriv.1 hγ).2
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hD : Continuous (fun t => fderiv ℝ ψ (γ t) (deriv γ t)) :=
    (hψc.comp hγ.continuous).clm_apply hγc
  have hN : Continuous (fun t => ψ (γ t)) := hψ.continuous.comp hγ.continuous
  have hq : Continuous (fun t => fderiv ℝ ψ (γ t) (deriv γ t) / ψ (γ t)) :=
    hD.div hN h0
  have hg : ∀ t, HasDerivAt (fun s => ψ (γ s))
      (ψ (γ t) * (fderiv ℝ ψ (γ t) (deriv γ t) / ψ (γ t))) t := by
    intro t
    have a1 := (hψd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t).hasDerivAt
    have a2 : ψ (γ t) * (fderiv ℝ ψ (γ t) (deriv γ t) / ψ (γ t))
        = fderiv ℝ ψ (γ t) (deriv γ t) := by
      have a3 := h0 t
      field_simp
    rw [a2]
    exact a1
  have hcl : γ 1 = γ 0 := by
    have a := hp 0
    rwa [zero_add] at a
  obtain ⟨n, hn⟩ := winding (fun s => ψ (γ s))
    (fun t => fderiv ℝ ψ (γ t) (deriv γ t) / ψ (γ t)) hq hg (congrArg ψ hcl) (h0 0)
  have hn' : ∫ t in (0:ℝ)..1, (fderiv ℝ ψ (γ t) (deriv γ t) / ψ (γ t)).im
      = 2 * Real.pi * (n : ℝ) := hn
  refine ⟨n, ?_⟩
  simp only [waveFlow]
  rw [intervalIntegral.integral_const_mul, hn']
  unfold quantum
  rw [div_div_eq_mul_div]
  ring

/-- If the species is all of dark matter, the total flow is the wave flow. -/
lemma dark_eq (w : World) (h : w.fraction = 1) (ψ : Space → ℂ) (u : Space → Space)
    (x e : Space) : darkFlow w ψ u x e = waveFlow w ψ x e := by
  unfold darkFlow
  rw [h]
  ring

/-- The mass bound makes the circulation quantum galactic in size. -/
lemma quantum_ge (w : World) (hm : w.massEV ≤ 1e-20) :
    1.2 * kpc * 1000 ≤ quantum w := by
  have hh := hbar_pos
  have hc := cLight_pos
  have he := eV_pos
  have hk := kpc_pos
  have hpi := Real.pi_gt_d2
  unfold quantum
  rw [le_div_iff₀ (mul_pos w.massEV_pos he)]
  have h1 : 1.2 * kpc * 1000 * (w.massEV * eV) ≤ 1.2 * kpc * 1000 * (1e-20 * eV) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm he.le) (by positivity)
  have h2 : 1.2 * kpc * 1000 * (1e-20 * eV) ≤ 2 * 3.14 * hbar * cLight ^ 2 := by
    unfold kpc eV hbar cLight
    norm_num
  have h3 : 2 * 3.14 * hbar * cLight ^ 2 ≤ 2 * Real.pi * hbar * cLight ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hh.le) (by positivity)
  exact h1.trans (h2.trans h3)

lemma quantum_eq (w : World) : deBroglie w * w.vHalo = quantum w := by
  unfold deBroglie quantum
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ w.vHalo_pos.ne']

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw ψ u γ hψ hγ hp h0 hne
  obtain ⟨_, hf, ⟨_, hm⟩, hl, _⟩ := hw
  have hQ := quantum_pos w
  obtain ⟨n, hn⟩ := wave_circ w ψ γ hψ hγ hp h0
  have hcirc : circulation w ψ u γ = (n : ℝ) * quantum w := by
    unfold circulation
    simp only [dark_eq w hf]
    exact hn
  have hn0 : n ≠ 0 := by
    intro h
    apply hne
    rw [hcirc, h, Int.cast_zero, zero_mul]
  have hn1 : (1:ℝ) ≤ |(n : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn0
  have hbig : quantum w ≤ |circulation w ψ u γ| := by
    rw [hcirc, abs_mul, abs_of_pos hQ]
    exact le_mul_of_one_le_left hQ.le hn1
  refine ⟨(quantum_ge w hm).trans hbig, ?_⟩
  intro hs
  have hγc : Continuous (deriv γ) := (contDiff_one_iff_deriv.1 hγ).2
  have hcont : Continuous (fun t => w.vHalo * ‖deriv γ t‖) :=
    continuous_const.mul hγc.norm
  have hint : IntervalIntegrable (fun t => w.vHalo * ‖deriv γ t‖)
      MeasureTheory.volume 0 1 := hcont.intervalIntegrable 0 1
  have h5 : ‖∫ t in (0:ℝ)..1, darkFlow w ψ u (γ t) (deriv γ t)‖
      ≤ ∫ t in (0:ℝ)..1, w.vHalo * ‖deriv γ t‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint
    first
      | exact Filter.Eventually.of_forall (fun t _ => hs t)
      | exact Filter.Eventually.of_forall (fun t => hs t)
  rw [intervalIntegral.integral_const_mul] at h5
  have h6 : |circulation w ψ u γ| ≤ w.vHalo * loopLength γ := h5
  have h7 : deBroglie w * w.vHalo ≤ loopLength γ * w.vHalo := by
    rw [quantum_eq w, mul_comm (loopLength γ) w.vHalo]
    exact hbig.trans h6
  exact hl.trans (le_of_mul_le_mul_right h7 w.vHalo_pos)

/-- A linear wave with a vortex line: ψ = x + i y. -/
lemma exists_vortex : ∃ (Ψ : Space →L[ℝ] ℂ) (a b : Space), Ψ a = 1 ∧ Ψ b = Complex.I := by
  refine ⟨ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ) (1:ℂ)
    + ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ) Complex.I,
    EuclideanSpace.single (0 : Fin 3) (1:ℝ),
    EuclideanSpace.single (1 : Fin 3) (1:ℝ), ?_, ?_⟩
  · first
      | (simp; done)
      | (simp [EuclideanSpace.single_apply]; done)
      | (norm_num [EuclideanSpace.single_apply]; done)
  · first
      | (simp; done)
      | (simp [EuclideanSpace.single_apply]; done)
      | (norm_num [EuclideanSpace.single_apply]; done)

/-- The circle through `a` and `b`. -/
def vloop (a b : Space) (t : ℝ) : Space :=
  Real.cos (2 * Real.pi * t) • a + Real.sin (2 * Real.pi * t) • b

lemma vloop_deriv (a b : Space) (t : ℝ) :
    HasDerivAt (vloop a b)
      ((-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) • a
        + (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) • b) t := by
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    have h := (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [mul_one] at h
    exact h
  have h := (hl.cos.smul_const a).add (hl.sin.smul_const b)
  exact h

lemma vloop_contDiff (a b : Space) : ContDiff ℝ 1 (vloop a b) := by
  have hl : ContDiff ℝ 1 (fun t : ℝ => 2 * Real.pi * t) :=
    contDiff_const.mul contDiff_id
  have hc : ContDiff ℝ 1 (fun t : ℝ => Real.cos (2 * Real.pi * t)) :=
    Real.contDiff_cos.comp hl
  have hs : ContDiff ℝ 1 (fun t : ℝ => Real.sin (2 * Real.pi * t)) :=
    Real.contDiff_sin.comp hl
  have ha : ContDiff ℝ 1 (fun _ : ℝ => a) := contDiff_const
  have hb : ContDiff ℝ 1 (fun _ : ℝ => b) := contDiff_const
  have h := (hc.smul ha).add (hs.smul hb)
  exact h

lemma vloop_periodic (a b : Space) : Function.Periodic (vloop a b) 1 := by
  intro t
  have e : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  unfold vloop
  rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma unit_ne (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp at hr hi
  rw [hr, hi] at h
  norm_num at h

lemma ratio_im (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ((((-s * (2 * Real.pi) : ℝ) : ℂ) + ((c * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      / ((c : ℂ) + (s : ℂ) * Complex.I)).im = 2 * Real.pi := by
  have hne := unit_ne c s h
  have e : ((-s * (2 * Real.pi) : ℝ) : ℂ) + ((c * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((c : ℂ) + (s : ℂ) * Complex.I) := by
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * (s : ℂ))) * Complex.I_sq
  rw [e, mul_div_assoc, div_self hne, mul_one, Complex.mul_I_im, Complex.ofReal_re]

lemma dark_zero (w : World) (ψ : Space → ℂ) (x e : Space) :
    darkFlow w ψ (fun _ => 0) x e = w.fraction * waveFlow w ψ x e := by
  simp [darkFlow]

/-- In every world there is a vortex whose total circulation is fraction * h / m
    when the remaining dark matter is at rest. -/
lemma vortex_circ (w : World) : ∃ (ψ : Space → ℂ) (γ : ℝ → Space),
    ContDiff ℝ 1 ψ ∧ ContDiff ℝ 1 γ ∧ Function.Periodic γ 1 ∧ (∀ t, ψ (γ t) ≠ 0) ∧
    circulation w ψ (fun _ => 0) γ = w.fraction * quantum w := by
  obtain ⟨Ψ, a, b, ha, hb⟩ := exists_vortex
  have hval : ∀ x y : ℝ, Ψ (x • a + y • b) = (x : ℂ) + (y : ℂ) * Complex.I := by
    intro x y
    have e1 : Ψ (x • a) = x • Ψ a := Ψ.map_smul x a
    have e2 : Ψ (y • b) = y • Ψ b := Ψ.map_smul y b
    rw [map_add, e1, e2, ha, hb, Complex.real_smul, Complex.real_smul, mul_one]
  have hflow : ∀ t, waveFlow w (⇑Ψ) (vloop a b t) (deriv (vloop a b) t) = quantum w := by
    intro t
    have hcs : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have e1' : Ψ (vloop a b t) = ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ)
        + ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I :=
      hval (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))
    have e2 := hval (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi))
    have e3 : fderiv ℝ (⇑Ψ) (vloop a b t) = Ψ := Ψ.fderiv
    unfold waveFlow
    rw [(vloop_deriv a b t).deriv, e3, e2, e1', ratio_im _ _ hcs]
    unfold quantum
    rw [div_div_eq_mul_div]
    ring
  refine ⟨⇑Ψ, vloop a b, Ψ.contDiff, vloop_contDiff a b, vloop_periodic a b, ?_, ?_⟩
  · intro t
    have e1 : Ψ (vloop a b t) = ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ)
        + ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I :=
      hval (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))
    rw [e1]
    exact unit_ne _ _ (Real.cos_sq_add_sin_sq _)
  · unfold circulation
    simp only [dark_zero, hflow]
    rw [intervalIntegral.integral_const]
    simp

/-- The Result forces any species with a nonzero share to be ultralight. -/
theorem mass_bound : ∀ w : World, Result w → 0 < w.fraction →
    w.massEV ≤ 1.01e-20 * w.fraction := by
  intro w h hf
  have hh := hbar_pos
  have hc := cLight_pos
  have he := eV_pos
  have hk := kpc_pos
  have hpi := Real.pi_lt_d2
  have hpos : 0 < w.fraction * quantum w := mul_pos hf (quantum_pos w)
  obtain ⟨ψ, γ, h1, h2, h3, h4, h5⟩ := vortex_circ w
  have hne : circulation w ψ (fun _ => 0) γ ≠ 0 := by
    rw [h5]
    exact hpos.ne'
  have h6 := (h ψ (fun _ => 0) γ h1 h2 h3 h4 hne).1
  rw [h5, abs_of_pos hpos] at h6
  have h7 : w.fraction * quantum w
      = w.fraction * (2 * Real.pi * hbar * cLight ^ 2) / (w.massEV * eV) := by
    unfold quantum
    ring
  rw [h7, le_div_iff₀ (mul_pos w.massEV_pos he)] at h6
  have h8 : 2 * Real.pi * hbar * cLight ^ 2 ≤ 2 * 3.15 * hbar * cLight ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hh.le) (by positivity)
  have h9 : 2 * 3.15 * hbar * cLight ^ 2 ≤ 1.2 * kpc * 1000 * (1.01e-20 * eV) := by
    unfold kpc eV hbar cLight
    norm_num
  have h10 := mul_le_mul_of_nonneg_left (h8.trans h9) hf.le
  have hA : 0 < 1.2 * kpc * 1000 * eV := by positivity
  refine le_of_mul_le_mul_right ?_ hA
  calc w.massEV * (1.2 * kpc * 1000 * eV)
      = 1.2 * kpc * 1000 * (w.massEV * eV) := by ring
    _ ≤ w.fraction * (1.2 * kpc * 1000 * (1.01e-20 * eV)) := h6.trans h10
    _ = 1.01e-20 * w.fraction * (1.2 * kpc * 1000 * eV) := by ring

/-- A 1 eV boson that is all of dark matter violates the Result. -/
theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h2 : (1:ℝ) ≤ 1.01e-20 * 1 := mass_bound _ h one_pos
  norm_num at h2

/-- A 1e-20 eV boson that is only half of dark matter violates the Result. -/
theorem needs_fraction : ∃ w : World, w.massEV = 1e-20 ∧ ¬ Result w := by
  refine ⟨⟨0, 1e-20, by norm_num, 1 / 2, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, rfl, ?_⟩
  intro h
  have h2 : (1e-20:ℝ) ≤ 1.01e-20 * (1 / 2) := mass_bound _ h one_half_pos
  norm_num at h2
