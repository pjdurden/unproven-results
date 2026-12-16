-- @@ Hyp
/-- The set of positive ordinates `γ > 0` of the nontrivial zeros of the Riemann zeta
function, meaning zeros `s` in the critical strip `0 < Re s < 1`. Each ordinate is
counted once, as an element of a set. -/
def zetaZeroOrdinates : Set ℝ :=
  {γ : ℝ | 0 < γ ∧ ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ s.im = γ ∧ riemannZeta s = 0}

/-- Linear independence conjecture: the positive ordinates of the nontrivial zeros
of the Riemann zeta function are linearly independent over `ℚ`. -/
def Hypothesis : Prop :=
  LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))

-- @@ Stmt
/-- A solution of Cauchy's functional equation: an additive map `ℝ → ℝ`, with no
regularity assumed. -/
def IsAdditive (φ : ℝ → ℝ) : Prop := ∀ x y : ℝ, φ (x + y) = φ x + φ y

/-- Every assignment of real values to the positive ordinates of the nontrivial zeros of
the Riemann zeta function is realized, simultaneously at all of them, by a solution of
Cauchy's functional equation. -/
def Result : Prop :=
  ∀ f : zetaZeroOrdinates → ℝ, ∃ φ : ℝ → ℝ,
    IsAdditive φ ∧ ∀ γ : zetaZeroOrdinates, φ (γ : ℝ) = f γ

-- @@ Proof
/-- A `ℚ`-linearly independent family of reals can be given arbitrary prescribed values
by a single `ℚ`-linear map defined on all of `ℝ`. -/
theorem exists_linear_prescribe {ι : Type*} {v : ι → ℝ}
    (hv : LinearIndependent ℚ v) (f : ι → ℝ) :
    ∃ Φ : ℝ →ₗ[ℚ] ℝ, ∀ i, Φ (v i) = f i := by
  classical
  have hker : LinearMap.ker (Finsupp.linearCombination ℚ v) = ⊥ :=
    LinearMap.ker_eq_bot.2 hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination ℚ v) hker
  refine ⟨(Finsupp.linearCombination ℚ f).comp g, fun i => ?_⟩
  have h1 : Finsupp.linearCombination ℚ v (Finsupp.single i (1 : ℚ)) = v i := by
    simp
  have h2 : g (v i) = Finsupp.single i (1 : ℚ) := by
    rw [← h1]
    exact LinearMap.congr_fun hg _
  rw [LinearMap.comp_apply, h2]
  simp

theorem main : Hypothesis → Result := by
  intro hyp f
  have hv : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := hyp
  obtain ⟨Φ, hΦ⟩ := exists_linear_prescribe hv f
  exact ⟨fun x => Φ x, fun x y => map_add Φ x y, fun γ => hΦ γ⟩

/-- The converse direction: free prescription of additive functions at the zero heights
forces the heights to be linearly independent over `ℚ`. -/
theorem reverse : Result → Hypothesis := by
  classical
  intro hR
  show LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))
  refine linearIndependent_iff'.2 ?_
  intro s g hsum j hj
  have hsum' : ∑ γ ∈ s, g γ • (γ : ℝ) = 0 := hsum
  obtain ⟨φ, hadd, hval⟩ := hR (fun γ => if γ = j then (1 : ℝ) else 0)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ →+ ℝ, ∀ γ : zetaZeroOrdinates,
      Φ (γ : ℝ) = if γ = j then (1 : ℝ) else 0 :=
    ⟨AddMonoidHom.mk' φ hadd, fun γ => hval γ⟩
  have h0 : Φ (∑ γ ∈ s, g γ • (γ : ℝ)) = 0 := by
    rw [hsum']
    exact map_zero Φ
  have h1 : Φ (∑ γ ∈ s, g γ • (γ : ℝ)) = ∑ γ ∈ s, g γ • Φ (γ : ℝ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun γ _ => map_rat_smul Φ (g γ) (γ : ℝ))
  have h2 : ∑ γ ∈ s, g γ • Φ (γ : ℝ) = ((g j : ℚ) : ℝ) := by
    rw [Finset.sum_eq_single j]
    · rw [hΦ j]
      simp [Rat.smul_def]
    · intro b _ hb
      rw [hΦ b]
      simp [hb]
    · intro h
      exact absurd hj h
  have h3 : ((g j : ℚ) : ℝ) = 0 := h2.symm.trans (h1.symm.trans h0)
  exact_mod_cast h3

/-- A consequence of `Result`: two different finite sets of positive ordinates of
nontrivial zeta zeros never have the same sum. -/
theorem sum_injective (hR : Result) {A B : Finset zetaZeroOrdinates}
    (h : ∑ γ ∈ A, (γ : ℝ) = ∑ γ ∈ B, (γ : ℝ)) : A = B := by
  classical
  ext j
  obtain ⟨φ, hadd, hval⟩ := hR (fun γ => if γ = j then (1 : ℝ) else 0)
  have hmap : ∀ S : Finset zetaZeroOrdinates,
      φ (∑ γ ∈ S, (γ : ℝ)) = ∑ γ ∈ S, φ (γ : ℝ) := fun S =>
    map_sum (AddMonoidHom.mk' φ hadd) _ S
  have hA : φ (∑ γ ∈ A, (γ : ℝ)) = if j ∈ A then (1 : ℝ) else 0 := by
    have hcong : ∑ γ ∈ A, φ (γ : ℝ) = ∑ γ ∈ A, (if γ = j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun x _ => hval x)
    rw [hmap A, hcong]
    simp
  have hB : φ (∑ γ ∈ B, (γ : ℝ)) = if j ∈ B then (1 : ℝ) else 0 := by
    have hcong : ∑ γ ∈ B, φ (γ : ℝ) = ∑ γ ∈ B, (if γ = j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun x _ => hval x)
    rw [hmap B, hcong]
    simp
  rw [h, hB] at hA
  constructor
  · intro hjA
    by_contra hjB
    simp [hjA, hjB] at hA
  · intro hjB
    by_contra hjA
    simp [hjA, hjB] at hA
