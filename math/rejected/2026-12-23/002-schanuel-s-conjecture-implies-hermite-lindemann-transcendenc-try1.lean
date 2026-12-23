-- @@ Hyp
/-- The generating set `{z₁, …, zₙ, e^{z₁}, …, e^{zₙ}}`. -/
def schanuelGens {n : ℕ} (z : Fin n → ℂ) : Set ℂ :=
  Set.range z ∪ Set.range (fun i => Complex.exp (z i))

/-- Schanuel's conjecture: if `z₁, …, zₙ` are linearly independent over `ℚ`, then
`ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`.
This is stated as: the field contains `n` elements that are algebraically independent
over `ℚ`. Algebraic independence inside the subfield is the same as in `ℂ`, because
the inclusion map is an injective `ℚ`-algebra map. -/
def Hypothesis : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ f : Fin n → ℂ,
      (∀ i, f i ∈ IntermediateField.adjoin ℚ (schanuelGens z)) ∧
      AlgebraicIndependent ℚ f

-- @@ Stmt
/-- Hermite–Lindemann, transcendence of logarithms of algebraic numbers, and
transcendence of `π`. -/
def Result : Prop :=
  (∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → Transcendental ℚ (Complex.exp α)) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsAlgebraic ℚ α → Transcendental ℚ (Complex.log α)) ∧
  Transcendental ℚ Real.pi

-- @@ Proof
lemma memAC {x : ℂ} : x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x := by
  first
  | exact mem_algebraicClosure_iff
  | exact mem_algebraicClosure_iff'.trans isAlgebraic_iff_isIntegral.symm

theorem exp_transc (H : Hypothesis) (w : ℂ) (hw : w ≠ 0) (hwa : IsAlgebraic ℚ w) :
    Transcendental ℚ (Complex.exp w) := by
  intro hea
  have hli : LinearIndependent ℚ (fun _ : Fin 1 => w) := by
    first
    | exact linearIndependent_unique _ hw
    | (rw [linearIndependent_unique_iff]; simpa using hw)
  obtain ⟨f, hf, hind⟩ := H 1 (fun _ => w) hli
  have ht : Transcendental ℚ (f 0) := by
    first
    | exact hind.transcendental 0
    | exact algebraicIndependent_unique_type_iff.mp hind
  have hle : IntermediateField.adjoin ℚ (schanuelGens (fun _ : Fin 1 => w))
      ≤ algebraicClosure ℚ ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact memAC.mpr hwa
    · exact memAC.mpr hea
  exact ht (memAC.mp (hle (hf 0)))

theorem main : Hypothesis → Result := by
  intro H
  have hlog : ∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsAlgebraic ℚ α →
      Transcendental ℚ (Complex.log α) := by
    intro α h0 h1 ha hla
    have hz : Complex.log α ≠ 0 := by
      intro h
      apply h1
      rw [← Complex.exp_log h0, h, Complex.exp_zero]
    exact exp_transc H _ hz hla (by rw [Complex.exp_log h0]; exact ha)
  refine ⟨exp_transc H, hlog, ?_⟩
  intro hpi
  have hI : IsAlgebraic ℚ Complex.I := by
    first
    | exact ⟨Polynomial.X ^ 2 + Polynomial.C 1,
        (Polynomial.monic_X_pow_add_C (1 : ℚ) two_ne_zero).ne_zero, by simp⟩
    | exact ⟨Polynomial.X ^ 2 + Polynomial.C 1,
        (Polynomial.monic_X_pow_add_C (1 : ℚ) two_ne_zero).ne_zero,
        by simp [Polynomial.aeval_def, Complex.I_sq]⟩
    | exact (show IsIntegral ℚ Complex.I from
        ⟨Polynomial.X ^ 2 + Polynomial.C 1,
          Polynomial.monic_X_pow_add_C (1 : ℚ) two_ne_zero, by simp⟩).isAlgebraic
  have hpiC : IsAlgebraic ℚ (Real.pi : ℂ) := by
    first
    | exact hpi.algebraMap
    | exact IsAlgebraic.algebraMap (A := ℂ) hpi
    | (obtain ⟨p, hp, hev⟩ := hpi
       exact ⟨p, hp, by
         have h := Polynomial.aeval_algebraMap_apply ℂ Real.pi p
         rw [hev, map_zero] at h
         simpa using h⟩)
  have hm : (Real.pi : ℂ) * Complex.I ∈ algebraicClosure ℚ ℂ :=
    mul_mem (memAC.mpr hpiC) (memAC.mpr hI)
  have hneg : (-1 : ℂ) ∈ algebraicClosure ℚ ℂ := neg_mem (one_mem _)
  have ht := hlog (-1) (by norm_num) (by norm_num) (memAC.mp hneg)
  rw [Complex.log_neg_one] at ht
  exact ht (memAC.mp hm)
