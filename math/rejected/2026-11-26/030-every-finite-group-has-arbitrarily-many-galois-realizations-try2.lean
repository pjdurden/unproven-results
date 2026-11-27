-- @@ Hyp
/-- The Inverse Galois Problem, positive answer: for every finite group `G` there is a
finite Galois extension `K / ℚ` whose Galois group `Gal(K/ℚ) = K ≃ₐ[ℚ] K` is isomorphic
to `G`. -/
def Hypothesis : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Nonempty (G ≃* (K ≃ₐ[ℚ] K))

-- @@ Stmt
/-- For every finite group `G` and every `n`, there is a finite Galois extension `K / ℚ`
containing `n` intermediate fields, each Galois over `ℚ` with Galois group isomorphic to `G`,
and any two of which intersect exactly in `ℚ`. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ),
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
      ∃ L : Fin n → IntermediateField ℚ K,
        (∀ i, IsGalois ℚ (L i) ∧ Nonempty (G ≃* (L i ≃ₐ[ℚ] L i))) ∧
        ∀ i j, i ≠ j → L i ⊓ L j = ⊥

-- @@ Proof
open IsGalois

/-- The `i`-th coordinate of an element of `Γ ≅ Gⁿ`. -/
def proj {G Γ : Type} [Group G] [Group Γ] {n : ℕ} (e : (Fin n → G) ≃* Γ) (i : Fin n) :
    Γ →* G where
  toFun σ := e.symm σ i
  map_one' := by simp
  map_mul' a b := by simp

@[simp] lemma proj_apply {G Γ : Type} [Group G] [Group Γ] {n : ℕ} (e : (Fin n → G) ≃* Γ)
    (i : Fin n) (σ : Γ) : proj e i σ = e.symm σ i := rfl

lemma proj_surjective {G Γ : Type} [Group G] [Group Γ] {n : ℕ} (e : (Fin n → G) ≃* Γ)
    (i : Fin n) : Function.Surjective (proj e i) :=
  fun g => ⟨e (fun _ => g), by simp⟩

lemma sup_ker_proj {G Γ : Type} [Group G] [Group Γ] {n : ℕ} (e : (Fin n → G) ≃* Γ)
    {i j : Fin n} (hij : i ≠ j) : (proj e i).ker ⊔ (proj e j).ker = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  have hσ : e (e.symm σ * (Pi.mulSingle i (e.symm σ i) : Fin n → G)⁻¹) *
      e (Pi.mulSingle i (e.symm σ i) : Fin n → G) = σ := by
    rw [← map_mul e, inv_mul_cancel_right, MulEquiv.apply_symm_apply]
  rw [← hσ]
  apply Subgroup.mul_mem_sup
  · rw [MonoidHom.mem_ker, proj_apply, MulEquiv.symm_apply_apply]
    simp
  · rw [MonoidHom.mem_ker, proj_apply, MulEquiv.symm_apply_apply]
    exact Pi.mulSingle_eq_of_ne hij.symm _

lemma fixedField_inf_eq_bot {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {A B : Subgroup (K ≃ₐ[ℚ] K)} (hAB : A ⊔ B = ⊤) :
    IntermediateField.fixedField A ⊓ IntermediateField.fixedField B = ⊥ := by
  let ψ : (Subgroup (K ≃ₐ[ℚ] K))ᵒᵈ ≃o IntermediateField ℚ K :=
    (IsGalois.intermediateFieldEquivSubgroup :
      IntermediateField ℚ K ≃o (Subgroup (K ≃ₐ[ℚ] K))ᵒᵈ).symm
  have hd : OrderDual.toDual A ⊓ OrderDual.toDual B = (⊥ : (Subgroup (K ≃ₐ[ℚ] K))ᵒᵈ) :=
    congrArg OrderDual.toDual hAB
  have h1 : ψ (OrderDual.toDual A ⊓ OrderDual.toDual B) =
      ψ (OrderDual.toDual A) ⊓ ψ (OrderDual.toDual B) := ψ.map_inf _ _
  have h2 : ψ (OrderDual.toDual A ⊓ OrderDual.toDual B) = ⊥ := by
    rw [hd]
    exact ψ.map_bot
  exact h1.symm.trans h2

/-- A field has at most one `ℚ`-algebra structure, so Galois data transfers between them. -/
lemma galois_transfer {F G : Type} [Field F] [Group G] (a b : Algebra ℚ F)
    (h : @IsGalois ℚ _ F _ a) (φ : G ≃* @AlgEquiv ℚ F F _ _ _ a a) :
    @IsGalois ℚ _ F _ b ∧ Nonempty (G ≃* @AlgEquiv ℚ F F _ _ _ b b) := by
  cases (Subsingleton.elim a b : a = b)
  exact ⟨h, ⟨φ⟩⟩

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  intro G _ _ n
  obtain ⟨K, hF, hA, hfd, hgal, ⟨e⟩⟩ := h (Fin n → G)
  refine ⟨K, hF, hA, hfd, hgal, fun i => IntermediateField.fixedField (proj e i).ker,
    fun i => ?_, fun i j hij => ?_⟩
  · have h1 := of_fixedField_normal_subgroup (proj e i).ker
    have h2 := (QuotientGroup.quotientKerEquivOfSurjective (proj e i)
      (proj_surjective e i)).symm.trans (normalAutEquivQuotient (proj e i).ker)
    first
      | exact galois_transfer _ _ h1 h2
      | exact galois_transfer (F := ↥(IntermediateField.fixedField (proj e i).ker)) _ _ h1 h2
  · exact fixedField_inf_eq_bot (sup_ker_proj e hij)

theorem reverse : Result → Hypothesis := by
  intro h
  unfold Result at h
  unfold Hypothesis
  intro G _ _
  obtain ⟨K, hF, hA, hfd, hgal, L, hL, -⟩ := h G 1
  obtain ⟨hgL, ⟨φ⟩⟩ := hL 0
  have hfin : FiniteDimensional ℚ (L 0) := IntermediateField.finiteDimensional_left (L 0)
  obtain ⟨h1, h2⟩ := galois_transfer _ (L 0).algebra' hgL φ
  refine ⟨L 0, inferInstance, (L 0).algebra', ?_, h1, h2⟩
  first
    | exact hfin
    | (convert hfin using 2)
    | infer_instance
