-- @@ Hyp
/-- The image of `A` under the affine map `a ↦ x + t * a`. -/
def affineCopy (x t : ℝ) (A : Set ℝ) : Set ℝ := (fun a : ℝ => x + t * a) '' A

/-- Erdos similarity conjecture: for every infinite set `A` of reals there is a Lebesgue
measurable set of positive measure containing no affine copy `x + t A` with `t ≠ 0`. -/
def Hypothesis : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ E : Set ℝ, MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Stmt
/-- A map of `ℝ^d` is triangular if, for some ordering `σ` of the input coordinates and some
ordering `τ` of the output coordinates, output coordinate `τ i` equals `g i p + c i p * p (σ i)`,
where `c i` never vanishes and `g i`, `c i` depend only on the earlier input coordinates
`p (σ j)`, `j < i`. No regularity of `g` and `c` is required. -/
def IsTriangular {d : ℕ} (T : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin d)) (g c : Fin d → (Fin d → ℝ) → ℝ),
    (∀ i p, c i p ≠ 0) ∧
    (∀ i p q, (∀ j, j < i → p (σ j) = q (σ j)) → g i p = g i q ∧ c i p = c i q) ∧
    ∀ i p, T p (τ i) = g i p + c i p * p (σ i)

/-- For finitely many infinite patterns in `ℝ^d` there is one measurable set of positive measure
containing no image of any of them under any triangular map, in any coordinate order. -/
def Result : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Set (Fin d → ℝ)), (∀ n, (A n).Infinite) →
    ∃ E : Set (Fin d → ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) E ∧
      ∀ (n : Fin m) (T : (Fin d → ℝ) → (Fin d → ℝ)), IsTriangular T → ¬ (T '' (A n) ⊆ E)

-- @@ Proof
open MeasureTheory

lemma finite_of_fibres {α β : Type*} (f : α → β) (s : Set α) (h1 : (f '' s).Finite)
    (h2 : ∀ v, ({p | p ∈ s ∧ f p = v} : Set α).Finite) : s.Finite := by
  have h3 : (⋃ v ∈ f '' s, ({p | p ∈ s ∧ f p = v} : Set α)).Finite :=
    h1.biUnion (fun v _ => h2 v)
  refine h3.subset ?_
  intro p hp
  exact Set.mem_iUnion₂.2 ⟨f p, ⟨p, hp, rfl⟩, ⟨hp, rfl⟩⟩

lemma exists_fibre {d : ℕ} (A : Set (Fin d → ℝ)) (hA : A.Infinite)
    (σ : Equiv.Perm (Fin d)) :
    ∃ (i : Fin d) (q : Fin d → ℝ),
      ((fun p : Fin d → ℝ => p (σ i)) ''
        {p | p ∈ A ∧ ∀ j, j < i → p (σ j) = q (σ j)}).Infinite := by
  by_contra hcon
  have hfin : ∀ (i : Fin d) (q : Fin d → ℝ),
      ((fun p : Fin d → ℝ => p (σ i)) ''
        {p | p ∈ A ∧ ∀ j, j < i → p (σ j) = q (σ j)}).Finite := by
    intro i q
    by_contra h
    exact hcon ⟨i, q, h⟩
  have key : ∀ n : ℕ, ∃ q : Fin d → ℝ,
      ({p | p ∈ A ∧ ∀ j : Fin d, j.val < n → p (σ j) = q (σ j)} :
        Set (Fin d → ℝ)).Infinite := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      intro h
      refine hA (h.subset ?_)
      intro p hp
      exact ⟨hp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      by_cases hn : n < d
      · by_contra hno
        have hsmall : ∀ q' : Fin d → ℝ,
            ({p | p ∈ A ∧ ∀ j : Fin d, j.val < n + 1 → p (σ j) = q' (σ j)} :
              Set (Fin d → ℝ)).Finite := by
          intro q'
          by_contra h
          exact hno ⟨q', h⟩
        have himg : ((fun p : Fin d → ℝ => p (σ ⟨n, hn⟩)) ''
            {p | p ∈ A ∧ ∀ j : Fin d, j.val < n → p (σ j) = q (σ j)}).Finite :=
          hfin ⟨n, hn⟩ q
        refine hq (finite_of_fibres (fun p : Fin d → ℝ => p (σ ⟨n, hn⟩)) _ himg ?_)
        intro v
        by_cases hne : ∃ q' : Fin d → ℝ,
            (q' ∈ A ∧ ∀ j : Fin d, j.val < n → q' (σ j) = q (σ j)) ∧ q' (σ ⟨n, hn⟩) = v
        · obtain ⟨q', ⟨_, hq2⟩, hq3⟩ := hne
          refine (hsmall q').subset ?_
          rintro p ⟨⟨hpA, hp2⟩, hp3⟩
          refine ⟨hpA, fun j hj => ?_⟩
          rcases Nat.lt_or_ge j.val n with h | h
          · exact (hp2 j h).trans (hq2 j h).symm
          · have hval : j.val = n := by omega
            have hj' : j = ⟨n, hn⟩ := Fin.ext hval
            rw [hj']
            exact hp3.trans hq3.symm
        · refine Set.finite_empty.subset ?_
          intro p hp
          exact (hne ⟨p, hp⟩).elim
      · refine ⟨q, ?_⟩
        intro h
        refine hq (h.subset ?_)
        rintro p ⟨hpA, hp2⟩
        exact ⟨hpA, fun j _ => hp2 j (lt_of_lt_of_le j.isLt (not_lt.1 hn))⟩
  obtain ⟨q, hq⟩ := key d
  refine hq ((Set.finite_singleton q).subset ?_)
  rintro p ⟨_, hp⟩
  have hpq : p = q := by
    funext k
    have h := hp (σ.symm k) (σ.symm k).isLt
    simpa using h
  exact Set.mem_singleton_iff.2 hpq

/-- Pairs `(x, s)` with `x ∈ F` and `x + s ∈ E`. -/
def sweep (F E : Set ℝ) : Set (ℝ × ℝ) :=
  (Prod.fst ⁻¹' F) ∩ ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' E)

lemma measurableSet_sweep (F E : Set ℝ) (hF : MeasurableSet F) (hE : MeasurableSet E) :
    MeasurableSet (sweep F E) := by
  have hadd : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := measurable_fst.add measurable_snd
  exact (measurable_fst hF).inter (hadd hE)

lemma exists_translate (F E : Set ℝ) (hF : MeasurableSet F) (hE : MeasurableSet E)
    (hF0 : 0 < (volume : Measure ℝ) F) (hE0 : 0 < (volume : Measure ℝ) E) :
    ∃ s : ℝ, 0 < (volume : Measure ℝ) (F ∩ (fun x : ℝ => x + s) ⁻¹' E) := by
  by_contra hcon
  have hzero : ∀ s : ℝ, (volume : Measure ℝ) (F ∩ (fun x : ℝ => x + s) ⁻¹' E) = 0 := by
    intro s
    by_contra h
    exact hcon ⟨s, pos_iff_ne_zero.2 h⟩
  have hS := measurableSet_sweep F E hF hE
  have hslice : ∀ s : ℝ,
      (volume : Measure ℝ) ((fun x : ℝ => (x, s)) ⁻¹' (sweep F E)) = 0 := by
    intro s
    have h : ((fun x : ℝ => (x, s)) ⁻¹' (sweep F E)) = F ∩ (fun x : ℝ => x + s) ⁻¹' E := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2⟩
    rw [h]
    exact hzero s
  have hprod : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (sweep F E) = 0 := by
    rw [Measure.prod_apply_symm hS]
    first
      | exact (lintegral_congr hslice).trans lintegral_zero
      | simp only [hslice, lintegral_zero]
      | simp [hslice]
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      (volume : Measure ℝ) (Prod.mk x ⁻¹' (sweep F E)) = 0 :=
    (Measure.measure_prod_null hS).1 hprod
  have hnull : (volume : Measure ℝ)
      {x : ℝ | ¬ ((volume : Measure ℝ) (Prod.mk x ⁻¹' (sweep F E)) = 0)} = 0 :=
    ae_iff.1 hae
  have hsub : F ⊆ {x : ℝ | ¬ ((volume : Measure ℝ) (Prod.mk x ⁻¹' (sweep F E)) = 0)} := by
    intro x hx
    show ¬ ((volume : Measure ℝ) (Prod.mk x ⁻¹' (sweep F E)) = 0)
    intro h0
    have h1 : (volume : Measure ℝ) ((fun s : ℝ => x + s) ⁻¹' E) = (volume : Measure ℝ) E :=
      measure_preimage_add volume x E
    have h2 : (Prod.mk x ⁻¹' (sweep F E)) = (fun s : ℝ => x + s) ⁻¹' E := by
      ext s
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨hx, h⟩
    rw [h2, h1] at h0
    exact hE0.ne' h0
  exact hF0.ne' (measure_mono_null hsub hnull)

lemma common_avoider (hyp : Hypothesis) {ι : Type} (B : ι → Set ℝ)
    (hB : ∀ i, (B i).Infinite) (s : Finset ι) :
    ∃ F : Set ℝ, MeasurableSet F ∧ 0 < (volume : Measure ℝ) F ∧
      ∀ i ∈ s, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (B i) ⊆ F) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
    · simp
    · intro i hi
      simp at hi
  · intro a s _ ih
    obtain ⟨F, hF, hF0, hFa⟩ := ih
    obtain ⟨E, hE, hE0, hEa⟩ := hyp (B a) (hB a)
    obtain ⟨E', hsub, hE', hae⟩ := hE.exists_measurable_subset_ae_eq
    have hE0' : 0 < (volume : Measure ℝ) E' := by
      rw [measure_congr hae]
      exact hE0
    obtain ⟨u, hu⟩ := exists_translate F E' hF hE' hF0 hE0'
    have hm : Measurable (fun x : ℝ => x + u) := measurable_id.add_const u
    refine ⟨F ∩ (fun x : ℝ => x + u) ⁻¹' E', hF.inter (hm hE'), hu, ?_⟩
    intro i hi x t ht hcopy
    rcases Finset.mem_insert.1 hi with h | h
    · rw [h] at hcopy
      refine hEa (x + u) t ht ?_
      rintro _ ⟨b, hb, rfl⟩
      have h1 : x + t * b ∈ affineCopy x t (B a) := ⟨b, hb, rfl⟩
      have h2 : (x + t * b) + u ∈ E' := (hcopy h1).2
      have h3 : (x + u) + t * b = (x + t * b) + u := by ring
      show (x + u) + t * b ∈ E
      rw [h3]
      exact hsub h2
    · exact hFa i h x t ht (fun y hy => (hcopy hy).1)

theorem main : Hypothesis → Result := by
  intro hyp d m A hA
  have h := fun k : Fin m × Equiv.Perm (Fin d) => exists_fibre (A k.1) (hA k.1) k.2
  choose i q hiq using h
  obtain ⟨F, hF, hF0, hav⟩ := common_avoider hyp
    (fun k : Fin m × Equiv.Perm (Fin d) =>
      (fun p : Fin d → ℝ => p (k.2 (i k))) ''
        {p | p ∈ A k.1 ∧ ∀ j, j < i k → p (k.2 j) = q k (k.2 j)})
    hiq Finset.univ
  refine ⟨Set.univ.pi (fun _ : Fin d => F), MeasurableSet.univ_pi (fun _ => hF), ?_, ?_⟩
  · rw [volume_pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 (fun _ _ => hF0.ne'))
  · rintro n T ⟨σ, τ, g, c, hc, hdep, hT⟩ hsub
    refine hav (n, σ) (Finset.mem_univ _) (g (i (n, σ)) (q (n, σ)))
      (c (i (n, σ)) (q (n, σ))) (hc _ _) ?_
    rintro _ ⟨_, ⟨p, ⟨hpA, hp⟩, rfl⟩, rfl⟩
    have hd := hdep (i (n, σ)) p (q (n, σ)) hp
    have hmem : T p ∈ Set.univ.pi (fun _ : Fin d => F) :=
      hsub (Set.mem_image_of_mem T hpA)
    have h1 : T p (τ (i (n, σ))) ∈ F := hmem _ (Set.mem_univ _)
    rw [hT, hd.1, hd.2] at h1
    exact h1
