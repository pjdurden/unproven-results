-- @@ Hyp
/-- The invariant subspace problem for Hilbert spaces: every bounded linear operator
on a separable, infinite-dimensional complex Hilbert space has a closed invariant
subspace other than `{0}` and the whole space. -/
def Hypothesis : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Stmt
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has infinitely many closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      Set.Infinite {V : Submodule ℂ H | IsClosed (V : Set H) ∧ ∀ x ∈ V, T x ∈ V}

-- @@ Proof
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Good (T : H →L[ℂ] H) (V : Submodule ℂ H) : Prop :=
  IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

abbrev Fam (T : H →L[ℂ] H) (n : ℕ) : Prop :=
  ∃ f : ℕ → Submodule ℂ H, (∀ i < n, Good T (f i)) ∧
    ∀ i < n, ∀ j < n, f i = f j → i = j

def consSeq {α : Type} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => f i

def restr (T : H →L[ℂ] H) (K : Submodule ℂ H) (hT : ∀ x ∈ K, T x ∈ K) : K →L[ℂ] K :=
  (T.comp K.subtypeL).codRestrict K (fun x => hT x x.2)

lemma subtype_inj (K : Submodule ℂ H) : Function.Injective K.subtype :=
  fun a b hab => Subtype.ext hab

lemma complete_of_closed [CompleteSpace H] (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    CompleteSpace K := by
  have : CompleteSpace (K : Set H) := completeSpace_coe_iff_isComplete.mpr hK.isComplete
  exact this

lemma sep_sub [TopologicalSpace.SeparableSpace H] (K : Submodule ℂ H) :
    TopologicalSpace.SeparableSpace K := by
  have : TopologicalSpace.SeparableSpace (K : Set H) := inferInstance
  exact this

lemma map_isClosed (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (W : Submodule ℂ K)
    (hW : IsClosed (W : Set K)) : IsClosed ((W.map K.subtype : Submodule ℂ H) : Set H) := by
  rw [Submodule.map_coe]
  exact hK.isClosedMap_subtype_val _ hW

lemma map_le (K : Submodule ℂ H) (W : Submodule ℂ K) : W.map K.subtype ≤ K := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
  exact y.2

lemma map_ne_bot (K : Submodule ℂ H) (W : Submodule ℂ K) (hW : W ≠ ⊥) :
    W.map K.subtype ≠ ⊥ := by
  intro h
  apply hW
  apply Submodule.map_injective_of_injective (subtype_inj K)
  rw [h, Submodule.map_bot]

lemma map_ne_self (K : Submodule ℂ H) (W : Submodule ℂ K) (hW : W ≠ ⊤) :
    W.map K.subtype ≠ K := by
  intro h
  apply hW
  apply Submodule.map_injective_of_injective (subtype_inj K)
  rw [h, Submodule.map_subtype_top]

lemma map_inv (T : H →L[ℂ] H) (K : Submodule ℂ H) (hT : ∀ x ∈ K, T x ∈ K)
    (W : Submodule ℂ K) (hW : ∀ x ∈ W, restr T K hT x ∈ W) :
    ∀ x ∈ W.map K.subtype, T x ∈ W.map K.subtype := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr ⟨restr T K hT y, hW y hy, rfl⟩

lemma adj_inv [CompleteSpace H] (T : H →L[ℂ] H) (V : Submodule ℂ H)
    (hV : ∀ x ∈ V, T x ∈ V) : ∀ x ∈ Vᗮ, ContinuousLinearMap.adjoint T x ∈ Vᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro v hv
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hx (T v) (hV v hv)

lemma orth_inv [CompleteSpace H] (T : H →L[ℂ] H) (W : Submodule ℂ H)
    (hW : ∀ x ∈ W, ContinuousLinearMap.adjoint T x ∈ W) : ∀ x ∈ Wᗮ, T x ∈ Wᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hx _ (hW w hw)

lemma orth_ne (V W : Submodule ℂ H) [CompleteSpace W] (h : W ≠ Vᗮ) : Wᗮ ≠ V := by
  intro h'
  apply h
  rw [← h', Submodule.orthogonal_orthogonal]

lemma orth_inj (W1 W2 : Submodule ℂ H) [CompleteSpace W1] [CompleteSpace W2]
    (h : W1ᗮ = W2ᗮ) : W1 = W2 := by
  calc W1 = W1ᗮᗮ := by rw [Submodule.orthogonal_orthogonal]
    _ = W2ᗮᗮ := by rw [h]
    _ = W2 := by rw [Submodule.orthogonal_orthogonal]

lemma extend (T : H →L[ℂ] H) (n : ℕ) (V : Submodule ℂ H) (hV : Good T V)
    (g : ℕ → Submodule ℂ H) (hg : ∀ i < n, Good T (g i) ∧ g i ≠ V)
    (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j) : Fam T (n + 1) := by
  refine ⟨consSeq V g, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact hV
    | succ k => exact (hg k (by omega)).1
  · intro i hi j hj hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ l => exact absurd hij.symm (hg l (by omega)).2
    | succ k =>
      cases j with
      | zero => exact absurd hij (hg k (by omega)).2
      | succ l =>
        have := hinj k (by omega) l (by omega) hij
        omega

theorem fam_all (hyp : Hypothesis) (n : ℕ) :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H],
      ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, Fam T n := by
  induction n with
  | zero =>
    intro H _ _ _ _ _ T
    exact ⟨fun _ => ⊥, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi _ _ _ => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro H _ _ _ _ hinf T
    obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hyp H hinf T
    by_cases hfin : FiniteDimensional ℂ V
    · haveI := hfin
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      have hKc : IsClosed ((Vᗮ : Submodule ℂ H) : Set H) := Submodule.isClosed_orthogonal V
      haveI : CompleteSpace (Vᗮ) := complete_of_closed (Vᗮ) hKc
      haveI : TopologicalSpace.SeparableSpace (Vᗮ) := sep_sub (Vᗮ)
      have hKinf : ¬ FiniteDimensional ℂ (Vᗮ) := by
        intro hK
        haveI := hK
        have h1 : FiniteDimensional ℂ ↥(V ⊔ Vᗮ) := inferInstance
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection] at h1
        haveI := h1
        exact hinf (LinearEquiv.finiteDimensional Submodule.topEquiv)
      have hadj := adj_inv T V hVi
      obtain ⟨f, hf, hfinj⟩ :=
        ih (↥(Vᗮ)) hKinf (restr (ContinuousLinearMap.adjoint T) (Vᗮ) hadj)
      let W : ℕ → Submodule ℂ H := fun i => (f i).map (Vᗮ).subtype
      have hVV : V ≤ Vᗮᗮ := le_of_eq (by rw [Submodule.orthogonal_orthogonal])
      refine extend T n V ⟨hVc, hVb, hVt, hVi⟩ (fun i => (W i)ᗮ) ?_ ?_
      · intro i hi
        obtain ⟨h1, h2, h3, h4⟩ := hf i hi
        have hWc : IsClosed ((W i : Submodule ℂ H) : Set H) := map_isClosed (Vᗮ) hKc (f i) h1
        haveI : CompleteSpace (W i) := complete_of_closed (W i) hWc
        have hWle : W i ≤ Vᗮ := map_le (Vᗮ) (f i)
        have hWb : W i ≠ ⊥ := map_ne_bot (Vᗮ) (f i) h2
        have hWne : W i ≠ Vᗮ := map_ne_self (Vᗮ) (f i) h3
        have hWinv : ∀ x ∈ W i, ContinuousLinearMap.adjoint T x ∈ W i :=
          map_inv (ContinuousLinearMap.adjoint T) (Vᗮ) hadj (f i) h4
        have hVle : V ≤ (W i)ᗮ := hVV.trans (Submodule.orthogonal_le hWle)
        refine ⟨⟨Submodule.isClosed_orthogonal _, ?_, ?_, orth_inv T (W i) hWinv⟩,
          orth_ne V (W i) hWne⟩
        · intro h
          apply hVb
          rw [eq_bot_iff, ← h]
          exact hVle
        · intro h
          apply hWb
          rwa [Submodule.orthogonal_eq_top_iff] at h
      · intro i hi j hj hij
        haveI : CompleteSpace (W i) :=
          complete_of_closed (W i) (map_isClosed (Vᗮ) hKc (f i) (hf i hi).1)
        haveI : CompleteSpace (W j) :=
          complete_of_closed (W j) (map_isClosed (Vᗮ) hKc (f j) (hf j hj).1)
        have hWW : W i = W j := orth_inj (W i) (W j) hij
        exact hfinj i hi j hj
          (Submodule.map_injective_of_injective (subtype_inj (Vᗮ)) hWW)
    · haveI : CompleteSpace V := complete_of_closed V hVc
      haveI : TopologicalSpace.SeparableSpace V := sep_sub V
      obtain ⟨f, hf, hfinj⟩ := ih (↥V) hfin (restr T V hVi)
      refine extend T n V ⟨hVc, hVb, hVt, hVi⟩ (fun i => (f i).map V.subtype) ?_ ?_
      · intro i hi
        obtain ⟨h1, h2, h3, h4⟩ := hf i hi
        have hle := map_le V (f i)
        refine ⟨⟨map_isClosed V hVc (f i) h1, map_ne_bot V (f i) h2, ?_,
          map_inv T V hVi (f i) h4⟩, map_ne_self V (f i) h3⟩
        intro h
        apply hVt
        rw [eq_top_iff, ← h]
        exact hle
      · intro i hi j hj hij
        exact hfinj i hi j hj
          (Submodule.map_injective_of_injective (subtype_inj V) hij)

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ hinf T
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨f, hf, hfinj⟩ := fam_all hyp (hfin.toFinset.card + 1) H hinf T
  have hmaps : Set.MapsTo f ↑(Finset.range (hfin.toFinset.card + 1)) ↑hfin.toFinset := by
    intro i hi
    have hi' : i < hfin.toFinset.card + 1 := by simpa using hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨(hf i hi').1, (hf i hi').2.2.2⟩
  have hinj : Set.InjOn f ↑(Finset.range (hfin.toFinset.card + 1)) := by
    intro i hi j hj hij
    have hi' : i < hfin.toFinset.card + 1 := by simpa using hi
    have hj' : j < hfin.toFinset.card + 1 := by simpa using hj
    exact hfinj i hi' j hj' hij
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hle
  omega

theorem reverse : Result → Hypothesis := by
  intro hres H _ _ _ _ hinf T
  have h := (hres H hinf T).diff (Set.toFinite ({⊥, ⊤} : Set (Submodule ℂ H)))
  obtain ⟨V, ⟨hVc, hVi⟩, hV⟩ := h.nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hV
  exact ⟨V, hVc, hV.1, hV.2, hVi⟩
