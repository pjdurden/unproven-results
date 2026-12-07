-- @@ Hyp
/-- A family `S` of finite sets is a sunflower if every two distinct members
have the same intersection (the kernel `Y`). -/
def IsSunflowerFamily (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- Erdős–Rado sunflower conjecture: for each `r` there is a constant `C`
such that every family of more than `C ^ k` distinct `k`-element sets
contains `r` distinct sets that form a sunflower. -/
def Hypothesis : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Stmt
/-- For every `r` there is `D` such that among any more than `D ^ k` distinct
length-`k` sequences of naturals, some `r` of them are, at every coordinate,
either all equal or pairwise distinct. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), D ^ k < W.card →
    ∃ T : Finset (Fin k → ℕ), T ⊆ W ∧ T.card = r ∧
      ∀ i : Fin k, (∀ u ∈ T, ∀ v ∈ T, u i = v i) ∨
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u i ≠ v i)

-- @@ Proof
def wordSet {k : ℕ} (w : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair i.val (w i))

lemma mem_wordSet {k : ℕ} (w : Fin k → ℕ) (i : Fin k) (x : ℕ) :
    Nat.pair i.val x ∈ wordSet w ↔ w i = x := by
  unfold wordSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rw [Nat.pair_eq_pair] at hj
    have : j = i := Fin.ext hj.1
    subst this
    exact hj.2
  · intro h
    exact ⟨i, by rw [h]⟩

lemma card_wordSet {k : ℕ} (w : Fin k → ℕ) : (wordSet w).card = k := by
  unfold wordSet
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  · intro i j hij
    have h2 := (Nat.pair_eq_pair.mp hij).1
    exact Fin.ext h2

lemma wordSet_injective {k : ℕ} : Function.Injective (@wordSet k) := by
  intro u v huv
  funext i
  have h1 : Nat.pair i.val (u i) ∈ wordSet u := (mem_wordSet u i (u i)).2 rfl
  rw [huv] at h1
  exact ((mem_wordSet v i (u i)).1 h1).symm

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  refine ⟨C, fun k W hW => ?_⟩
  have hinj : Function.Injective (@wordSet k) := wordSet_injective
  have hFcard : (W.image wordSet).card = W.card := Finset.card_image_of_injective W hinj
  have hFk : ∀ A ∈ W.image wordSet, A.card = k := by
    intro A hA
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hA
    exact card_wordSet w
  obtain ⟨S, hSF, hSr, hSun⟩ := hC k (W.image wordSet) hFk (by rw [hFcard]; exact hW)
  unfold IsSunflowerFamily at hSun
  obtain ⟨Y, hY⟩ := hSun
  refine ⟨W.filter (fun w => wordSet w ∈ S), Finset.filter_subset _ _, ?_, ?_⟩
  · have himg : (W.filter (fun w => wordSet w ∈ S)).image wordSet = S := by
      ext A
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨-, hw⟩, rfl⟩
        exact hw
      · intro hA
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hSF hA)
        exact ⟨w, ⟨hw, hA⟩, rfl⟩
    have hc := Finset.card_image_of_injective (W.filter (fun w => wordSet w ∈ S)) hinj
    rw [himg] at hc
    exact hc.symm.trans hSr
  · intro i
    by_cases hex : ∃ u ∈ W.filter (fun w => wordSet w ∈ S),
        ∃ v ∈ W.filter (fun w => wordSet w ∈ S), u ≠ v ∧ u i = v i
    · left
      obtain ⟨u, hu, v, hv, huv, hi⟩ := hex
      have hu' := (Finset.mem_filter.1 hu).2
      have hv' := (Finset.mem_filter.1 hv).2
      have hne : wordSet u ≠ wordSet v := fun e => huv (hinj e)
      have hYmem : Nat.pair i.val (u i) ∈ Y := by
        rw [← hY _ hu' _ hv' hne, Finset.mem_inter]
        exact ⟨(mem_wordSet u i _).2 rfl, (mem_wordSet v i _).2 hi.symm⟩
      have key : ∀ a ∈ W.filter (fun w => wordSet w ∈ S), a i = u i := by
        intro a ha
        have ha' := (Finset.mem_filter.1 ha).2
        by_cases hau : a = u
        · rw [hau]
        · have hne' : wordSet a ≠ wordSet u := fun e => hau (hinj e)
          rw [← hY _ ha' _ hu' hne', Finset.mem_inter] at hYmem
          exact (mem_wordSet a i _).1 hYmem.1
      intro a ha b hb
      rw [key a ha, key b hb]
    · right
      intro a ha b hb hab hi
      exact hex ⟨a, ha, b, hb, hab, hi⟩
