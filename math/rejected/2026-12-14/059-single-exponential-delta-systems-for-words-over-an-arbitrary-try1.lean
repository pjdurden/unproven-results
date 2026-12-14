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
/-- Every family of more than `C ^ k` distinct words of length `k` over `ℕ`
contains `r` words which, at each coordinate, either all agree or are
pairwise distinct. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ S : Finset (Fin k → ℕ), S ⊆ W ∧ S.card = r ∧
      ∀ i : Fin k, (∀ f ∈ S, ∀ g ∈ S, f i = g i) ∨
        (∀ f ∈ S, ∀ g ∈ S, f ≠ g → f i ≠ g i)

-- @@ Proof
/-- The graph of a word, encoded as a finite set of naturals. -/
def wordSet {k : ℕ} (w : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair i.val (w i))

lemma mem_wordSet {k : ℕ} (w : Fin k → ℕ) (i : Fin k) (x : ℕ) :
    Nat.pair i.val x ∈ wordSet w ↔ w i = x := by
  unfold wordSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, hj⟩
    have h := congrArg Nat.unpair hj
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h
    have hji : j = i := Fin.ext h.1
    subst hji
    exact h.2
  · intro h
    exact ⟨i, Finset.mem_univ _, by rw [h]⟩

lemma card_wordSet {k : ℕ} (w : Fin k → ℕ) : (wordSet w).card = k := by
  unfold wordSet
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  · intro a b hab
    dsimp only at hab
    have h := congrArg Nat.unpair hab
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h
    exact Fin.ext h.1

lemma wordSet_injective {k : ℕ} : Function.Injective (wordSet (k := k)) := by
  intro v w h
  funext i
  have hv : Nat.pair i.val (v i) ∈ wordSet w := by
    rw [← h]
    exact (mem_wordSet v i (v i)).mpr rfl
  exact ((mem_wordSet w i (v i)).mp hv).symm

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨C, hC⟩ := hyp r
  refine ⟨C, fun k W hW => ?_⟩
  classical
  have hFcard : (W.image wordSet).card = W.card :=
    Finset.card_image_of_injective _ wordSet_injective
  obtain ⟨S', hS'F, hS'card, hSun⟩ := hC k (W.image wordSet) (by
      intro A hA
      rw [Finset.mem_image] at hA
      obtain ⟨w, -, rfl⟩ := hA
      exact card_wordSet w) (by rw [hFcard]; exact hW)
  obtain ⟨Y, hY⟩ := hSun
  let S := W.filter (fun w => wordSet w ∈ S')
  have hSimg : S.image wordSet = S' := by
    ext A
    simp only [Finset.mem_image, Finset.mem_filter, S]
    constructor
    · rintro ⟨w, ⟨-, hw⟩, rfl⟩
      exact hw
    · intro hA
      have hA' := hS'F hA
      rw [Finset.mem_image] at hA'
      obtain ⟨w, hw, rfl⟩ := hA'
      exact ⟨w, ⟨hw, hA⟩, rfl⟩
  have hScard : S.card = r := by
    rw [← hS'card, ← hSimg, Finset.card_image_of_injective _ wordSet_injective]
  refine ⟨S, Finset.filter_subset _ _, hScard, fun i => ?_⟩
  have hmemS : ∀ w ∈ S, wordSet w ∈ S' := fun w hw => (Finset.mem_filter.mp hw).2
  by_cases h : ∀ f ∈ S, ∀ g ∈ S, f i = g i
  · exact Or.inl h
  · right
    intro f hf g hg hfg heq
    apply h
    have hne : wordSet f ≠ wordSet g := fun e => hfg (wordSet_injective e)
    have hp : Nat.pair i.val (f i) ∈ Y := by
      rw [← hY _ (hmemS f hf) _ (hmemS g hg) hne]
      exact Finset.mem_inter.mpr
        ⟨(mem_wordSet _ _ _).mpr rfl, (mem_wordSet _ _ _).mpr heq.symm⟩
    have hall : ∀ a ∈ S, a i = f i := by
      intro a ha
      by_cases haf : a = f
      · rw [haf]
      · have hne' : wordSet a ≠ wordSet f := fun e => haf (wordSet_injective e)
        have hp' : Nat.pair i.val (f i) ∈ wordSet a ∩ wordSet f := by
          rw [hY _ (hmemS a ha) _ (hmemS f hf) hne']
          exact hp
        exact (mem_wordSet a i (f i)).mp (Finset.mem_inter.mp hp').1
    intro a ha b hb
    rw [hall a ha, hall b hb]
