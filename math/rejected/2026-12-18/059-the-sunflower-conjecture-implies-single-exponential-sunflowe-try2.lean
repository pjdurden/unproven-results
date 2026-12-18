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
/-- A finite family of words of length `k` over `ℕ` is a coordinate sunflower if at every
position the words either all carry the same letter or carry pairwise distinct letters. -/
def IsCoordSunflower {k : ℕ} (T : Finset (Fin k → ℕ)) : Prop :=
  ∀ i : Fin k, (∀ f ∈ T, ∀ g ∈ T, f i = g i) ∨ (∀ f ∈ T, ∀ g ∈ T, f ≠ g → f i ≠ g i)

/-- Single-exponential coordinate sunflowers among words over an infinite alphabet. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ T : Finset (Fin k → ℕ), T ⊆ W ∧ T.card = r ∧ IsCoordSunflower T

-- @@ Proof
/-- The graph of a word, encoded as a finite set of naturals via Cantor pairing. -/
def graphSet {k : ℕ} (f : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair (i : ℕ) (f i))

lemma mem_graphSet {k : ℕ} (f : Fin k → ℕ) (i : Fin k) (v : ℕ) :
    Nat.pair (i : ℕ) v ∈ graphSet f ↔ f i = v := by
  unfold graphSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have h := congrArg Nat.unpair hj
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h
    have hji : j = i := Fin.ext h.1
    subst hji
    exact h.2
  · rintro rfl
    exact ⟨i, rfl⟩

lemma card_graphSet {k : ℕ} (f : Fin k → ℕ) : (graphSet f).card = k := by
  unfold graphSet
  have hinj : Function.Injective (fun i : Fin k => Nat.pair (i : ℕ) (f i)) := by
    intro i j hij
    have h := congrArg Nat.unpair hij
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h
    exact Fin.ext h.1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma graphSet_inj {k : ℕ} : Function.Injective (@graphSet k) := by
  intro f g hfg
  funext i
  have hmem : Nat.pair (i : ℕ) (f i) ∈ graphSet g := by
    rw [← hfg]
    exact (mem_graphSet f i (f i)).2 rfl
  exact ((mem_graphSet g i (f i)).1 hmem).symm

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro hH r
  obtain ⟨C, hC⟩ := hH r
  refine ⟨C, ?_⟩
  intro k W hW
  have h1 : ∀ A ∈ W.image graphSet, A.card = k := by
    intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨f, -, rfl⟩ := hA
    exact card_graphSet f
  have h2 : C ^ k < (W.image graphSet).card := by
    rw [Finset.card_image_of_injective W graphSet_inj]
    exact hW
  obtain ⟨S, hSF, hScard, hSun⟩ := hC k _ h1 h2
  unfold IsSunflowerFamily at hSun
  obtain ⟨Y, hY⟩ := hSun
  refine ⟨W.filter (fun f => graphSet f ∈ S), Finset.filter_subset _ _, ?_, ?_⟩
  · have himg : (W.filter (fun f => graphSet f ∈ S)).image graphSet = S := by
      ext A
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨f, ⟨-, hf⟩, rfl⟩
        exact hf
      · intro hA
        obtain ⟨f, hfW, rfl⟩ := Finset.mem_image.1 (hSF hA)
        exact ⟨f, ⟨hfW, hA⟩, rfl⟩
    have hc := Finset.card_image_of_injective (W.filter (fun f => graphSet f ∈ S)) graphSet_inj
    rw [himg] at hc
    omega
  · unfold IsCoordSunflower
    intro i
    by_cases h : ∃ f ∈ W.filter (fun f => graphSet f ∈ S),
        ∃ g ∈ W.filter (fun f => graphSet f ∈ S), f ≠ g ∧ f i = g i
    · left
      obtain ⟨f, hf, g, hg, hfg, hfgi⟩ := h
      have hfS : graphSet f ∈ S := (Finset.mem_filter.1 hf).2
      have hgS : graphSet g ∈ S := (Finset.mem_filter.1 hg).2
      have hYmem : Nat.pair (i : ℕ) (f i) ∈ Y := by
        rw [← hY _ hfS _ hgS (fun e => hfg (graphSet_inj e))]
        rw [Finset.mem_inter, mem_graphSet, mem_graphSet]
        exact ⟨rfl, hfgi.symm⟩
      have key : ∀ w ∈ W.filter (fun f => graphSet f ∈ S), w i = f i := by
        intro w hw
        by_cases e : w = f
        · rw [e]
        · have hwS : graphSet w ∈ S := (Finset.mem_filter.1 hw).2
          have hin : Nat.pair (i : ℕ) (f i) ∈ graphSet w ∩ graphSet f := by
            rw [hY _ hwS _ hfS (fun e' => e (graphSet_inj e'))]
            exact hYmem
          exact (mem_graphSet w i (f i)).1 (Finset.mem_inter.1 hin).1
      intro a ha b hb
      rw [key a ha, key b hb]
    · right
      intro a ha b hb hab habi
      exact h ⟨a, ha, b, hb, hab, habi⟩
