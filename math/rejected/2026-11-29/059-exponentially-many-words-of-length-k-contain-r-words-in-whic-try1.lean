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
/-- For each `r` there is `C` such that every set of more than `C ^ k` words of
length `k` over `ℕ` contains `r` distinct words in which each coordinate is
either constant or takes pairwise distinct values. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ S ⊆ W, S.card = r ∧ ∀ i : Fin k,
      (∀ u ∈ S, ∀ v ∈ S, u i = v i) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u i ≠ v i)

-- @@ Proof
/-- The graph of a word, coded as a finite set of naturals. -/
def enc (k : ℕ) (w : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair (i : ℕ) (w i))

lemma enc_pair_inj {k : ℕ} (w : Fin k → ℕ) :
    Function.Injective (fun i : Fin k => Nat.pair (i : ℕ) (w i)) := by
  intro i j h
  have h2 := congrArg Nat.unpair h
  simp only [Nat.unpair_pair] at h2
  exact Fin.ext (congrArg Prod.fst h2)

lemma pair_mem_enc {k : ℕ} (w : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    Nat.pair (i : ℕ) a ∈ enc k w ↔ w i = a := by
  unfold enc
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, h⟩
    have h2 := congrArg Nat.unpair h
    simp only [Nat.unpair_pair] at h2
    have hj : j = i := Fin.ext (congrArg Prod.fst h2)
    subst hj
    exact congrArg Prod.snd h2
  · intro h
    exact ⟨i, Finset.mem_univ _, by rw [h]⟩

lemma card_enc {k : ℕ} (w : Fin k → ℕ) : (enc k w).card = k := by
  unfold enc
  rw [Finset.card_image_of_injective _ (enc_pair_inj w)]
  simp

lemma enc_inj {k : ℕ} : Function.Injective (enc k) := by
  intro w v h
  funext i
  have h1 : Nat.pair (i : ℕ) (w i) ∈ enc k w := (pair_mem_enc w i (w i)).2 rfl
  rw [h] at h1
  exact ((pair_mem_enc v i (w i)).1 h1).symm

theorem main : Hypothesis → Result := by
  intro H r
  obtain ⟨C, hC⟩ := H r
  refine ⟨C, fun k W hW => ?_⟩
  have hFcard : (W.image (enc k)).card = W.card :=
    Finset.card_image_of_injective _ enc_inj
  have hunif : ∀ A ∈ W.image (enc k), A.card = k := by
    intro A hA
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA
    exact card_enc w
  obtain ⟨S, hSF, hScard, Y, hY⟩ :=
    hC k (W.image (enc k)) hunif (by rw [hFcard]; exact hW)
  set S' := W.filter (fun w => enc k w ∈ S)
  have himg : S'.image (enc k) = S := by
    ext A
    constructor
    · intro hA
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.mem_filter.mp hw).2
    · intro hA
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hSF hA)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hA⟩, rfl⟩
  have hmem : ∀ w ∈ S', enc k w ∈ S := fun w hw => (Finset.mem_filter.mp hw).2
  refine ⟨S', Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := Finset.card_image_of_injective S' (enc_inj (k := k))
    rw [himg] at h1
    omega
  · intro i
    by_cases h : ∃ u ∈ S', ∃ v ∈ S', u ≠ v ∧ u i = v i
    · obtain ⟨u, hu, v, hv, huv, he⟩ := h
      have hpY : Nat.pair (i : ℕ) (u i) ∈ Y := by
        rw [← hY (enc k u) (hmem u hu) (enc k v) (hmem v hv) (enc_inj.ne huv)]
        exact Finset.mem_inter.mpr
          ⟨(pair_mem_enc u i _).2 rfl, (pair_mem_enc v i _).2 he.symm⟩
      have hall : ∀ w ∈ S', w i = u i := by
        intro w hw
        by_cases hwu : w = u
        · rw [hwu]
        · rw [← hY (enc k w) (hmem w hw) (enc k u) (hmem u hu) (enc_inj.ne hwu)] at hpY
          exact (pair_mem_enc w i _).1 (Finset.mem_inter.mp hpY).1
      left
      intro a ha b hb
      rw [hall a ha, hall b hb]
    · right
      intro a ha b hb hab hei
      exact h ⟨a, ha, b, hb, hab, hei⟩
