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
/-- A family of words of length `k` over `ℕ` is a coordinate sunflower if at
every position the words either all agree or are pairwise different. -/
def IsCoordSunflower {k : ℕ} (S : Finset (Fin k → ℕ)) : Prop :=
  ∀ i : Fin k, (∀ u ∈ S, ∀ v ∈ S, u i = v i) ∨
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u i ≠ v i)

/-- Single-exponential Δ-system lemma for words over the infinite alphabet `ℕ`:
more than `C ^ k` distinct words of length `k` contain `r` distinct words that
in every position are either constant or pairwise distinct. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ S : Finset (Fin k → ℕ), S ⊆ W ∧ S.card = r ∧ IsCoordSunflower S

-- @@ Proof
/-- Encode a word as the set of its (position, letter) pairs. -/
def enc {k : ℕ} (f : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair i.val (f i))

lemma mem_enc {k : ℕ} (f : Fin k → ℕ) (n : ℕ) :
    n ∈ enc f ↔ ∃ i : Fin k, Nat.pair i.val (f i) = n := by
  unfold enc
  rw [Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

lemma pair_mem_enc {k : ℕ} (f : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    Nat.pair i.val a ∈ enc f ↔ f i = a := by
  rw [mem_enc]
  constructor
  · rintro ⟨j, hj⟩
    have h := congrArg Nat.unpair hj
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hji : j = i := Fin.ext h1
    subst hji
    exact h2
  · intro h
    exact ⟨i, by rw [h]⟩

lemma enc_injective {k : ℕ} : Function.Injective (enc (k := k)) := by
  intro f g hfg
  funext i
  have hm : Nat.pair i.val (f i) ∈ enc g := by
    rw [← hfg]
    exact (pair_mem_enc f i _).2 rfl
  exact ((pair_mem_enc g i _).1 hm).symm

lemma enc_card {k : ℕ} (f : Fin k → ℕ) : (enc f).card = k := by
  have hinj : Function.Injective (fun i : Fin k => Nat.pair i.val (f i)) := by
    intro i j h
    dsimp only at h
    have h' := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
    exact Fin.ext h'.1
  unfold enc
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem main : Hypothesis → Result := by
  intro hH r
  obtain ⟨C, hC⟩ := hH r
  refine ⟨C, fun k W hW => ?_⟩
  have hinj : Function.Injective (enc (k := k)) := enc_injective
  have hFcard : (W.image enc).card = W.card := Finset.card_image_of_injective W hinj
  obtain ⟨S, hSF, hScard, Y, hY⟩ := hC k (W.image enc)
    (by
      intro A hA
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hA
      exact enc_card f)
    (by rw [hFcard]; exact hW)
  have hTS : (W.filter (fun f => enc f ∈ S)).image enc = S := by
    ext A
    constructor
    · intro hA
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.mem_filter.mp hf).2
    · intro hA
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (hSF hA)
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hA⟩, rfl⟩
  refine ⟨W.filter (fun f => enc f ∈ S), Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := Finset.card_image_of_injective (W.filter (fun f => enc f ∈ S)) hinj
    rw [hTS] at h1
    exact h1.symm.trans hScard
  · intro i
    by_cases h : ∃ u ∈ W.filter (fun f => enc f ∈ S),
        ∃ v ∈ W.filter (fun f => enc f ∈ S), u ≠ v ∧ u i = v i
    · obtain ⟨u, hu, v, hv, huv, hi⟩ := h
      have huS : enc u ∈ S := (Finset.mem_filter.mp hu).2
      have hvS : enc v ∈ S := (Finset.mem_filter.mp hv).2
      have hpY : Nat.pair i.val (u i) ∈ Y := by
        rw [← hY (enc u) huS (enc v) hvS (fun he => huv (hinj he))]
        exact Finset.mem_inter.mpr
          ⟨(pair_mem_enc u i _).2 rfl, (pair_mem_enc v i _).2 hi.symm⟩
      have hall : ∀ w ∈ W.filter (fun f => enc f ∈ S), w i = u i := by
        intro w hw
        by_cases hwu : w = u
        · rw [hwu]
        · have hwS : enc w ∈ S := (Finset.mem_filter.mp hw).2
          rw [← hY (enc w) hwS (enc u) huS (fun he => hwu (hinj he))] at hpY
          exact (pair_mem_enc w i _).1 (Finset.mem_inter.mp hpY).1
      left
      intro a ha b hb
      rw [hall a ha, hall b hb]
    · right
      intro a ha b hb hab hab'
      exact h ⟨a, ha, b, hb, hab, hab'⟩
