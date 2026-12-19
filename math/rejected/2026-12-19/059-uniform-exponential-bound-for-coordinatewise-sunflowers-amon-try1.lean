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
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ T : Finset (Fin k → ℕ), T ⊆ W ∧ T.card = r ∧
      ∀ i : Fin k, (∀ u ∈ T, ∀ v ∈ T, u i = v i) ∨
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u i ≠ v i)

-- @@ Proof
def encodeWord {k : ℕ} (w : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair i.val (w i))

theorem mem_encodeWord {k : ℕ} (w : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    Nat.pair i.val a ∈ encodeWord w ↔ w i = a := by
  unfold encodeWord
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, _, hj⟩
    have hj' := Nat.pair_eq_pair.mp hj
    have hji : j = i := Fin.ext hj'.1
    subst hji
    exact hj'.2
  · intro h
    exact ⟨i, Finset.mem_univ _, by rw [h]⟩

theorem card_encodeWord {k : ℕ} (w : Fin k → ℕ) : (encodeWord w).card = k := by
  have hinj : Function.Injective (fun i : Fin k => Nat.pair i.val (w i)) := by
    intro i j hij
    exact Fin.ext (Nat.pair_eq_pair.mp hij).1
  unfold encodeWord
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem encodeWord_injective {k : ℕ} : Function.Injective (@encodeWord k) := by
  intro u v huv
  funext i
  have h : Nat.pair i.val (u i) ∈ encodeWord v := by
    rw [← huv, mem_encodeWord]
  rw [mem_encodeWord] at h
  exact h.symm

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨C, hC⟩ := hyp r
  refine ⟨C, ?_⟩
  intro k W hW
  have hinj : Function.Injective (@encodeWord k) := encodeWord_injective
  have hFcard : (W.image encodeWord).card = W.card :=
    Finset.card_image_of_injective W hinj
  have hFk : ∀ A ∈ W.image encodeWord, A.card = k := by
    intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨w, _, rfl⟩ := hA
    exact card_encodeWord w
  obtain ⟨S, hSF, hScard, hSun⟩ :=
    hC k (W.image encodeWord) hFk (by rw [hFcard]; exact hW)
  obtain ⟨Y, hY⟩ := hSun
  refine ⟨W.filter (fun w => encodeWord w ∈ S), Finset.filter_subset _ _, ?_, ?_⟩
  · have himg : (W.filter (fun w => encodeWord w ∈ S)).image encodeWord = S := by
      ext A
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨_, hw⟩, rfl⟩
        exact hw
      · intro hA
        have hAF := hSF hA
        rw [Finset.mem_image] at hAF
        obtain ⟨w, hwW, rfl⟩ := hAF
        exact ⟨w, ⟨hwW, hA⟩, rfl⟩
    have hc := Finset.card_image_of_injective (W.filter (fun w => encodeWord w ∈ S)) hinj
    rw [himg] at hc
    rw [← hc]
    exact hScard
  · intro i
    by_cases h : ∀ u ∈ W.filter (fun w => encodeWord w ∈ S),
        ∀ v ∈ W.filter (fun w => encodeWord w ∈ S), u i = v i
    · exact Or.inl h
    · right
      push_neg at h
      obtain ⟨u0, hu0, v0, hv0, hne0⟩ := h
      have hu0S : encodeWord u0 ∈ S := (Finset.mem_filter.mp hu0).2
      have hv0S : encodeWord v0 ∈ S := (Finset.mem_filter.mp hv0).2
      intro u hu v hv huv heq
      have huS : encodeWord u ∈ S := (Finset.mem_filter.mp hu).2
      have hvS : encodeWord v ∈ S := (Finset.mem_filter.mp hv).2
      have hmem : Nat.pair i.val (u i) ∈ Y := by
        rw [← hY (encodeWord u) huS (encodeWord v) hvS (fun h' => huv (hinj h')),
          Finset.mem_inter, mem_encodeWord, mem_encodeWord]
        exact ⟨rfl, heq.symm⟩
      have huv0 : u0 ≠ v0 := fun h' => hne0 (by rw [h'])
      rw [← hY (encodeWord u0) hu0S (encodeWord v0) hv0S (fun h' => huv0 (hinj h')),
        Finset.mem_inter, mem_encodeWord, mem_encodeWord] at hmem
      exact hne0 (hmem.1.trans hmem.2.symm)
