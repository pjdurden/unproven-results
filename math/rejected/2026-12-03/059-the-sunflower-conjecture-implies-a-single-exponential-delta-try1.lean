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
/-- The graph of a word, encoded as a finite set of natural numbers. -/
def wordGraph {k : ℕ} (u : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair (i : ℕ) (u i))

lemma mem_wordGraph {k : ℕ} (u : Fin k → ℕ) (j : Fin k) (a : ℕ) :
    Nat.pair (j : ℕ) a ∈ wordGraph u ↔ u j = a := by
  unfold wordGraph
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, h⟩
    have h' := Nat.pair_eq_pair.mp h
    have hij : i = j := Fin.ext h'.1
    subst hij
    exact h'.2
  · intro h
    exact ⟨j, Finset.mem_univ _, by subst h; rfl⟩

lemma wordGraph_card {k : ℕ} (u : Fin k → ℕ) : (wordGraph u).card = k := by
  have hinj : Function.Injective (fun i : Fin k => Nat.pair (i : ℕ) (u i)) := by
    intro i j h
    exact Fin.ext (Nat.pair_eq_pair.mp h).1
  unfold wordGraph
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma wordGraph_injective (k : ℕ) : Function.Injective (@wordGraph k) := by
  intro u v h
  funext i
  have : Nat.pair (i : ℕ) (u i) ∈ wordGraph v := by
    rw [← h, mem_wordGraph]
  rw [mem_wordGraph] at this
  exact this.symm

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨C, hC⟩ := hyp r
  refine ⟨C, fun k W hW => ?_⟩
  have hinj := wordGraph_injective k
  have hunif : ∀ A ∈ W.image wordGraph, A.card = k := by
    intro A hA
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hA
    exact wordGraph_card u
  have hW' : C ^ k < (W.image wordGraph).card := by
    rw [Finset.card_image_of_injective W hinj]
    exact hW
  obtain ⟨S, hSF, hScard, hSun⟩ := hC k (W.image wordGraph) hunif hW'
  obtain ⟨Y, hY⟩ := hSun
  let T : Finset (Fin k → ℕ) := W.filter (fun u => wordGraph u ∈ S)
  have hTmem : ∀ u, u ∈ T ↔ u ∈ W ∧ wordGraph u ∈ S := fun u => Finset.mem_filter
  have hTimg : T.image wordGraph = S := by
    ext A
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((hTmem u).1 hu).2
    · intro hA
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hSF hA)
      exact ⟨u, (hTmem u).2 ⟨hu, hA⟩, rfl⟩
  refine ⟨T, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← hScard, ← hTimg, Finset.card_image_of_injective T hinj]
  · intro i
    by_cases hc : ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u i = v i
    · left
      obtain ⟨u, hu, v, hv, huv, hi⟩ := hc
      have huS : wordGraph u ∈ S := ((hTmem u).1 hu).2
      have hvS : wordGraph v ∈ S := ((hTmem v).1 hv).2
      have hne : wordGraph u ≠ wordGraph v := fun h => huv (hinj h)
      have hmemY : Nat.pair (i : ℕ) (u i) ∈ Y := by
        rw [← hY _ huS _ hvS hne, Finset.mem_inter, mem_wordGraph, mem_wordGraph]
        exact ⟨rfl, hi.symm⟩
      have key : ∀ w ∈ T, w i = u i := by
        intro w hw
        by_cases hwu : w = u
        · rw [hwu]
        · have hwS : wordGraph w ∈ S := ((hTmem w).1 hw).2
          have hne' : wordGraph w ≠ wordGraph u := fun h => hwu (hinj h)
          rw [← hY _ hwS _ huS hne', Finset.mem_inter, mem_wordGraph] at hmemY
          exact hmemY.1
      intro a ha b hb
      rw [key a ha, key b hb]
    · right
      intro a ha b hb hab hi
      exact hc ⟨a, ha, b, hb, hab, hi⟩
