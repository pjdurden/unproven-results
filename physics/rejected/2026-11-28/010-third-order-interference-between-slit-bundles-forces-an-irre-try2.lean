-- @@ Hyp
/-- A finite multi-path ("multi-slit") interference experiment, described only
through its observed detection statistics.

* `nPaths`: number of paths (slits) through which a particle can travel.
* `nOut`: number of detector outcomes (detector pixels).
* `prob S o`: the probability that one emitted particle is recorded at outcome `o`
  when exactly the slits in `S` are open. This is the quantum measure of the
  event "the particle went through `S` and landed at `o`". It is not normalised
  for each configuration, because blocked slits absorb particles.

The fields are only kinematic modelling assumptions. No probability rule
(squared amplitudes or anything else) is assumed, so the answer to whether
irreducible three-path interference exists is left open. -/
structure World : Type where
  nPaths : ℕ
  nOut : ℕ
  prob : Finset (Fin nPaths) → Fin nOut → ℝ
  /-- probabilities are nonnegative -/
  nonneg : ∀ S o, 0 ≤ prob S o
  /-- with every slit closed, nothing reaches the detector -/
  blocked : ∀ o, prob ∅ o = 0
  /-- at most one detection per emitted particle -/
  subnormalized : ∀ S, ∑ o, prob S o ≤ 1

/-- Sorkin's second-order interference term (ordinary two-path interference). -/
def I2 (w : World) (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  w.prob (A ∪ B) o - w.prob A o - w.prob B o

/-- Sorkin's third-order interference term. It is identically zero (on disjoint
path sets) in every theory where probability is the squared modulus of a sum of
amplitudes (the Born rule), i.e. in quantum theory. -/
def I3 (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  w.prob (A ∪ B ∪ C) o - w.prob (A ∪ B) o - w.prob (B ∪ C) o - w.prob (A ∪ C) o
    + w.prob A o + w.prob B o + w.prob C o

/-- The claim of genuine third-order interference (Sorkin 1994): in this world,
some three mutually disjoint sets of paths interfere in a way that cannot be
reduced to pairwise interference. That is, Sorkin's third-order term is nonzero
at some detector outcome. -/
def Hypothesis (w : World) : Prop :=
  ∃ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint A B ∧ Disjoint B C ∧ Disjoint A C ∧ I3 w A B C o ≠ 0

/-- Detection statistics of a toy three-slit world: a click only when all three
slits are open. -/
def p3 (S : Finset (Fin 3)) (_ : Fin 1) : ℝ := if S = Finset.univ then 1 else 0

lemma p3_I3 :
    p3 ({0} ∪ {1} ∪ {2}) 0 - p3 ({0} ∪ {1}) 0 - p3 ({1} ∪ {2}) 0 - p3 ({0} ∪ {2}) 0
      + p3 {0} 0 + p3 {1} 0 + p3 {2} 0 = 1 := by
  have h1 : ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) = Finset.univ := by decide
  have h2 : ({0} ∪ {1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h3 : ({1} ∪ {2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h4 : ({0} ∪ {2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h5 : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h6 : ({1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h7 : ({2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  unfold p3
  simp only [h1, h2, h3, h4, h5, h6, h7, if_true, if_false]
  norm_num

/-- A post-quantum toy world. -/
def w3 : World where
  nPaths := 3
  nOut := 1
  prob := p3
  nonneg := by
    intro S o
    unfold p3
    split_ifs <;> norm_num
  blocked := by
    intro o
    have h : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
    unfold p3
    simp only [h, if_false]
  subnormalized := by
    intro S
    rw [Fin.sum_univ_one]
    unfold p3
    split_ifs <;> norm_num

lemma w3_I3 :
    I3 w3 ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
      (0 : Fin 1) = 1 := p3_I3

lemma d01 : Disjoint ({0} : Finset (Fin 3)) {1} := by simp
lemma d12 : Disjoint ({1} : Finset (Fin 3)) {2} := by simp
lemma d02 : Disjoint ({0} : Finset (Fin 3)) {2} := by simp

theorem sat : ∃ w, Hypothesis w :=
  ⟨w3, ({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({2} : Finset (Fin 3)),
    (0 : Fin 1), d01, d12, d02, ne_of_eq_of_ne w3_I3 one_ne_zero⟩

/-- A world where no particle is ever detected, so it has no interference of any order. -/
def w0 : World where
  nPaths := 3
  nOut := 1
  prob := fun _ _ => 0
  nonneg := fun _ _ => le_refl 0
  blocked := fun _ => rfl
  subnormalized := by intro S; simp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨w0, ?_⟩
  rintro ⟨A, B, C, o, -, -, -, h⟩
  apply h
  simp [I3, w0]

-- @@ Stmt
/-- Irreducible interference coefficient of a set `T` of individual slits at
outcome `o` (the Möbius coefficient of the detection statistics). For `n`
single slits it is Sorkin's `n`-th order interference term on those slits. -/
def kappa (w : World) (T : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T \ U).card * w.prob U o

/-- Some set of at least three individual slits carries a nonzero irreducible
interference term at some detector outcome. -/
def Result (w : World) : Prop :=
  ∃ (T : Finset (Fin w.nPaths)) (o : Fin w.nOut), 3 ≤ T.card ∧ kappa w T o ≠ 0

-- @@ Proof
lemma sum_powerset_sign {α : Type*} [DecidableEq α] (X : Finset α) (hX : X ≠ ∅) :
    ∑ V ∈ X.powerset, (-1 : ℝ) ^ V.card = 0 := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX
  have hxe : x ∉ X.erase x := fun h => (Finset.mem_erase.mp h).1 rfl
  rw [← Finset.insert_erase hx, Finset.sum_powerset_insert hxe, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  rw [Finset.mem_powerset] at ht
  have hxt : x ∉ t := fun h => hxe (ht h)
  rw [Finset.card_insert_eq_ite, if_neg hxt]
  rw [pow_succ]
  ring

set_option maxHeartbeats 1600000 in
lemma prob_eq_sum_kappa (w : World) (S : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    w.prob S o = ∑ T ∈ S.powerset, kappa w T o := by
  have key : ∀ U ∈ S.powerset,
      (∑ T ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (T \ U).card * w.prob U o else 0)
        = if U = S then w.prob U o else 0 := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hre : (∑ T ∈ S.powerset.filter (fun T' => U ⊆ T'), (-1 : ℝ) ^ (T \ U).card)
        = ∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card := by
      refine Finset.sum_nbij' (fun T => T \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hT.1 hx.1, hx.2⟩
      · intro V hV
        simp only [Finset.mem_filter, Finset.mem_powerset] at hV ⊢
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hU h
          · exact (Finset.mem_sdiff.mp (hV h)).1
        · intro x hx
          exact Finset.mem_union_left V hx
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        show U ∪ (T \ U) = T
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact hT.2 h
          · exact h
        · intro h
          by_cases hx : x ∈ U
          · exact Or.inl hx
          · exact Or.inr ⟨h, hx⟩
      · intro V hV
        simp only [Finset.mem_powerset] at hV
        show (U ∪ V) \ U = V
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact absurd h h'
          · exact h
        · intro h
          exact ⟨Or.inr h, (Finset.mem_sdiff.mp (hV h)).2⟩
      · intro T _
        rfl
    have hlast : (∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card) * w.prob U o
        = if U = S then w.prob U o else 0 := by
      by_cases h : U = S
      · subst h
        simp
      · rw [if_neg h, sum_powerset_sign (S \ U) ?_, zero_mul]
        intro h'
        exact h (Finset.Subset.antisymm hU (Finset.sdiff_eq_empty_iff_subset.mp h'))
    calc (∑ T ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (T \ U).card * w.prob U o else 0)
        = ∑ T ∈ S.powerset.filter (fun T' => U ⊆ T'),
            (-1 : ℝ) ^ (T \ U).card * w.prob U o := (Finset.sum_filter _ _).symm
      _ = (∑ T ∈ S.powerset.filter (fun T' => U ⊆ T'), (-1 : ℝ) ^ (T \ U).card)
            * w.prob U o := by rw [Finset.sum_mul]
      _ = (∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card) * w.prob U o := by rw [hre]
      _ = if U = S then w.prob U o else 0 := hlast
  have step1 : ∀ T ∈ S.powerset, kappa w T o =
      ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (T \ U).card * w.prob U o else 0 := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    have hf : S.powerset.filter (fun U => U ⊆ T) = T.powerset := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hT, h⟩⟩
    unfold kappa
    rw [← hf]
    exact Finset.sum_filter _ _
  symm
  calc ∑ T ∈ S.powerset, kappa w T o
      = ∑ T ∈ S.powerset, ∑ U ∈ S.powerset,
          (if U ⊆ T then (-1 : ℝ) ^ (T \ U).card * w.prob U o else 0) :=
        Finset.sum_congr rfl step1
    _ = ∑ U ∈ S.powerset, ∑ T ∈ S.powerset,
          (if U ⊆ T then (-1 : ℝ) ^ (T \ U).card * w.prob U o else 0) :=
        Finset.sum_comm
    _ = ∑ U ∈ S.powerset, (if U = S then w.prob U o else 0) :=
        Finset.sum_congr rfl key
    _ = w.prob S o := by simp

lemma kappa_empty (w : World) (o : Fin w.nOut) : kappa w ∅ o = 0 := by
  simp [kappa, w.blocked]

lemma prob_eq_sum_sub (w : World) {X S : Finset (Fin w.nPaths)} (hS : S ⊆ X)
    (o : Fin w.nOut) :
    w.prob S o = ∑ U ∈ X.powerset, if U ⊆ S then kappa w U o else 0 := by
  have hf : X.powerset.filter (fun U => U ⊆ S) = S.powerset := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hS, h⟩⟩
  calc w.prob S o = ∑ U ∈ S.powerset, kappa w U o := prob_eq_sum_kappa w S o
    _ = ∑ U ∈ X.powerset.filter (fun U => U ⊆ S), kappa w U o := by rw [hf]
    _ = _ := Finset.sum_filter _ _

set_option maxHeartbeats 1600000 in
lemma I3_eq_sum (w : World) (A B C : Finset (Fin w.nPaths)) (hAB : Disjoint A B)
    (hBC : Disjoint B C) (hAC : Disjoint A C) (o : Fin w.nOut) :
    I3 w A B C o = ∑ U ∈ (A ∪ B ∪ C).powerset,
      if ¬ U ⊆ A ∪ B ∧ ¬ U ⊆ B ∪ C ∧ ¬ U ⊆ A ∪ C then kappa w U o else 0 := by
  have sX : A ∪ B ∪ C ⊆ A ∪ B ∪ C := Finset.Subset.refl _
  have sAB : A ∪ B ⊆ A ∪ B ∪ C := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  have sBC : B ∪ C ⊆ A ∪ B ∪ C := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  have sAC : A ∪ C ⊆ A ∪ B ∪ C := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  have sA : A ⊆ A ∪ B ∪ C := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  have sB : B ⊆ A ∪ B ∪ C := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  have sC : C ⊆ A ∪ B ∪ C := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  unfold I3
  rw [prob_eq_sum_sub w sX o, prob_eq_sum_sub w sAB o, prob_eq_sum_sub w sBC o,
    prob_eq_sum_sub w sAC o, prob_eq_sum_sub w sA o, prob_eq_sum_sub w sB o,
    prob_eq_sum_sub w sC o]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro U hU
  have hUX : U ⊆ A ∪ B ∪ C := Finset.mem_powerset.mp hU
  have hA : U ⊆ A ↔ U ⊆ A ∪ B ∧ U ⊆ A ∪ C := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro x hx; exact Finset.mem_union_left B (h hx)
      · intro x hx; exact Finset.mem_union_left C (h hx)
    · rintro ⟨h1, h2⟩ x hx
      rcases Finset.mem_union.mp (h1 hx) with h | h
      · exact h
      · rcases Finset.mem_union.mp (h2 hx) with h' | h'
        · exact h'
        · exact absurd h' (Finset.disjoint_left.mp hBC h)
  have hB : U ⊆ B ↔ U ⊆ A ∪ B ∧ U ⊆ B ∪ C := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro x hx; exact Finset.mem_union_right A (h hx)
      · intro x hx; exact Finset.mem_union_left C (h hx)
    · rintro ⟨h1, h2⟩ x hx
      rcases Finset.mem_union.mp (h2 hx) with h | h
      · exact h
      · rcases Finset.mem_union.mp (h1 hx) with h' | h'
        · exact absurd h (Finset.disjoint_left.mp hAC h')
        · exact h'
  have hC : U ⊆ C ↔ U ⊆ B ∪ C ∧ U ⊆ A ∪ C := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro x hx; exact Finset.mem_union_right B (h hx)
      · intro x hx; exact Finset.mem_union_right A (h hx)
    · rintro ⟨h1, h2⟩ x hx
      rcases Finset.mem_union.mp (h1 hx) with h | h
      · rcases Finset.mem_union.mp (h2 hx) with h' | h'
        · exact absurd h (Finset.disjoint_left.mp hAB h')
        · exact h'
      · exact h
  have hk : U ⊆ A ∪ B → U ⊆ B ∪ C → U ⊆ A ∪ C → kappa w U o = 0 := by
    intro p q r
    have hUA := hA.mpr ⟨p, r⟩
    have hUB := hB.mpr ⟨p, q⟩
    have hU0 : U = ∅ := by
      apply Finset.subset_empty.mp
      intro x hx
      exact (Finset.disjoint_left.mp hAB (hUA hx) (hUB hx)).elim
    rw [hU0]
    exact kappa_empty w o
  rw [if_pos hUX]
  by_cases p : U ⊆ A ∪ B <;> by_cases q : U ⊆ B ∪ C <;> by_cases r : U ⊆ A ∪ C <;>
    first
    | (rw [hk p q r]; simp)
    | (simp [hA, hB, hC, p, q, r] <;> ring)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, hI⟩
  rw [I3_eq_sum w A B C hAB hBC hAC o] at hI
  obtain ⟨U, hU, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  have hne' : (if ¬ U ⊆ A ∪ B ∧ ¬ U ⊆ B ∪ C ∧ ¬ U ⊆ A ∪ C then kappa w U o else 0)
      ≠ 0 := hne
  by_cases hc : ¬ U ⊆ A ∪ B ∧ ¬ U ⊆ B ∪ C ∧ ¬ U ⊆ A ∪ C
  · rw [if_pos hc] at hne'
    refine ⟨U, o, ?_, hne'⟩
    have hX : U ⊆ A ∪ B ∪ C := Finset.mem_powerset.mp hU
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨c, hcU, hcAB⟩ := Finset.not_subset.mp h1
    obtain ⟨a, haU, haBC⟩ := Finset.not_subset.mp h2
    obtain ⟨b, hbU, hbAC⟩ := Finset.not_subset.mp h3
    have hcC : c ∈ C := by
      rcases Finset.mem_union.mp (hX hcU) with h | h
      · exact absurd h hcAB
      · exact h
    have haA : a ∈ A := by
      rcases Finset.mem_union.mp (hX haU) with h | h
      · rcases Finset.mem_union.mp h with h' | h'
        · exact h'
        · exact absurd (Finset.mem_union_left C h') haBC
      · exact absurd (Finset.mem_union_right B h) haBC
    have hbB : b ∈ B := by
      rcases Finset.mem_union.mp (hX hbU) with h | h
      · rcases Finset.mem_union.mp h with h' | h'
        · exact absurd (Finset.mem_union_left C h') hbAC
        · exact h'
      · exact absurd (Finset.mem_union_right A h) hbAC
    have hab : a ≠ b := fun e =>
      Finset.disjoint_left.mp hAB haA (by rw [e]; exact hbB)
    have hac : a ≠ c := fun e =>
      Finset.disjoint_left.mp hAC haA (by rw [e]; exact hcC)
    have hbc : b ≠ c := fun e =>
      Finset.disjoint_left.mp hBC hbB (by rw [e]; exact hcC)
    have hcard : ({a, b, c} : Finset (Fin w.nPaths)).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hsub : ({a, b, c} : Finset (Fin w.nPaths)) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    calc 3 = ({a, b, c} : Finset (Fin w.nPaths)).card := hcard.symm
      _ ≤ U.card := Finset.card_le_card hsub
  · exact absurd (if_neg hc) hne'

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨T, o, -, h⟩
  apply h
  simp [kappa, w0]
