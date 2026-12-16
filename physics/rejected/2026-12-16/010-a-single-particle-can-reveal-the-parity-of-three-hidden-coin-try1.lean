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
/-- The set of open slits when the slits in `D` are always open and the three
shutters `i`, `j`, `k` are opened according to the bits `x`, `y`, `z`. -/
def setting {n : ℕ} (D : Finset (Fin n)) (i j k : Fin n) (x y z : Bool) :
    Finset (Fin n) :=
  D ∪ (bif x then {i} else ∅) ∪ (bif y then {j} else ∅) ∪ (bif z then {k} else ∅)

/-- Probability of each possible record of a one-particle run: either a click at
pixel `o`, or no click at all. -/
def readout (w : World) (S : Finset (Fin w.nPaths)) : Option (Fin w.nOut) → ℝ
  | some o => w.prob S o
  | none => 1 - ∑ o, w.prob S o

/-- Three fair coins `x`, `y`, `z` set the shutters, one particle is sent, and the
observer applies the rule `g` to the record in order to guess the parity of the
three coins. This is the probability that the guess is right. -/
def parityScore (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (g : Option (Fin w.nOut) → Bool) : ℝ :=
  (1 / 8) * ∑ r : Option (Fin w.nOut), ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
    if g r = Bool.xor (Bool.xor x y) z then readout w (setting D i j k x y z) r else 0

/-- For some three distinct single slits and some fixed background of other open
slits, one particle lets an observer guess the parity of three hidden fair bits
with probability strictly better than one half. -/
def Result (w : World) : Prop :=
  ∃ (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths),
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ i ∉ D ∧ j ∉ D ∧ k ∉ D ∧
      ∃ g : Option (Fin w.nOut) → Bool, 1 / 2 < parityScore w D i j k g

-- @@ Proof
/-- Adding elements one at a time, a set function must change at some step. -/
lemma telescope {n : ℕ} (g : Finset (Fin n) → ℝ) (A : Finset (Fin n))
    (h : g A ≠ g ∅) :
    ∃ (a : Fin n) (X : Finset (Fin n)),
      a ∈ A ∧ X ⊆ A ∧ a ∉ X ∧ g (insert a X) ≠ g X := by
  revert h
  refine Finset.induction_on A ?_ ?_
  · intro h
    exact absurd rfl h
  · intro a s ha ih h
    by_cases hs : g s = g ∅
    · exact ⟨a, s, Finset.mem_insert_self a s, Finset.subset_insert a s, ha,
        fun e => h (e.trans hs)⟩
    · obtain ⟨b, X, hb, hX, hbX, hg⟩ := ih hs
      exact ⟨b, X, Finset.mem_insert_of_mem hb,
        hX.trans (Finset.subset_insert a s), hbX, hg⟩

/-- Three-fold telescoping: localise a three-fold difference to single elements. -/
lemma telescope3 {n : ℕ}
    (F : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ)
    (A B C : Finset (Fin n))
    (h : F A B C - F A B ∅ - F A ∅ C + F A ∅ ∅
      - F ∅ B C + F ∅ B ∅ + F ∅ ∅ C - F ∅ ∅ ∅ ≠ 0) :
    ∃ (a : Fin n) (X : Finset (Fin n)) (b : Fin n) (Y : Finset (Fin n))
      (c : Fin n) (Z : Finset (Fin n)),
      a ∈ A ∧ X ⊆ A ∧ a ∉ X ∧ b ∈ B ∧ Y ⊆ B ∧ b ∉ Y ∧ c ∈ C ∧ Z ⊆ C ∧ c ∉ Z ∧
      F (insert a X) (insert b Y) (insert c Z) - F (insert a X) (insert b Y) Z
        - F (insert a X) Y (insert c Z) + F (insert a X) Y Z
        - F X (insert b Y) (insert c Z) + F X (insert b Y) Z
        + F X Y (insert c Z) - F X Y Z ≠ 0 := by
  obtain ⟨a, X, ha, hX, haX, h1⟩ :=
    telescope (fun X => F X B C - F X B ∅ - F X ∅ C + F X ∅ ∅) A (by
      intro e
      apply h
      (try dsimp only at e)
      linarith)
  obtain ⟨b, Y, hb, hY, hbY, h2⟩ :=
    telescope (fun Y => (F (insert a X) Y C - F (insert a X) Y ∅)
      - (F X Y C - F X Y ∅)) B (by
      intro e
      apply h1
      (try dsimp only at e)
      (try dsimp only)
      linarith)
  obtain ⟨c, Z, hc, hZ, hcZ, h3⟩ :=
    telescope (fun Z => F (insert a X) (insert b Y) Z - F (insert a X) Y Z
      - F X (insert b Y) Z + F X Y Z) C (by
      intro e
      apply h2
      (try dsimp only at e)
      (try dsimp only)
      linarith)
  refine ⟨a, X, b, Y, c, Z, ha, hX, haX, hb, hY, hbY, hc, hZ, hcZ, ?_⟩
  intro e
  apply h3
  (try dsimp only)
  linarith

lemma setting_eq {n : ℕ} (X Y Z : Finset (Fin n)) (a b c : Fin n) (x y z : Bool) :
    setting (X ∪ Y ∪ Z) a b c x y z =
      (bif x then insert a X else X) ∪ (bif y then insert b Y else Y)
        ∪ (bif z then insert c Z else Z) := by
  unfold setting
  cases x <;> cases y <;> cases z <;> ext t <;> simp <;> tauto

/-- Total weight of a record over the four odd shutter settings. -/
def oddW (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (r : Option (Fin w.nOut)) : ℝ :=
  readout w (setting D i j k true false false) r
    + readout w (setting D i j k false true false) r
    + readout w (setting D i j k false false true) r
    + readout w (setting D i j k true true true) r

/-- Total weight of a record over the four even shutter settings. -/
def evenW (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (r : Option (Fin w.nOut)) : ℝ :=
  readout w (setting D i j k false false false) r
    + readout w (setting D i j k true true false) r
    + readout w (setting D i j k true false true) r
    + readout w (setting D i j k false true true) r

lemma readout_sum (w : World) (S : Finset (Fin w.nPaths)) :
    ∑ r : Option (Fin w.nOut), readout w S r = 1 := by
  rw [Fintype.sum_option]
  show (1 - ∑ o, w.prob S o) + ∑ o, w.prob S o = 1
  ring

lemma odd_total (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths) :
    ∑ r : Option (Fin w.nOut), oddW w D i j k r = 4 := by
  simp only [oddW, Finset.sum_add_distrib, readout_sum]
  norm_num

lemma even_total (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths) :
    ∑ r : Option (Fin w.nOut), evenW w D i j k r = 4 := by
  simp only [evenW, Finset.sum_add_distrib, readout_sum]
  norm_num

lemma pick (q : Bool → Bool → Bool → ℝ) (b : Bool) :
    (∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
      if b = Bool.xor (Bool.xor x y) z then q x y z else 0) =
    if b = true then
      q true false false + q false true false + q false false true + q true true true
    else
      q false false false + q true true false + q true false true
        + q false true true := by
  cases b <;> simp [Fintype.sum_bool] <;> ring

lemma score_eq (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (g : Option (Fin w.nOut) → Bool) :
    parityScore w D i j k g =
      (1 / 8) * ∑ r : Option (Fin w.nOut),
        if g r = true then oddW w D i j k r else evenW w D i j k r := by
  unfold parityScore
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact pick (fun x y z => readout w (setting D i j k x y z) r) (g r)

/-- Guessing the heavier side beats the average as soon as one record is biased. -/
lemma best_guess {ι : Type} [Fintype ι] (u v : ι → ℝ) (r0 : ι) (h : u r0 ≠ v r0) :
    ∑ r, (u r + v r) / 2 <
      ∑ r, if decide (v r ≤ u r) = true then u r else v r := by
  apply Finset.sum_lt_sum
  · intro r _
    show (u r + v r) / 2 ≤ if decide (v r ≤ u r) = true then u r else v r
    by_cases hr : v r ≤ u r
    · rw [if_pos (decide_eq_true hr)]
      linarith
    · have h2 : ¬ (decide (v r ≤ u r) = true) := by simpa using hr
      have h3 : u r < v r := not_le.mp hr
      rw [if_neg h2]
      linarith
  · refine ⟨r0, Finset.mem_univ r0, ?_⟩
    show (u r0 + v r0) / 2 < if decide (v r0 ≤ u r0) = true then u r0 else v r0
    by_cases hr : v r0 ≤ u r0
    · have h3 : v r0 < u r0 := lt_of_le_of_ne hr (Ne.symm h)
      rw [if_pos (decide_eq_true hr)]
      linarith
    · have h2 : ¬ (decide (v r0 ≤ u r0) = true) := by simpa using hr
      have h3 : u r0 < v r0 := not_le.mp hr
      rw [if_neg h2]
      linarith

lemma advantage (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (o : Fin w.nOut) (h : oddW w D i j k (some o) ≠ evenW w D i j k (some o)) :
    ∃ g : Option (Fin w.nOut) → Bool, 1 / 2 < parityScore w D i j k g := by
  refine ⟨fun r => decide (evenW w D i j k r ≤ oddW w D i j k r), ?_⟩
  have hb := best_guess (oddW w D i j k) (evenW w D i j k) (some o) h
  have ht : ∑ r : Option (Fin w.nOut),
      (oddW w D i j k r + evenW w D i j k r) / 2 = 4 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, odd_total, even_total]
    norm_num
  have hs : parityScore w D i j k
      (fun r => decide (evenW w D i j k r ≤ oddW w D i j k r)) =
      (1 / 8) * ∑ r : Option (Fin w.nOut),
        if decide (evenW w D i j k r ≤ oddW w D i j k r) = true
          then oddW w D i j k r else evenW w D i j k r :=
    score_eq w D i j k _
  rw [hs]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨A, B, C, o, dAB, dBC, dAC, h⟩ := hw
  obtain ⟨a, X, b, Y, c, Z, ha, hX, haX, hb, hY, hbY, hc, hZ, hcZ, hT⟩ :=
    telescope3 (fun X Y Z => w.prob (X ∪ Y ∪ Z) o) A B C (by
      intro e
      apply h
      have h0 := w.blocked o
      simp only [Finset.union_empty, Finset.empty_union, h0] at e
      unfold I3
      linarith)
  have hab : a ≠ b := by
    intro e
    rw [← e] at hb
    exact Finset.disjoint_left.mp dAB ha hb
  have hbc : b ≠ c := by
    intro e
    rw [← e] at hc
    exact Finset.disjoint_left.mp dBC hb hc
  have hac : a ≠ c := by
    intro e
    rw [← e] at hc
    exact Finset.disjoint_left.mp dAC ha hc
  have haD : a ∉ X ∪ Y ∪ Z := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨haX, fun t => Finset.disjoint_left.mp dAB ha (hY t)⟩,
      fun t => Finset.disjoint_left.mp dAC ha (hZ t)⟩
  have hbD : b ∉ X ∪ Y ∪ Z := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨fun t => Finset.disjoint_left.mp dAB (hX t) hb, hbY⟩,
      fun t => Finset.disjoint_left.mp dBC hb (hZ t)⟩
  have hcD : c ∉ X ∪ Y ∪ Z := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨fun t => Finset.disjoint_left.mp dAC (hX t) hc,
      fun t => Finset.disjoint_left.mp dBC (hY t) hc⟩, hcZ⟩
  have hne : oddW w (X ∪ Y ∪ Z) a b c (some o) ≠ evenW w (X ∪ Y ∪ Z) a b c (some o) := by
    intro e
    apply hT
    have s := setting_eq X Y Z a b c
    have e' : w.prob (setting (X ∪ Y ∪ Z) a b c true false false) o
        + w.prob (setting (X ∪ Y ∪ Z) a b c false true false) o
        + w.prob (setting (X ∪ Y ∪ Z) a b c false false true) o
        + w.prob (setting (X ∪ Y ∪ Z) a b c true true true) o
        = w.prob (setting (X ∪ Y ∪ Z) a b c false false false) o
        + w.prob (setting (X ∪ Y ∪ Z) a b c true true false) o
        + w.prob (setting (X ∪ Y ∪ Z) a b c true false true) o
        + w.prob (setting (X ∪ Y ∪ Z) a b c false true true) o := e
    simp only [s, cond_true, cond_false] at e'
    (try dsimp only)
    linarith
  unfold Result
  exact ⟨X ∪ Y ∪ Z, a, b, c, hab, hbc, hac, haD, hbD, hcD,
    advantage w (X ∪ Y ∪ Z) a b c o hne⟩

/-- Conversely, any parity advantage forces third-order interference. -/
theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  obtain ⟨D, i, j, k, hij, hjk, hik, hiD, hjD, hkD, g, hg⟩ := hR
  by_contra hn
  have hjk' : Disjoint ({j} : Finset (Fin w.nPaths)) {k} :=
    Finset.disjoint_singleton_right.mpr (by simp [Ne.symm hjk])
  have hz : ∀ o : Fin w.nOut,
      oddW w D i j k (some o) = evenW w D i j k (some o) := by
    intro o
    have h1 : I3 w (D ∪ {i}) {j} {k} o = 0 := by
      by_contra hh
      exact hn ⟨D ∪ {i}, {j}, {k}, o,
        Finset.disjoint_singleton_right.mpr (by simp [hjD, Ne.symm hij]), hjk',
        Finset.disjoint_singleton_right.mpr (by simp [hkD, Ne.symm hik]), hh⟩
    have h2 : I3 w D {j} {k} o = 0 := by
      by_contra hh
      exact hn ⟨D, {j}, {k}, o, Finset.disjoint_singleton_right.mpr hjD, hjk',
        Finset.disjoint_singleton_right.mpr hkD, hh⟩
    unfold I3 at h1 h2
    show w.prob (D ∪ {i} ∪ ∅ ∪ ∅) o + w.prob (D ∪ ∅ ∪ {j} ∪ ∅) o
        + w.prob (D ∪ ∅ ∪ ∅ ∪ {k}) o + w.prob (D ∪ {i} ∪ {j} ∪ {k}) o
      = w.prob (D ∪ ∅ ∪ ∅ ∪ ∅) o + w.prob (D ∪ {i} ∪ {j} ∪ ∅) o
        + w.prob (D ∪ {i} ∪ ∅ ∪ {k}) o + w.prob (D ∪ ∅ ∪ {j} ∪ {k}) o
    simp only [Finset.union_empty]
    linarith
  have hnone : oddW w D i j k none = evenW w D i j k none := by
    have h4 := odd_total w D i j k
    have h5 := even_total w D i j k
    rw [Fintype.sum_option] at h4 h5
    have h6 : ∑ o : Fin w.nOut, oddW w D i j k (some o)
        = ∑ o : Fin w.nOut, evenW w D i j k (some o) :=
      Finset.sum_congr rfl (fun o _ => hz o)
    linarith
  have hall : ∀ r : Option (Fin w.nOut), oddW w D i j k r = evenW w D i j k r := by
    intro r
    cases r with
    | none => exact hnone
    | some o => exact hz o
  have hs : ∑ r : Option (Fin w.nOut),
      (if g r = true then oddW w D i j k r else evenW w D i j k r) = 4 := by
    refine Eq.trans ?_ (odd_total w D i j k)
    apply Finset.sum_congr rfl
    intro r _
    simp [hall r]
  rw [score_eq, hs] at hg
  norm_num at hg

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun h => hw (reverse w h)⟩
