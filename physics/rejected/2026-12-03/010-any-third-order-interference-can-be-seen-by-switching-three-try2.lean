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
/-- Third-order interference among three single slits `i, j, k`, measured while the
slits in `D` are held open as a fixed background in all eight configurations. -/
def bgI3 (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (o : Fin w.nOut) : ℝ :=
  w.prob (D ∪ {i} ∪ {j} ∪ {k}) o - w.prob (D ∪ {i} ∪ {j}) o - w.prob (D ∪ {i} ∪ {k}) o
    - w.prob (D ∪ {j} ∪ {k}) o + w.prob (D ∪ {i}) o + w.prob (D ∪ {j}) o
    + w.prob (D ∪ {k}) o - w.prob D o

/-- Some three distinct individual slits, toggled on top of a fixed background of other
open slits, show nonzero third-order interference at some detector pixel. -/
def Result (w : World) : Prop :=
  ∃ (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths) (o : Fin w.nOut),
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ i ∉ D ∧ j ∉ D ∧ k ∉ D ∧ bgI3 w D i j k o ≠ 0

-- @@ Proof
/-- Finite difference: the change in `g` when the slits `X` are opened on top of `E`. -/
def dif {n : ℕ} (X : Finset (Fin n)) (g : Finset (Fin n) → ℝ) (E : Finset (Fin n)) : ℝ :=
  g (E ∪ X) - g E

lemma dif_insert {n : ℕ} (g : Finset (Fin n) → ℝ) (a : Fin n) (X E : Finset (Fin n)) :
    dif (insert a X) g E = dif X g (insert a E) + dif {a} g E := by
  have h1 : E ∪ insert a X = insert a E ∪ X := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert] <;> tauto
  have h2 : E ∪ {a} = insert a E := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  simp only [dif]
  rw [h1, h2]
  ring

lemma dif_comm {n : ℕ} (X Y : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (E : Finset (Fin n)) : dif X (dif Y g) E = dif Y (dif X g) E := by
  have h : E ∪ X ∪ Y = E ∪ Y ∪ X := by
    ext x
    simp only [Finset.mem_union] <;> tauto
  simp only [dif]
  rw [h]
  ring

lemma dif_comm_fun {n : ℕ} (X Y : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    dif X (dif Y g) = dif Y (dif X g) :=
  funext (dif_comm X Y g)

lemma gen {n : ℕ} (g : Finset (Fin n) → ℝ) (Z : Finset (Fin n))
    (h1 : ∀ (a : Fin n) (D : Finset (Fin n)), a ∉ Z → a ∉ D → Disjoint D Z →
      dif {a} g D = 0) :
    ∀ (A D : Finset (Fin n)), Disjoint A Z → Disjoint D Z → Disjoint A D →
      dif A g D = 0 := by
  intro A
  refine Finset.induction_on A ?_ ?_
  · intro D _ _ _
    simp [dif]
  · intro a s ha ih D hAZ hDZ hAD
    rw [Finset.disjoint_insert_left] at hAZ hAD
    have e1 : dif s g (insert a D) = 0 :=
      ih (insert a D) hAZ.2 (Finset.disjoint_insert_left.mpr ⟨hAZ.1, hDZ⟩)
        (Finset.disjoint_insert_right.mpr ⟨ha, hAD.2⟩)
    have e2 : dif {a} g D = 0 := h1 a D hAZ.1 hAD.1 hDZ
    rw [dif_insert, e1, e2, add_zero]

lemma st1 {n : ℕ} (f : Finset (Fin n) → ℝ)
    (H : ∀ (D : Finset (Fin n)) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k → i ∉ D →
      j ∉ D → k ∉ D → dif {i} (dif {j} (dif {k} f)) D = 0)
    (j k : Fin n) (hjk : j ≠ k) :
    ∀ (A D : Finset (Fin n)), Disjoint A ({j} ∪ {k}) → Disjoint D ({j} ∪ {k}) →
      Disjoint A D → dif A (dif {j} (dif {k} f)) D = 0 := by
  refine gen _ _ ?_
  intro a D haZ haD hDZ
  have haj : a ≠ j := fun h => haZ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))
  have hak : a ≠ k := fun h => haZ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hjD : j ∉ D := Finset.disjoint_singleton_right.mp (Finset.disjoint_union_right.mp hDZ).1
  have hkD : k ∉ D := Finset.disjoint_singleton_right.mp (Finset.disjoint_union_right.mp hDZ).2
  exact H D a j k haj hjk hak haD hjD hkD

lemma st2 {n : ℕ} (f : Finset (Fin n) → ℝ)
    (H : ∀ (D : Finset (Fin n)) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k → i ∉ D →
      j ∉ D → k ∉ D → dif {i} (dif {j} (dif {k} f)) D = 0)
    (k : Fin n) (A : Finset (Fin n)) (hkA : k ∉ A) :
    ∀ (B D : Finset (Fin n)), Disjoint B (A ∪ {k}) → Disjoint D (A ∪ {k}) →
      Disjoint B D → dif B (dif A (dif {k} f)) D = 0 := by
  refine gen _ _ ?_
  intro b D hb hbD hDZ
  have hbk : b ≠ k := fun h => hb (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hbA : b ∉ A := fun h => hb (Finset.mem_union_left _ h)
  have hDA : Disjoint D A := (Finset.disjoint_union_right.mp hDZ).1
  have hDk : Disjoint D {k} := (Finset.disjoint_union_right.mp hDZ).2
  rw [dif_comm {b} A (dif {k} f) D]
  exact st1 f H b k hbk A D
    (Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_singleton_right.mpr hbA, Finset.disjoint_singleton_right.mpr hkA⟩)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_right.mpr hbD, hDk⟩)
    hDA.symm

lemma st3 {n : ℕ} (f : Finset (Fin n) → ℝ)
    (H : ∀ (D : Finset (Fin n)) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k → i ∉ D →
      j ∉ D → k ∉ D → dif {i} (dif {j} (dif {k} f)) D = 0)
    (A B : Finset (Fin n)) (hAB : Disjoint A B) :
    ∀ (C D : Finset (Fin n)), Disjoint C (A ∪ B) → Disjoint D (A ∪ B) →
      Disjoint C D → dif C (dif A (dif B f)) D = 0 := by
  refine gen _ _ ?_
  intro c D hc hcD hDZ
  have hcA : c ∉ A := fun h => hc (Finset.mem_union_left _ h)
  have hcB : c ∉ B := fun h => hc (Finset.mem_union_right _ h)
  have hDA : Disjoint D A := (Finset.disjoint_union_right.mp hDZ).1
  have hDB : Disjoint D B := (Finset.disjoint_union_right.mp hDZ).2
  rw [dif_comm {c} A (dif B f) D, dif_comm_fun {c} B f]
  exact st2 f H c B hcB A D
    (Finset.disjoint_union_right.mpr ⟨hAB, Finset.disjoint_singleton_right.mpr hcA⟩)
    (Finset.disjoint_union_right.mpr ⟨hDB, Finset.disjoint_singleton_right.mpr hcD⟩)
    hDA.symm

lemma all_zero {n : ℕ} (f : Finset (Fin n) → ℝ)
    (H : ∀ (D : Finset (Fin n)) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k → i ∉ D →
      j ∉ D → k ∉ D → dif {i} (dif {j} (dif {k} f)) D = 0) :
    ∀ (A B C D : Finset (Fin n)), Disjoint A B → Disjoint B C → Disjoint A C →
      Disjoint A D → Disjoint B D → Disjoint C D → dif A (dif B (dif C f)) D = 0 := by
  intro A B C D hAB hBC hAC hAD hBD hCD
  rw [dif_comm_fun B C f, dif_comm A C (dif B f) D]
  exact st3 f H A B hAB C D
    (Finset.disjoint_union_right.mpr ⟨hAC.symm, hBC.symm⟩)
    (Finset.disjoint_union_right.mpr ⟨hAD.symm, hBD.symm⟩) hCD

lemma dif_bg (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (o : Fin w.nOut) :
    dif {i} (dif {j} (dif {k} (fun S => w.prob S o))) D = bgI3 w D i j k o := by
  simp only [dif, bgI3]
  ring

lemma I3_dif (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    dif A (dif B (dif C (fun S => w.prob S o))) ∅ = I3 w A B C o := by
  simp only [dif, I3, Finset.empty_union, w.blocked o]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, hne⟩
  by_contra hR
  apply hne
  have H : ∀ (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths), i ≠ j → j ≠ k → i ≠ k →
      i ∉ D → j ∉ D → k ∉ D → dif {i} (dif {j} (dif {k} (fun S => w.prob S o))) D = 0 := by
    intro D i j k hij hjk hik hiD hjD hkD
    rw [dif_bg w D i j k o]
    by_contra h
    exact hR ⟨D, i, j, k, o, hij, hjk, hik, hiD, hjD, hkD, h⟩
  rw [← I3_dif w A B C o]
  exact all_zero _ H A B C ∅ hAB hBC hAC (by simp) (by simp) (by simp)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨D, i, j, k, o, -, -, -, -, -, -, h⟩
  apply h
  simp [bgI3, w0]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨D, i, j, k, o, hij, hjk, hik, hiD, hjD, hkD, hne⟩
  have e : bgI3 w D i j k o = I3 w (D ∪ {i}) {j} {k} o - I3 w D {j} {k} o := by
    simp only [bgI3, I3]
    ring
  have hjk' : Disjoint ({j} : Finset (Fin w.nPaths)) {k} := Finset.disjoint_singleton.mpr hjk
  by_cases h1 : I3 w (D ∪ {i}) {j} {k} o = 0
  · refine ⟨D, {j}, {k}, o, Finset.disjoint_singleton_right.mpr hjD, hjk',
      Finset.disjoint_singleton_right.mpr hkD, ?_⟩
    intro h0
    apply hne
    rw [e, h1, h0, sub_self]
  · have hj : j ∉ D ∪ {i} := fun h => (Finset.mem_union.mp h).elim hjD
      (fun h' => hij (Finset.mem_singleton.mp h').symm)
    have hk : k ∉ D ∪ {i} := fun h => (Finset.mem_union.mp h).elim hkD
      (fun h' => hik (Finset.mem_singleton.mp h').symm)
    exact ⟨D ∪ {i}, {j}, {k}, o, Finset.disjoint_singleton_right.mpr hj, hjk',
      Finset.disjoint_singleton_right.mpr hk, h1⟩
