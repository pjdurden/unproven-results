-- @@ Hyp
/-- A braid word: a list of letters `(i, b)`, standing for `σ_i` if `b = true` and
`σ_i⁻¹` if `b = false`. Here `σ_i` crosses strands `i` and `i+1`. -/
abbrev BWord := List (ℕ × Bool)

/-- Every letter of the word is a valid generator of the braid group on `n` strands. -/
def Valid (n : ℕ) (w : BWord) : Prop := ∀ x ∈ w, x.1 + 1 < n

/-- One elementary Markov move on (number of strands, braid word): the braid group
relations (free cancellation, far commutation, braid relation), conjugation (cyclic
rotation) and stabilization. By Alexander's and Markov's theorems, the equivalence
relation these moves generate on braid words whose closure is a knot is exactly
oriented ambient isotopy of knots in the 3-sphere. -/
inductive Step : ℕ × BWord → ℕ × BWord → Prop
  | cancel (n i : ℕ) (b : Bool) (a c : BWord) (hv : Valid n (a ++ c)) (hi : i + 1 < n) :
      Step (n, a ++ [(i, b), (i, !b)] ++ c) (n, a ++ c)
  | comm (n i j : ℕ) (b e : Bool) (a d : BWord)
      (hv : Valid n (a ++ [(i, b), (j, e)] ++ d)) (h : i + 1 < j ∨ j + 1 < i) :
      Step (n, a ++ [(i, b), (j, e)] ++ d) (n, a ++ [(j, e), (i, b)] ++ d)
  | braid (n i : ℕ) (a d : BWord) (hv : Valid n (a ++ d)) (hi : i + 2 < n) :
      Step (n, a ++ [(i, true), (i + 1, true), (i, true)] ++ d)
        (n, a ++ [(i + 1, true), (i, true), (i + 1, true)] ++ d)
  | rotate (n : ℕ) (a b : BWord) (hv : Valid n (a ++ b)) :
      Step (n, a ++ b) (n, b ++ a)
  | stab (n : ℕ) (w : BWord) (b : Bool) (hn : 1 ≤ n) (hv : Valid n w) :
      Step (n, w) (n + 1, w ++ [(n - 1, b)])

/-- Oriented isotopy of the closed braids (Markov equivalence). -/
def Isotopic (p q : ℕ × BWord) : Prop := Relation.EqvGen Step p q

/-- The permutation of the strands that the braid word induces. -/
def strandPerm (w : BWord) : Equiv.Perm ℕ :=
  (w.map fun x => Equiv.swap x.1 (x.1 + 1)).prod

/-- The closure of the braid word is a knot (it has exactly one component). -/
def IsKnotWord (p : ℕ × BWord) : Prop :=
  1 ≤ p.1 ∧ Valid p.1 p.2 ∧ ∀ k < p.1, ∃ m : ℕ, ((strandPerm p.2) ^ m) 0 = k

/-- Change the crossings at the positions in `T`. -/
def flipAt (T : Finset ℕ) (w : BWord) : BWord :=
  w.mapIdx fun j x => if j ∈ T then (x.1, !x.2) else x

/-- A rational-valued knot invariant: equal on isotopic knots. -/
def IsKnotInvariant (v : ℕ × BWord → ℚ) : Prop :=
  ∀ p q, IsKnotWord p → IsKnotWord q → Isotopic p q → v p = v q

/-- Vassiliev (finite type) invariant of order `≤ m`: the extension to singular knots
vanishes on every singular knot with `m+1` double points. That is, the alternating
sum over all `2^(m+1)` resolutions of any `m+1` chosen crossings is zero. Every
singular knot is the closure of a singular braid (Birman), so braid diagrams are enough. -/
def IsFiniteType (v : ℕ × BWord → ℚ) (m : ℕ) : Prop :=
  ∀ p : ℕ × BWord, IsKnotWord p →
    ∀ S : Finset ℕ, S.card = m + 1 → (∀ j ∈ S, j < p.2.length) →
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (p.1, flipAt T p.2) = 0

/-- Vassiliev invariants classify (oriented) knots: two knots on which every finite
type invariant agrees are isotopic. -/
def Hypothesis : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ v : ℕ × BWord → ℚ, IsKnotInvariant v → ∀ m : ℕ, IsFiniteType v m → v p = v q) →
    Isotopic p q

-- @@ Stmt
/-- `q` is reached from the diagram `p` by `n+1` independent crossing changes: there are
`n+1` pairwise disjoint sets of crossings of `p` such that changing the crossings of any
nonempty subfamily of them (set after set) turns `p` into a diagram of `q`. -/
def CrossingSimilar (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ L : List (Finset ℕ), L.length = n + 1 ∧ L.Pairwise Disjoint ∧
    (∀ C ∈ L, ∀ c ∈ C, c < p.2.length) ∧
    ∀ S : List (Finset ℕ), S.Sublist L → S ≠ [] → Isotopic (p.1, S.foldr flipAt p.2) q

/-- If for every `n` some diagram of `p` is related to `q` by `n+1` independent
crossing-change sets, then `p` and `q` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n : ℕ, ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧ CrossingSimilar n p' q) →
      Isotopic p q

-- @@ Proof
lemma flipAt_length (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

lemma flipAt_map_fst (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j ∈ T <;> simp [flipAt, hj]

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    simp [flipAt]

lemma flipAt_comm (A B : Finset ℕ) (w : BWord) :
    flipAt A (flipAt B w) = flipAt B (flipAt A w) := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp [flipAt, hA, hB]

lemma flipAt_union (A B : Finset ℕ) (w : BWord) (h : Disjoint A B) :
    flipAt A (flipAt B w) = flipAt (A ∪ B) w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hA : j ∈ A
    · have hB : j ∉ B := Finset.disjoint_left.1 h hA
      simp [flipAt, hA, hB]
    · by_cases hB : j ∈ B <;> simp [flipAt, hA, hB]

lemma strandPerm_flipAt (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  have h : ∀ u : BWord,
      strandPerm u = ((u.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
    intro u
    unfold strandPerm
    rw [List.map_map]
    rfl
  rw [h, h, flipAt_map_fst]

lemma valid_flipAt (n : ℕ) (T : Finset ℕ) (w : BWord) (h : Valid n w) :
    Valid n (flipAt T w) := by
  intro x hx
  have hx' : x.1 ∈ (flipAt T w).map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [flipAt_map_fst] at hx'
  obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx'
  rw [← hxy]
  exact h y hy

lemma knot_flipAt (n : ℕ) (u : BWord) (T : Finset ℕ) (h : IsKnotWord (n, u)) :
    IsKnotWord (n, flipAt T u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, valid_flipAt n T u h2, ?_⟩
  intro k hk
  obtain ⟨j, hj⟩ := h3 k hk
  refine ⟨j, ?_⟩
  show (strandPerm (flipAt T u) ^ j) 0 = k
  rw [strandPerm_flipAt]
  exact hj

lemma knot_foldr (n : ℕ) (u : BWord) (hk : IsKnotWord (n, u)) :
    ∀ S : List (Finset ℕ), IsKnotWord (n, S.foldr flipAt u) := by
  intro S
  induction S with
  | nil => exact hk
  | cons C S ih => exact knot_flipAt n (S.foldr flipAt u) C ih

lemma foldr_flipAt_comm (C : Finset ℕ) (u : BWord) :
    ∀ S : List (Finset ℕ), S.foldr flipAt (flipAt C u) = flipAt C (S.foldr flipAt u) := by
  intro S
  induction S with
  | nil => rfl
  | cons D S ih =>
    show flipAt D (S.foldr flipAt (flipAt C u)) = flipAt C (flipAt D (S.foldr flipAt u))
    rw [ih, flipAt_comm D C]

/-- Iterated difference of `v` along a list of crossing sets. -/
def altSum (v : ℕ × BWord → ℚ) (n : ℕ) : List (Finset ℕ) → BWord → ℚ
  | [], u => v (n, u)
  | C :: L, u => altSum v n L u - altSum v n L (flipAt C u)

lemma altSum_perm (v : ℕ × BWord → ℚ) (n : ℕ) {L₁ L₂ : List (Finset ℕ)}
    (h : List.Perm L₁ L₂) : ∀ u, altSum v n L₁ u = altSum v n L₂ u := by
  induction h with
  | nil => intro u; rfl
  | cons x _ ih => intro u; simp only [altSum, ih]
  | swap x y l =>
    intro u
    simp only [altSum]
    rw [flipAt_comm x y u]
    ring
  | trans _ _ ih1 ih2 => intro u; rw [ih1, ih2]

lemma altSum_singletons (v : ℕ × BWord → ℚ) (n : ℕ) :
    ∀ l : List ℕ, l.Nodup → ∀ u : BWord,
      altSum v n (l.map fun a => ({a} : Finset ℕ)) u =
        ∑ T ∈ l.toFinset.powerset, (-1 : ℚ) ^ T.card * v (n, flipAt T u) := by
  intro l
  induction l with
  | nil => intro _ u; simp [altSum, flipAt_empty]
  | cons c l ih =>
    intro hl u
    rw [List.nodup_cons] at hl
    have hc : c ∉ l.toFinset := by simpa using hl.1
    have e1 : altSum v n ((c :: l).map fun a => ({a} : Finset ℕ)) u =
        altSum v n (l.map fun a => ({a} : Finset ℕ)) u -
          altSum v n (l.map fun a => ({a} : Finset ℕ)) (flipAt {c} u) := by
      simp only [List.map_cons, altSum]
    rw [e1, ih hl.2 u, ih hl.2 (flipAt {c} u), List.toFinset_cons,
      Finset.sum_powerset_insert hc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro T hT
    have hcT : c ∉ T := fun h => hc (Finset.mem_powerset.1 hT h)
    have hcard : (insert c T).card = T.card + 1 := Finset.card_insert_of_notMem hcT
    have hU : flipAt T (flipAt {c} u) = flipAt (insert c T) u := by
      rw [flipAt_union T {c} u (Finset.disjoint_singleton_right.2 hcT)]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    rw [hcard, hU]
    ring

lemma exists_singletons : ∀ L : List (Finset ℕ), (∀ C ∈ L, C.card = 1) →
    ∃ l : List ℕ, L = l.map fun a => ({a} : Finset ℕ) := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons C L ih =>
    intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h C (by simp))
    obtain ⟨l, hl⟩ := ih (fun D hD => h D (by simp [hD]))
    exact ⟨a :: l, by simp [ha, hl]⟩

lemma altSum_eq_zero (v : ℕ × BWord → ℚ) (m n : ℕ) (hfin : IsFiniteType v m) :
    ∀ N : ℕ, ∀ L : List (Finset ℕ), (L.map Finset.card).sum ≤ N → L.length = m + 1 →
      L.Pairwise Disjoint → ∀ u : BWord, IsKnotWord (n, u) →
        (∀ C ∈ L, ∀ j ∈ C, j < u.length) → altSum v n L u = 0 := by
  intro N
  induction' N using Nat.strong_induction_on with N ih
  intro L hsum hlen hpw u hk hpos
  by_cases hE : ∃ C ∈ L, C = ∅
  · obtain ⟨C, hC, rfl⟩ := hE
    rw [altSum_perm v n (List.perm_cons_erase hC) u]
    simp only [altSum, flipAt_empty, sub_self]
  by_cases hB : ∃ C ∈ L, 2 ≤ C.card
  · obtain ⟨C, hC, h2⟩ := hB
    obtain ⟨c, hcC⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
    have hperm : List.Perm L (C :: L.erase C) := List.perm_cons_erase hC
    have hpw' : (C :: L.erase C).Pairwise Disjoint := by
      first
        | exact (List.Perm.pairwise_iff (R := @Disjoint (Finset ℕ) _ _)
            (fun {x y} (h : Disjoint x y) => h.symm) hperm).1 hpw
        | exact hpw.perm hperm (fun x y (h : Disjoint x y) => h.symm)
        | exact hpw.perm hperm symmetric_disjoint
    rw [List.pairwise_cons] at hpw'
    obtain ⟨hCR, hR⟩ := hpw'
    have hlenR : (L.erase C).length + 1 = m + 1 := by
      have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    have hsumL : (L.map Finset.card).sum = C.card + ((L.erase C).map Finset.card).sum := by
      first
        | exact (hperm.map Finset.card).sum_eq.trans (by simp)
        | simpa using (hperm.map Finset.card).sum_eq
    have hcard' : (C.erase c).card = C.card - 1 := Finset.card_erase_of_mem hcC
    have hflip : flipAt C u = flipAt {c} (flipAt (C.erase c) u) := by
      rw [flipAt_union {c} (C.erase c) u (by simp)]
      congr 1
      ext x
      by_cases hx : x = c
      · simp [hx, hcC]
      · simp [hx]
    have hsplit : altSum v n (C :: L.erase C) u =
        altSum v n (C.erase c :: L.erase C) u +
          altSum v n ({c} :: L.erase C) (flipAt (C.erase c) u) := by
      simp only [altSum]
      rw [hflip]
      ring
    have hA : altSum v n (C.erase c :: L.erase C) u = 0 := by
      refine ih (((C.erase c :: L.erase C).map Finset.card).sum) ?_
        (C.erase c :: L.erase C) le_rfl ?_ ?_ u hk ?_
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.length_cons]
        omega
      · rw [List.pairwise_cons]
        exact ⟨fun D hD => Disjoint.mono_left (Finset.erase_subset c C) (hCR D hD), hR⟩
      · intro D hD j hj
        rw [List.mem_cons] at hD
        rcases hD with rfl | hD
        · exact hpos C hC j (Finset.mem_of_mem_erase hj)
        · exact hpos D (List.mem_of_mem_erase hD) j hj
    have hBt : altSum v n ({c} :: L.erase C) (flipAt (C.erase c) u) = 0 := by
      refine ih (((({c} : Finset ℕ) :: L.erase C).map Finset.card).sum) ?_
        ({c} :: L.erase C) le_rfl ?_ ?_ (flipAt (C.erase c) u)
        (knot_flipAt n u (C.erase c) hk) ?_
      · simp only [List.map_cons, List.sum_cons, Finset.card_singleton]
        omega
      · simp only [List.length_cons]
        omega
      · rw [List.pairwise_cons]
        exact ⟨fun D hD =>
          Disjoint.mono_left (Finset.singleton_subset_iff.2 hcC) (hCR D hD), hR⟩
      · intro D hD j hj
        rw [flipAt_length]
        rw [List.mem_cons] at hD
        rcases hD with rfl | hD
        · rw [Finset.mem_singleton] at hj
          rw [hj]
          exact hpos C hC c hcC
        · exact hpos D (List.mem_of_mem_erase hD) j hj
    rw [altSum_perm v n hperm u, hsplit, hA, hBt, add_zero]
  have h1 : ∀ C ∈ L, C.card = 1 := by
    intro C hC
    have hne : C ≠ ∅ := fun h => hE ⟨C, hC, h⟩
    have hlt : ¬ 2 ≤ C.card := fun h => hB ⟨C, hC, h⟩
    have hp : 0 < C.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    omega
  obtain ⟨l, hl⟩ := exists_singletons L h1
  subst hl
  have hnd : l.Nodup := by
    rw [List.pairwise_map] at hpw
    exact hpw.imp (fun h => Finset.disjoint_singleton.1 h)
  rw [altSum_singletons v n l hnd u]
  have hcard : l.toFinset.card = m + 1 := by
    rw [List.toFinset_card_of_nodup hnd, ← hlen, List.length_map]
  exact hfin (n, u) hk l.toFinset hcard (fun j hj => hpos {j}
    (List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩) j (Finset.mem_singleton_self j))

lemma altSum_const (v : ℕ × BWord → ℚ) (n : ℕ) (b : ℚ) :
    ∀ L : List (Finset ℕ), L ≠ [] → ∀ u : BWord,
      (∀ S : List (Finset ℕ), S.Sublist L → S ≠ [] → v (n, S.foldr flipAt u) = b) →
        altSum v n L u = v (n, u) - b := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons C L ih =>
    intro _ u hS
    have hC : v (n, flipAt C u) = b :=
      hS [C] (List.Sublist.cons_cons C (List.nil_sublist L)) (List.cons_ne_nil _ _)
    by_cases hL : L = []
    · subst hL
      simp only [altSum]
      rw [hC]
    · have h1 : altSum v n L u = v (n, u) - b :=
        ih hL u (fun S hSL hS0 => hS S (List.Sublist.cons C hSL) hS0)
      have h2 : altSum v n L (flipAt C u) = v (n, flipAt C u) - b :=
        ih hL (flipAt C u) (fun S hSL hS0 => by
          rw [foldr_flipAt_comm]
          exact hS (C :: S) (List.Sublist.cons_cons C hSL) (List.cons_ne_nil _ _))
      simp only [altSum]
      rw [h1, h2, hC]
      ring

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro p q hp hq hsim
  apply hyp p q hp hq
  intro v hv m hfin
  obtain ⟨⟨n', u'⟩, hp', hpp', hsm⟩ := hsim m
  obtain ⟨L, hlen, hpw, hpos, hS⟩ := hsm
  have e1 : v p = v (n', u') := hv p (n', u') hp hp' hpp'
  have hval : ∀ S : List (Finset ℕ), S.Sublist L → S ≠ [] →
      v (n', S.foldr flipAt u') = v q :=
    fun S hSL hS0 => hv _ q (knot_foldr n' u' hp' S) hq (hS S hSL hS0)
  have hL : L ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  have hz := altSum_eq_zero v m n' hfin _ L le_rfl hlen hpw u' hp' hpos
  rw [altSum_const v n' (v q) L hL u' hval] at hz
  rw [e1]
  linarith
