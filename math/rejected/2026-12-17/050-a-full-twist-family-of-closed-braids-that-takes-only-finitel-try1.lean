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
/-- The closure of the braid word `σ_i^(2k) · c` on `n` strands: `c` with `k` full twists
inserted between strands `i` and `i+1`. -/
def twistKnot (n i : ℕ) (c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k) (i, true) ++ c)

/-- A full-twist family of knots with only finitely many isotopy types is constant. -/
def Result : Prop :=
  ∀ (n i : ℕ) (c : BWord), i + 1 < n → IsKnotWord (n, c) →
    (∃ N : ℕ, ∀ k, ∃ j < N, Isotopic (twistKnot n i c k) (twistKnot n i c j)) →
    ∀ k, Isotopic (twistKnot n i c k) (twistKnot n i c 0)

-- @@ Proof
def Dif (g : ℕ → ℚ) (k : ℕ) : ℚ := g (k + 1) - g k

def twistVal (v : ℕ × BWord → ℚ) (s i : ℕ) (c : BWord) (K : ℕ) : ℚ :=
  v (s, List.replicate (2 * K) (i, true) ++ c)

def oddSet (r : ℕ) : Finset ℕ := (Finset.range r).image (fun t => 2 * t + 1)

def vsum (v : ℕ × BWord → ℚ) (s i : ℕ) (c : BWord) (r K : ℕ) : ℚ :=
  ∑ T ∈ (oddSet r).powerset,
    (-1 : ℚ) ^ T.card * v (s, flipAt T (List.replicate (2 * K) (i, true) ++ c))

theorem lt_of_mem_oddSet {r j : ℕ} (h : j ∈ oddSet r) : j < 2 * r := by
  unfold oddSet at h
  obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp h
  have hja' : 2 * a + 1 = j := hja
  have := Finset.mem_range.mp ha
  omega

theorem not_mem_oddSet (r : ℕ) : 2 * r + 1 ∉ oddSet r := fun h => by
  have := lt_of_mem_oddSet h
  omega

theorem oddSet_succ (r : ℕ) : oddSet (r + 1) = insert (2 * r + 1) (oddSet r) := by
  ext x
  simp only [oddSet, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases h : a = r
    · left
      rw [h]
    · right
      exact ⟨a, by omega, rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨r, by omega, rfl⟩
    · exact ⟨a, by omega, rfl⟩

theorem card_oddSet (r : ℕ) : (oddSet r).card = r := by
  unfold oddSet
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    have h' : 2 * a + 1 = 2 * b + 1 := h
    omega), Finset.card_range]

theorem flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    simp [flipAt]

theorem fst_flipAt (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j ∈ T <;> simp [flipAt, hj]

theorem strandPerm_eq_of_fst {w w' : BWord} (h : w.map Prod.fst = w'.map Prod.fst) :
    strandPerm w = strandPerm w' := by
  have e : ∀ u : BWord,
      strandPerm u = ((u.map Prod.fst).map (fun k => Equiv.swap k (k + 1))).prod := by
    intro u
    simp [strandPerm, List.map_map, Function.comp_def]
  rw [e w, e w', h]

theorem knot_of_fst {s : ℕ} {w w' : BWord} (h : w.map Prod.fst = w'.map Prod.fst)
    (hk : IsKnotWord (s, w)) : IsKnotWord (s, w') := by
  obtain ⟨h1, h2, h3⟩ := hk
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ w', x.1 + 1 < s
    intro x hx
    have hm : x.1 ∈ w'.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [← h] at hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    rw [← hyx]
    exact h2 y hy
  · show ∀ k < s, ∃ m : ℕ, ((strandPerm w') ^ m) 0 = k
    rw [← strandPerm_eq_of_fst h]
    exact h3

theorem knot_flip (T : Finset ℕ) {s : ℕ} {w : BWord} (h : IsKnotWord (s, w)) :
    IsKnotWord (s, flipAt T w) :=
  knot_of_fst (fst_flipAt T w).symm h

theorem knot_rep {s i : ℕ} {c : BWord} (hc : IsKnotWord (s, c)) (hi : i + 1 < s) (K : ℕ) :
    IsKnotWord (s, List.replicate (2 * K) (i, true) ++ c) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hp : strandPerm (List.replicate (2 * K) (i, true) ++ c) = strandPerm c := by
    unfold strandPerm
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, pow_mul]
    simp [pow_two]
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ List.replicate (2 * K) (i, true) ++ c, x.1 + 1 < s
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]
      exact hi
    · exact h2 x hx
  · show ∀ k < s, ∃ m : ℕ, ((strandPerm (List.replicate (2 * K) (i, true) ++ c)) ^ m) 0 = k
    rw [hp]
    exact h3

theorem flipAt_append (T : Finset ℕ) (u w : BWord) (hT : ∀ j ∈ T, j < u.length) :
    flipAt T (u ++ w) = flipAt T u ++ w := by
  unfold flipAt
  rw [List.mapIdx_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_mapIdx]
    rw [if_neg]
    intro h
    have := hT _ h
    omega

theorem flipAt_insert (T : Finset ℕ) (u w : BWord) (y : ℕ × Bool)
    (hT : ∀ j ∈ T, j < u.length) :
    flipAt (insert u.length T) (u ++ y :: w) = flipAt T u ++ (y.1, !y.2) :: w := by
  unfold flipAt
  rw [List.mapIdx_append, List.mapIdx_cons]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro j h1 h2
      have hj : j < u.length := by simpa using h1
      simp only [List.getElem_mapIdx]
      by_cases hjT : j ∈ T
      · rw [if_pos (Finset.mem_insert_of_mem hjT), if_pos hjT]
      · rw [if_neg hjT, if_neg]
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · omega
        · exact hjT h
  · congr 1
    · simp
    · apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.getElem_mapIdx]
        rw [if_neg]
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · omega
        · have := hT _ h
          omega

theorem flip_pair (T : Finset ℕ) (u w : BWord) (x y : ℕ × Bool)
    (hT : ∀ j ∈ T, j < u.length) :
    flipAt (insert (u.length + 1) T) (u ++ x :: y :: w) = flipAt T u ++ x :: (y.1, !y.2) :: w := by
  have e : u ++ x :: y :: w = u ++ [x] ++ y :: w := by simp
  have hl : u.length + 1 = (u ++ [x]).length := by simp
  have hT' : ∀ j ∈ T, j < (u ++ [x]).length := by
    intro j hj
    have := hT j hj
    rw [← hl]
    omega
  rw [e, hl, flipAt_insert T (u ++ [x]) w y hT', flipAt_append T u [x] hT]
  simp

theorem step_eq (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) {s i : ℕ} {c : BWord}
    (hi : i + 1 < s) (hc : IsKnotWord (s, c)) (r M : ℕ) (hr : r ≤ M)
    (T : Finset ℕ) (hT : T ⊆ oddSet r) :
    v (s, flipAt (insert (2 * r + 1) T) (List.replicate (2 * (M + 1)) (i, true) ++ c)) =
      v (s, flipAt T (List.replicate (2 * M) (i, true) ++ c)) := by
  have K1 := knot_flip (insert (2 * r + 1) T) (knot_rep hc hi (M + 1))
  have K2 := knot_flip T (knot_rep hc hi M)
  have hTA : ∀ j ∈ T, j < (List.replicate (2 * r) (i, true)).length := by
    intro j hj
    rw [List.length_replicate]
    exact lt_of_mem_oddSet (hT hj)
  have e1 : List.replicate (2 * (M + 1)) (i, true) ++ c =
      List.replicate (2 * r) (i, true) ++
        (i, true) :: (i, true) :: (List.replicate (2 * (M - r)) (i, true) ++ c) := by
    have h : 2 * (M + 1) = 2 * r + (2 * (M - r) + 1 + 1) := by omega
    rw [h, List.replicate_add, List.replicate_succ, List.replicate_succ, List.append_assoc,
      List.cons_append, List.cons_append]
  have e2 : List.replicate (2 * M) (i, true) ++ c =
      List.replicate (2 * r) (i, true) ++ (List.replicate (2 * (M - r)) (i, true) ++ c) := by
    have h2 : 2 * M = 2 * r + 2 * (M - r) := by omega
    rw [h2, List.replicate_add, List.append_assoc]
  have hlen : 2 * r + 1 = (List.replicate (2 * r) (i, true)).length + 1 := by
    rw [List.length_replicate]
  have E1 : flipAt (insert (2 * r + 1) T) (List.replicate (2 * (M + 1)) (i, true) ++ c) =
      flipAt T (List.replicate (2 * r) (i, true)) ++ [(i, true), (i, false)] ++
        (List.replicate (2 * (M - r)) (i, true) ++ c) := by
    rw [e1, hlen, flip_pair T _ _ _ _ hTA]
    simp
  have E2 : flipAt T (List.replicate (2 * M) (i, true) ++ c) =
      flipAt T (List.replicate (2 * r) (i, true)) ++
        (List.replicate (2 * (M - r)) (i, true) ++ c) := by
    rw [e2, flipAt_append T _ _ hTA]
  rw [E1] at K1 ⊢
  rw [E2] at K2 ⊢
  exact hv _ _ K1 K2 (Relation.EqvGen.rel _ _ (Step.cancel s i true _ _ K2.2.1 hi))

theorem vsum_succ (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) {s i : ℕ} {c : BWord}
    (hi : i + 1 < s) (hc : IsKnotWord (s, c)) (r M : ℕ) (hr : r ≤ M) :
    vsum v s i c (r + 1) (M + 1) = vsum v s i c r (M + 1) - vsum v s i c r M := by
  unfold vsum
  rw [oddSet_succ, Finset.sum_powerset_insert (not_mem_oddSet r), sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hT' : T ⊆ oddSet r := Finset.mem_powerset.mp hT
  have ha : 2 * r + 1 ∉ T := fun h => not_mem_oddSet r (hT' h)
  have hcard : (insert (2 * r + 1) T).card = T.card + 1 := by simp [ha]
  show (-1 : ℚ) ^ (insert (2 * r + 1) T).card *
      v (s, flipAt (insert (2 * r + 1) T) (List.replicate (2 * (M + 1)) (i, true) ++ c)) =
      -((-1 : ℚ) ^ T.card * v (s, flipAt T (List.replicate (2 * M) (i, true) ++ c)))
  rw [hcard, step_eq v hv hi hc r M hr T hT', pow_succ]
  ring

theorem vsum_eq_iter (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) {s i : ℕ} {c : BWord}
    (hi : i + 1 < s) (hc : IsKnotWord (s, c)) (r : ℕ) :
    ∀ j, vsum v s i c r (j + r) = (Dif^[r] (twistVal v s i c)) j := by
  induction r with
  | zero =>
    intro j
    simp [vsum, oddSet, flipAt_empty, twistVal]
  | succ r ih =>
    intro j
    rw [show j + (r + 1) = j + r + 1 by omega, vsum_succ v hv hi hc r (j + r) (by omega),
      ih j, show j + r + 1 = j + 1 + r by omega, ih (j + 1)]
    simp only [Function.iterate_succ_apply', Dif]

theorem const_of_Dif_zero (g : ℕ → ℚ) (h : ∀ j, Dif g j = 0) : ∀ k, g k = g 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : Dif g k = g (k + 1) - g k := rfl
    have h2 := h k
    linarith

theorem lin_of_DD (g : ℕ → ℚ) (h : ∀ j, Dif (Dif g) j = 0) :
    ∀ k : ℕ, g k = g 0 + (k : ℚ) * Dif g 0 := by
  have hc := const_of_Dif_zero (Dif g) h
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Dif g k = g (k + 1) - g k := rfl
    have h2 := hc k
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

theorem D_zero_of_bdd (m : ℕ) : ∀ (g : ℕ → ℚ) (B : ℚ), (∀ k, |g k| ≤ B) →
    (∀ j, (Dif^[m + 1] g) j = 0) → ∀ j, Dif g j = 0 := by
  induction m with
  | zero =>
    intro g B _ h j
    have := h j
    simpa using this
  | succ m ih =>
    intro g B hB h
    have h2 : ∀ j, (Dif^[m + 1] (Dif g)) j = 0 := by
      intro j
      have := h j
      rwa [Function.iterate_succ_apply] at this
    have hB2 : ∀ k, |Dif g k| ≤ 2 * B := by
      intro k
      have h1 := abs_le.mp (hB (k + 1))
      have h0 := abs_le.mp (hB k)
      rw [abs_le]
      simp only [Dif]
      constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
    have hDD := ih (Dif g) (2 * B) hB2 h2
    have hconst := const_of_Dif_zero (Dif g) hDD
    have hlin := lin_of_DD g hDD
    have hd : Dif g 0 = 0 := by
      by_contra hne
      have hpos : 0 < |Dif g 0| := abs_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / |Dif g 0|)
      have hk' : 2 * B < (k : ℚ) * |Dif g 0| := (div_lt_iff₀ hpos).mp hk
      have e : |g k - g 0| = (k : ℚ) * |Dif g 0| := by
        rw [hlin k]
        simp [abs_mul]
      have h3 := abs_le.mp (hB k)
      have h4 := abs_le.mp (hB 0)
      have h5 : |g k - g 0| ≤ 2 * B := by
        rw [abs_le]
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      linarith
    intro j
    rw [hconst j, hd]

theorem main : Hypothesis → Result := by
  intro H s i c hi hc hfin k
  obtain ⟨N, hN⟩ := hfin
  refine H _ _ (knot_rep hc hi k) (knot_rep hc hi 0) ?_
  intro v hv m hft
  have hB : ∀ K, |twistVal v s i c K| ≤ ∑ j ∈ Finset.range N, |twistVal v s i c j| := by
    intro K
    obtain ⟨j, hj, hiso⟩ := hN K
    have heq : twistVal v s i c K = twistVal v s i c j :=
      hv _ _ (knot_rep hc hi K) (knot_rep hc hi j) hiso
    rw [heq]
    exact Finset.single_le_sum (f := fun j => |twistVal v s i c j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj)
  have hD : ∀ j, (Dif^[m + 1] (twistVal v s i c)) j = 0 := by
    intro j
    rw [← vsum_eq_iter v hv hi hc (m + 1) j]
    exact hft _ (knot_rep hc hi (j + (m + 1))) (oddSet (m + 1)) (card_oddSet (m + 1))
      (fun j' hj' => by
        have := lt_of_mem_oddSet hj'
        show j' < (List.replicate (2 * (j + (m + 1))) (i, true) ++ c).length
        rw [List.length_append, List.length_replicate]
        omega)
  exact const_of_Dif_zero (twistVal v s i c)
    (D_zero_of_bdd m (twistVal v s i c) _ hB hD) k
