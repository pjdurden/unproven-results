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
/-- Add `k` full twists `σ_i^2` on strands `i, i+1` in front of the braid word `r`. -/
def twistWord (i k : ℕ) (r : BWord) : BWord := List.replicate (2 * k) (i, true) ++ r

/-- Positions `0, 2, ..., 2N-2`. -/
def Sset : ℕ → Finset ℕ
  | 0 => ∅
  | N + 1 => insert (2 * N) (Sset N)

/-- If a full-twist family of knots returns to its starting knot infinitely often,
then every member of the family is that knot. -/
def Result : Prop :=
  ∀ (n i : ℕ) (r : BWord), i + 1 < n → IsKnotWord (n, r) →
    Set.Infinite {k : ℕ | Isotopic (n, twistWord i k r) (n, r)} →
    ∀ k : ℕ, Isotopic (n, twistWord i k r) (n, r)

-- @@ Proof
theorem perm_twist (i k : ℕ) (r : BWord) :
    strandPerm (List.replicate (2 * k) (i, true) ++ r) = strandPerm r := by
  unfold strandPerm
  rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, pow_mul,
    pow_two, Equiv.swap_mul_self, one_pow, one_mul]

theorem perm_fst (w : BWord) :
    strandPerm w = ((w.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
  unfold strandPerm
  rw [List.map_map]
  try rfl

theorem knot_of_fst {n : ℕ} {w w' : BWord} (h : w.map Prod.fst = w'.map Prod.fst)
    (hw : IsKnotWord (n, w)) : IsKnotWord (n, w') := by
  obtain ⟨h1, hv, ht⟩ := hw
  have hp : strandPerm w' = strandPerm w := by
    rw [perm_fst w', perm_fst w, h]
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ w', x.1 + 1 < n
    intro x hx
    have hx' : x.1 ∈ w.map Prod.fst := by
      rw [h]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx'
    have := hv y hy
    rw [← hxy]
    exact this
  · intro j hj
    obtain ⟨m, hm⟩ := ht j hj
    refine ⟨m, ?_⟩
    show (strandPerm w' ^ m) 0 = j
    rw [hp]
    exact hm

theorem knot_twist {n i : ℕ} {r : BWord} (hi : i + 1 < n) (hr : IsKnotWord (n, r)) (k : ℕ) :
    IsKnotWord (n, twistWord i k r) := by
  obtain ⟨h1, hv, ht⟩ := hr
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ List.replicate (2 * k) (i, true) ++ r, x.1 + 1 < n
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; exact hi
    · exact hv x hx
  · intro j hj
    obtain ⟨m, hm⟩ := ht j hj
    refine ⟨m, ?_⟩
    show (strandPerm (List.replicate (2 * k) (i, true) ++ r) ^ m) 0 = j
    rw [perm_twist]
    exact hm

theorem fst_mapIdx : ∀ (w : BWord) (g : ℕ → ℕ × Bool → ℕ × Bool),
    (∀ j x, (g j x).1 = x.1) → (w.mapIdx g).map Prod.fst = w.map Prod.fst
  | [], _, _ => by simp
  | x :: w, g, hg => by
      rw [List.mapIdx_cons, List.map_cons, List.map_cons, hg 0 x,
        fst_mapIdx w (fun j => g (j + 1)) (fun j y => hg (j + 1) y)]

theorem mapIdx_congr' : ∀ (w : BWord) (f1 f2 : ℕ → ℕ × Bool → ℕ × Bool),
    (∀ j < w.length, ∀ x, f1 j x = f2 j x) → w.mapIdx f1 = w.mapIdx f2
  | [], _, _, _ => by simp
  | x :: w, f1, f2, H => by
      rw [List.mapIdx_cons, List.mapIdx_cons, H 0 (by simp) x,
        mapIdx_congr' w (fun j => f1 (j + 1)) (fun j => f2 (j + 1))
          (fun j hj y => H (j + 1) (by simp only [List.length_cons]; omega) y)]

theorem mapIdx_id' : ∀ (w : BWord), w.mapIdx (fun _ x => x) = w
  | [] => by simp
  | x :: w => by rw [List.mapIdx_cons, mapIdx_id' w]

theorem fst_flip (T : Finset ℕ) (w : BWord) : (flipAt T w).map Prod.fst = w.map Prod.fst := by
  unfold flipAt
  exact fst_mapIdx w _ (fun j x => by by_cases h : j ∈ T <;> simp [h])

theorem knot_flip (T : Finset ℕ) {n : ℕ} {w : BWord} (hw : IsKnotWord (n, w)) :
    IsKnotWord (n, flipAt T w) :=
  knot_of_fst (fst_flip T w).symm hw

theorem flip_empty (w : BWord) : flipAt ∅ w = w := by
  unfold flipAt
  simp [mapIdx_id']

theorem flip_append (T : Finset ℕ) (L M : BWord) (hT : ∀ j ∈ T, j < L.length) :
    flipAt T (L ++ M) = flipAt T L ++ M := by
  unfold flipAt
  rw [List.mapIdx_append]
  congr 1
  refine (mapIdx_congr' M _ (fun _ x => x) ?_).trans (mapIdx_id' M)
  intro j _ x
  exact if_neg (by
    intro hj
    have := hT _ hj
    omega)

theorem flip_insert (T : Finset ℕ) (L M : BWord) (x : ℕ × Bool) (hT : ∀ j ∈ T, j < L.length) :
    flipAt (insert L.length T) (L ++ x :: M) = flipAt T L ++ (x.1, !x.2) :: M := by
  unfold flipAt
  rw [List.mapIdx_append, List.mapIdx_cons]
  congr 1
  · apply mapIdx_congr'
    intro j hj y
    have hne : j ≠ L.length := by omega
    by_cases hjT : j ∈ T <;> simp [hjT, hne]
  · congr 1
    · simp
    · refine (mapIdx_congr' M _ (fun _ x => x) ?_).trans (mapIdx_id' M)
      intro j _ y
      exact if_neg (by
        intro hj
        rcases Finset.mem_insert.1 hj with hj | hj
        · omega
        · have := hT _ hj
          omega)

theorem tw_zero (i : ℕ) (r : BWord) : twistWord i 0 r = r := by
  simp [twistWord]

theorem tw_add (i N k : ℕ) (r : BWord) :
    twistWord i (N + k) r = List.replicate (2 * N) (i, true) ++ twistWord i k r := by
  unfold twistWord
  rw [mul_add, List.replicate_add, List.append_assoc]

theorem tw_split (i N k : ℕ) (r : BWord) :
    twistWord i (N + (k + 1)) r
      = List.replicate (2 * N) (i, true) ++ (i, true) :: (i, true) :: twistWord i k r := by
  unfold twistWord
  rw [show 2 * (N + (k + 1)) = 2 * N + (2 * k + 1 + 1) by ring, List.replicate_add,
    List.replicate_succ, List.replicate_succ]
  simp

theorem Sset_lt : ∀ N, ∀ j ∈ Sset N, j < 2 * N
  | 0 => by simp [Sset]
  | N + 1 => by
      intro j hj
      have hj' : j ∈ insert (2 * N) (Sset N) := hj
      rcases Finset.mem_insert.1 hj' with h | h
      · omega
      · have := Sset_lt N j h
        omega

theorem Sset_card : ∀ N, (Sset N).card = N
  | 0 => by simp [Sset]
  | N + 1 => by
      have h : 2 * N ∉ Sset N := fun h => by
        have := Sset_lt N _ h
        omega
      show (insert (2 * N) (Sset N)).card = N + 1
      first
        | rw [Finset.card_insert_of_notMem h, Sset_card N]
        | rw [Finset.card_insert_of_not_mem h, Sset_card N]
        | simp [h, Sset_card N]

theorem G_eq (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (n i : ℕ) (r : BWord)
    (hi : i + 1 < n) (hr : IsKnotWord (n, r)) (N : ℕ) : ∀ k : ℕ,
    ∑ T ∈ (Sset N).powerset, (-1 : ℚ) ^ T.card * v (n, flipAt T (twistWord i (N + k) r))
      = (fwdDiff (1 : ℕ))^[N] (fun k => v (n, twistWord i k r)) k := by
  induction N with
  | zero =>
    intro k
    simp [Sset, flip_empty]
  | succ N ih =>
    intro k
    rw [Function.iterate_succ_apply']
    show _ = (fwdDiff (1 : ℕ))^[N] (fun k => v (n, twistWord i k r)) (k + 1)
      - (fwdDiff (1 : ℕ))^[N] (fun k => v (n, twistWord i k r)) k
    rw [← ih (k + 1), ← ih k]
    have hns : 2 * N ∉ Sset N := fun h => by
      have := Sset_lt N _ h
      omega
    rw [show Sset (N + 1) = insert (2 * N) (Sset N) from rfl, Finset.sum_powerset_insert hns,
      show N + 1 + k = N + (k + 1) by omega, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro T hT
    have hTs : T ⊆ Sset N := Finset.mem_powerset.1 hT
    have hnT : 2 * N ∉ T := fun h => hns (hTs h)
    have hlt : ∀ j ∈ T, j < (List.replicate (2 * N) (i, true)).length := by
      intro j hj
      rw [List.length_replicate]
      exact Sset_lt N j (hTs hj)
    have hcard : (insert (2 * N) T).card = T.card + 1 := by
      first
        | rw [Finset.card_insert_of_notMem hnT]
        | rw [Finset.card_insert_of_not_mem hnT]
        | simp [hnT]
    have hw : v (n, flipAt (insert (2 * N) T) (twistWord i (N + (k + 1)) r))
        = v (n, flipAt T (twistWord i (N + k) r)) := by
      have hv' := hv
      unfold IsKnotInvariant at hv'
      apply hv'
      · exact knot_flip _ (knot_twist hi hr _)
      · exact knot_flip _ (knot_twist hi hr _)
      · have h1 := flip_insert T (List.replicate (2 * N) (i, true))
          ((i, true) :: twistWord i k r) (i, true) hlt
        rw [List.length_replicate] at h1
        have hvalid : Valid n (flipAt T (List.replicate (2 * N) (i, true)) ++ twistWord i k r) := by
          have := knot_flip T (knot_twist hi hr (N + k))
          rw [tw_add i N k r, flip_append T _ _ hlt] at this
          exact this.2.1
        have hstep := Step.cancel n i false _ _ hvalid hi
        rw [tw_split i N k r, h1, tw_add i N k r, flip_append T _ _ hlt]
        apply Relation.EqvGen.rel
        convert hstep using 2
        simp
    rw [hw, hcard]
    ring

theorem poly_const (f : ℕ → ℚ) (m : ℕ) (hf : ∀ k, (fwdDiff (1 : ℕ))^[m + 1] f k = 0)
    (hA : Set.Infinite {k : ℕ | f k = f 0}) (k : ℕ) : f k = f 0 := by
  have h0 : fwdDiff (1 : ℕ) (0 : ℕ → ℚ) = 0 := by
    funext x
    simp [fwdDiff]
  have hz : (fwdDiff (1 : ℕ))^[m + 1] f = 0 := funext hf
  have hc : ∀ j, m + 1 ≤ j → (fwdDiff (1 : ℕ))^[j] f 0 = 0 := by
    intro j hj
    obtain ⟨t, rfl⟩ : ∃ t, j = t + (m + 1) := ⟨j - (m + 1), by omega⟩
    rw [Function.iterate_add_apply, hz, Function.iterate_fixed h0, Pi.zero_apply]
  have hexp : ∀ k : ℕ, f k = ∑ j ∈ Finset.range (m + 1),
      (k.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] f 0 := by
    intro k
    have h1 := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ)) f k 0
    simp only [zero_add, smul_eq_mul, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    have e1 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] f 0
        = ∑ j ∈ Finset.range (k + m + 1), (k.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] f 0 := by
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (show k < j by omega)]
        simp
    have e2 : ∑ j ∈ Finset.range (m + 1), (k.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] f 0
        = ∑ j ∈ Finset.range (k + m + 1), (k.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] f 0 := by
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        rw [hc j hj]
        simp
    rw [e1, e2]
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ, ∀ j : ℕ, P.eval (j : ℚ) = f j := by
    refine ⟨∑ i ∈ Finset.range (m + 1),
      Polynomial.C ((fwdDiff (1 : ℕ))^[i] f 0 / (i.factorial : ℚ)) * descPochhammer ℚ i,
      fun j => ?_⟩
    rw [hexp j]
    first
      | rw [← Polynomial.coe_evalRingHom, map_sum]
      | rw [Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro i _
    try rw [Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hne : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    first
      | (field_simp; ring)
      | field_simp
  have hQ : P - Polynomial.C (f 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) {j : ℕ | f j = f 0} :=
      fun a _ b _ hab => Nat.cast_injective hab
    refine Set.Infinite.mono ?_ ((Set.infinite_image_iff hinj).2 hA)
    rintro _ ⟨j, hj, rfl⟩
    show Polynomial.eval ((j : ℕ) : ℚ) (P - Polynomial.C (f 0)) = 0
    rw [Polynomial.eval_sub, Polynomial.eval_C, hP j]
    exact sub_eq_zero.2 hj
  have h2 := congrArg (Polynomial.eval (k : ℚ)) hQ
  rw [Polynomial.eval_sub, Polynomial.eval_C, hP k, Polynomial.eval_zero] at h2
  exact sub_eq_zero.1 h2

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro n i r hi hr hinf k
  unfold Hypothesis at H
  apply H _ _ (knot_twist hi hr k) hr
  intro v hv m hfin
  unfold IsFiniteType at hfin
  have hv' := hv
  unfold IsKnotInvariant at hv'
  have hdiff : ∀ j, (fwdDiff (1 : ℕ))^[m + 1] (fun k => v (n, twistWord i k r)) j = 0 := by
    intro j
    rw [← G_eq v hv n i r hi hr (m + 1) j]
    refine hfin _ (knot_twist hi hr (m + 1 + j)) _ (Sset_card (m + 1)) ?_
    intro t ht
    have := Sset_lt (m + 1) t ht
    show t < (twistWord i (m + 1 + j) r).length
    simp only [twistWord, List.length_append, List.length_replicate]
    omega
  have hA : Set.Infinite {j : ℕ | v (n, twistWord i j r) = v (n, twistWord i 0 r)} := by
    refine Set.Infinite.mono ?_ hinf
    intro j hj
    show v (n, twistWord i j r) = v (n, twistWord i 0 r)
    rw [tw_zero]
    exact hv' _ _ (knot_twist hi hr j) hr hj
  have key := poly_const (fun k => v (n, twistWord i k r)) m hdiff hA k
  calc v (n, twistWord i k r) = v (n, twistWord i 0 r) := key
    _ = v (n, r) := by rw [tw_zero]
