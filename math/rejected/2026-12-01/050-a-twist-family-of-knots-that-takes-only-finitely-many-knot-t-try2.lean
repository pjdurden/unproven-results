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
/-- The braid word `σ_i^{±2k} · w`: the knot `w` with `k` full twists of the adjacent
strands `i` and `i+1` inserted at the base point. -/
def twisted (i : ℕ) (b : Bool) (w : BWord) (k : ℕ) : BWord :=
  List.replicate (2 * k) (i, b) ++ w

/-- If the twist family `K_k = closure(σ_i^{±2k} w)`, `k = 0, 1, 2, ...`, meets only finitely
many knot types, then every `K_k` is isotopic to `K_0`. -/
def Result : Prop :=
  ∀ (n i : ℕ) (b : Bool) (w : BWord), IsKnotWord (n, w) → i + 1 < n →
    (∃ F : Finset ℕ, ∀ k, ∃ j ∈ F, Isotopic (n, twisted i b w k) (n, twisted i b w j)) →
    ∀ k, Isotopic (n, twisted i b w k) (n, w)

-- @@ Proof
lemma strandPerm_append (u w : BWord) : strandPerm (u ++ w) = strandPerm u * strandPerm w := by
  simp [strandPerm, List.map_append, List.prod_append]

lemma strandPerm_rep (r i : ℕ) (b : Bool) : strandPerm (List.replicate (2 * r) (i, b)) = 1 := by
  simp only [strandPerm, List.map_replicate, List.prod_replicate, pow_mul, sq,
    Equiv.swap_mul_self, one_pow]

lemma knot_rep (n i r : ℕ) (b : Bool) (w : BWord) (hw : IsKnotWord (n, w)) (hi : i + 1 < n) :
    IsKnotWord (n, List.replicate (2 * r) (i, b) ++ w) := by
  unfold IsKnotWord at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨h1, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; exact hi
    · exact h2 x hx
  · intro k hk
    obtain ⟨m, hm⟩ := h3 k hk
    refine ⟨m, ?_⟩
    show (strandPerm (List.replicate (2 * r) (i, b) ++ w) ^ m) 0 = k
    rw [strandPerm_append, strandPerm_rep, one_mul]
    exact hm

lemma strandPerm_eq_of_fst (u w : BWord) (h : u.map Prod.fst = w.map Prod.fst) :
    strandPerm u = strandPerm w := by
  have key : ∀ l : BWord,
      strandPerm l = ((l.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
    intro l
    unfold strandPerm
    rw [List.map_map]
    try rfl
  rw [key u, key w, h]

lemma valid_of_fst (n : ℕ) (u w : BWord) (h : u.map Prod.fst = w.map Prod.fst)
    (hw : Valid n w) : Valid n u := by
  intro x hx
  have hx' : x.1 ∈ w.map Prod.fst := by
    rw [← h]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx'
  rw [← hyx]
  exact hw y hy

lemma knot_of_fst (n : ℕ) (u w : BWord) (h : u.map Prod.fst = w.map Prod.fst)
    (hw : IsKnotWord (n, w)) : IsKnotWord (n, u) := by
  unfold IsKnotWord at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨h1, valid_of_fst n u w h h2, ?_⟩
  intro k hk
  obtain ⟨m, hm⟩ := h3 k hk
  refine ⟨m, ?_⟩
  show (strandPerm u ^ m) 0 = k
  rw [strandPerm_eq_of_fst u w h]
  exact hm

lemma map_fst_flipAt (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  refine List.ext_getElem ?_ ?_
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j ∈ T <;> simp [flipAt, hj]

lemma knot_flip (n : ℕ) (T : Finset ℕ) (u : BWord) (h : IsKnotWord (n, u)) :
    IsKnotWord (n, flipAt T u) :=
  knot_of_fst n (flipAt T u) u (map_fst_flipAt T u) h

lemma knot_valid {p : ℕ × BWord} (h : IsKnotWord p) : Valid p.1 p.2 := by
  unfold IsKnotWord at h
  exact h.2.1

lemma flipAt_empty (u : BWord) : flipAt ∅ u = u := by
  refine List.ext_getElem ?_ ?_
  · simp [flipAt]
  · intro j h1 h2
    simp [flipAt]

lemma flipAt_append_left (T : Finset ℕ) (A R : BWord) (hT : ∀ j ∈ T, j < A.length) :
    flipAt T (A ++ R) = flipAt T A ++ R := by
  refine List.ext_getElem ?_ ?_
  · simp [flipAt]
  · intro j h1 h2
    simp only [flipAt, List.getElem_mapIdx]
    by_cases hj : j < A.length
    · simp [List.getElem_append, hj]
    · have hm : j ∉ T := fun h => hj (hT j h)
      simp [List.getElem_append, hj, hm]

lemma flipAt_insert_len (T : Finset ℕ) (B R : BWord) (y : ℕ × Bool)
    (hT : ∀ j ∈ T, j < B.length) :
    flipAt (insert B.length T) (B ++ y :: R) = flipAt T B ++ (y.1, !y.2) :: R := by
  refine List.ext_getElem ?_ ?_
  · simp [flipAt]
  · intro j h1 h2
    simp only [flipAt, List.getElem_mapIdx]
    rcases lt_trichotomy j B.length with hj | hj | hj
    · have hne : j ≠ B.length := by omega
      by_cases hm : j ∈ T
      · simp [List.getElem_append, hj, hm, hne]
      · simp [List.getElem_append, hj, hm, hne]
    · subst hj
      simp [List.getElem_append]
    · have hm : j ∉ T := fun h => by have := hT j h; omega
      have hne : j ≠ B.length := by omega
      have hlt : ¬ j < B.length := by omega
      obtain ⟨t, rfl⟩ : ∃ t, j = B.length + (t + 1) := ⟨j - B.length - 1, by omega⟩
      simp [List.getElem_append, hm, hne, hlt]

/-- The word `σ^{2r} σ^{2k} w`. -/
def ladder (i : ℕ) (b : Bool) (w : BWord) (r k : ℕ) : BWord :=
  List.replicate (2 * r) (i, b) ++ (List.replicate (2 * k) (i, b) ++ w)

lemma ladder_succ_left (i : ℕ) (b : Bool) (w : BWord) (r k : ℕ) :
    ladder i b w (r + 1) k = ladder i b w r (k + 1) := by
  unfold ladder
  rw [show 2 * (r + 1) = 2 * r + 2 by ring, show 2 * (k + 1) = 2 + 2 * k by ring,
    List.replicate_add, List.replicate_add]
  simp only [List.append_assoc]

lemma ladder_split (i : ℕ) (b : Bool) (w : BWord) (r k : ℕ) :
    ladder i b w (r + 1) k = (List.replicate (2 * r) (i, b) ++ [(i, b)]) ++
      (i, b) :: (List.replicate (2 * k) (i, b) ++ w) := by
  unfold ladder
  rw [show 2 * (r + 1) = 2 * r + 2 by ring, List.replicate_add]
  rw [show List.replicate 2 (i, b) = [(i, b), (i, b)] from rfl]
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]

lemma knot_ladder (n i : ℕ) (b : Bool) (w : BWord) (hw : IsKnotWord (n, w)) (hi : i + 1 < n)
    (r k : ℕ) : IsKnotWord (n, ladder i b w r k) :=
  knot_rep n i r b _ (knot_rep n i k b w hw hi) hi

lemma flip_ladder_base (i : ℕ) (b : Bool) (w : BWord) (r k : ℕ) (T : Finset ℕ)
    (hT : ∀ j ∈ T, j < 2 * r) :
    flipAt T (ladder i b w r k) =
      flipAt T (List.replicate (2 * r) (i, b)) ++ (List.replicate (2 * k) (i, b) ++ w) := by
  unfold ladder
  apply flipAt_append_left
  intro j hj
  rw [List.length_replicate]
  exact hT j hj

lemma flip_ladder_ins (i : ℕ) (b : Bool) (w : BWord) (r k : ℕ) (T : Finset ℕ)
    (hT : ∀ j ∈ T, j < 2 * r) :
    flipAt (insert (2 * r + 1) T) (ladder i b w (r + 1) k) =
      flipAt T (List.replicate (2 * r) (i, b)) ++ [(i, b), (i, !b)] ++
        (List.replicate (2 * k) (i, b) ++ w) := by
  have hB : (List.replicate (2 * r) (i, b) ++ [(i, b)]).length = 2 * r + 1 := by simp
  rw [ladder_split, ← hB, flipAt_insert_len, flipAt_append_left]
  · simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  all_goals
    intro j hj
    have := hT j hj
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega

/-- Positions `1, 3, ..., 2r-1`. -/
def oddSet : ℕ → Finset ℕ
  | 0 => ∅
  | r + 1 => insert (2 * r + 1) (oddSet r)

lemma oddSet_lt (r : ℕ) : ∀ j ∈ oddSet r, j < 2 * r := by
  induction r with
  | zero => intro j hj; simp [oddSet] at hj
  | succ r ih =>
    intro j hj
    simp only [oddSet, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · omega
    · have := ih j hj; omega

lemma oddSet_card (r : ℕ) : (oddSet r).card = r := by
  induction r with
  | zero => simp [oddSet]
  | succ r ih =>
    have h : 2 * r + 1 ∉ oddSet r := fun h => by have := oddSet_lt r _ h; omega
    simp [oddSet, h, ih]

/-- Iterated forward difference. -/
def iterDiff : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, k => f k
  | r + 1, f, k => iterDiff r f (k + 1) - iterDiff r f k

lemma iterDiff_succ' (r : ℕ) (f : ℕ → ℚ) (k : ℕ) :
    iterDiff (r + 1) f k = iterDiff r (fun k => f (k + 1) - f k) k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    show iterDiff (r + 1) f (k + 1) - iterDiff (r + 1) f k =
      iterDiff r (fun k => f (k + 1) - f k) (k + 1) - iterDiff r (fun k => f (k + 1) - f k) k
    rw [ih, ih]

lemma const_of_iterDiff (m : ℕ) : ∀ f : ℕ → ℚ, (∀ k, iterDiff (m + 1) f k = 0) →
    (∃ B, ∀ k, |f k| ≤ B) → ∀ k, f k = f 0 := by
  induction m with
  | zero =>
    intro f hD _ k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := hD k
      change f (k + 1) - f k = 0 at h
      linarith
  | succ m ih =>
    intro f hD hBd k
    obtain ⟨B, hB⟩ := hBd
    have hgD : ∀ k, iterDiff (m + 1) (fun k => f (k + 1) - f k) k = 0 := by
      intro k
      have h := hD k
      rw [iterDiff_succ'] at h
      exact h
    have hgB : ∃ B', ∀ k, |(fun k => f (k + 1) - f k) k| ≤ B' :=
      ⟨2 * B, fun k => by
        show |f (k + 1) - f k| ≤ 2 * B
        have h1 := abs_le.mp (hB (k + 1))
        have h2 := abs_le.mp (hB k)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
    have hgc : ∀ k, f (k + 1) - f k = f (0 + 1) - f 0 :=
      ih (fun k => f (k + 1) - f k) hgD hgB
    have hlin : ∀ k : ℕ, f k = f 0 + (k : ℚ) * (f (0 + 1) - f 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have := hgc k
        push_cast
        linarith
    have hc : f (0 + 1) - f 0 = 0 := by
      by_contra hne
      have hpos : 0 < |f (0 + 1) - f 0| := abs_pos.mpr hne
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / |f (0 + 1) - f 0|)
      have h1 := abs_le.mp (hB N)
      have h2 := abs_le.mp (hB 0)
      have h3 := hlin N
      have h4 : |(N : ℚ) * (f (0 + 1) - f 0)| ≤ 2 * B :=
        abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
      rw [abs_mul, Nat.abs_cast] at h4
      have h5 := mul_lt_mul_of_pos_right hN hpos
      have hne' : |f (0 + 1) - f 0| ≠ 0 := ne_of_gt hpos
      have h6 : 2 * B / |f (0 + 1) - f 0| * |f (0 + 1) - f 0| = 2 * B := by
        field_simp
      linarith
    rw [hlin k, hc, mul_zero, add_zero]

/-- The ladder cube. -/
def cube (v : ℕ × BWord → ℚ) (n i : ℕ) (b : Bool) (w : BWord) (r k : ℕ) : ℚ :=
  ∑ T ∈ (oddSet r).powerset, (-1 : ℚ) ^ T.card * v (n, flipAt T (ladder i b w r k))

lemma cube_zero (v : ℕ × BWord → ℚ) (n i : ℕ) (b : Bool) (w : BWord) (k : ℕ) :
    cube v n i b w 0 k = v (n, twisted i b w k) := by
  simp [cube, oddSet, flipAt_empty, ladder, twisted]

lemma cube_succ (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (n i : ℕ) (b : Bool)
    (w : BWord) (hw : IsKnotWord (n, w)) (hi : i + 1 < n) (r k : ℕ) :
    cube v n i b w (r + 1) k = cube v n i b w r (k + 1) - cube v n i b w r k := by
  have hnot : 2 * r + 1 ∉ oddSet r := fun h => by have := oddSet_lt r _ h; omega
  unfold cube
  rw [show oddSet (r + 1) = insert (2 * r + 1) (oddSet r) from rfl,
    Finset.sum_powerset_insert hnot, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [ladder_succ_left]
  · apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.mem_powerset] at hT
    have hTlt : ∀ j ∈ T, j < 2 * r := fun j hj => oddSet_lt r j (hT hj)
    have hnT : 2 * r + 1 ∉ T := fun h => hnot (hT h)
    have hc : (insert (2 * r + 1) T).card = T.card + 1 := by simp [hnT]
    have hk1 : IsKnotWord (n, flipAt (insert (2 * r + 1) T) (ladder i b w (r + 1) k)) :=
      knot_flip n _ _ (knot_ladder n i b w hw hi (r + 1) k)
    have hk2 : IsKnotWord (n, flipAt T (ladder i b w r k)) :=
      knot_flip n _ _ (knot_ladder n i b w hw hi r k)
    have hval : Valid n (flipAt T (List.replicate (2 * r) (i, b)) ++
        (List.replicate (2 * k) (i, b) ++ w)) := by
      have := knot_valid hk2
      rw [flip_ladder_base i b w r k T hTlt] at this
      exact this
    have hiso : Isotopic (n, flipAt (insert (2 * r + 1) T) (ladder i b w (r + 1) k))
        (n, flipAt T (ladder i b w r k)) := by
      rw [flip_ladder_ins i b w r k T hTlt, flip_ladder_base i b w r k T hTlt]
      exact Relation.EqvGen.rel _ _ (Step.cancel n i b _ _ hval hi)
    rw [hc, hv _ _ hk1 hk2 hiso]
    ring

lemma cube_eq_iterDiff (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (n i : ℕ) (b : Bool)
    (w : BWord) (hw : IsKnotWord (n, w)) (hi : i + 1 < n) (r : ℕ) :
    ∀ k, cube v n i b w r k = iterDiff r (fun j => v (n, twisted i b w j)) k := by
  induction r with
  | zero =>
    intro k
    rw [cube_zero]
    try rfl
  | succ r ih =>
    intro k
    rw [cube_succ v hv n i b w hw hi, ih, ih]
    try rfl

theorem main : Hypothesis → Result := by
  intro hyp n i b w hw hi hfam k
  obtain ⟨F, hF⟩ := hfam
  have hk : ∀ j, IsKnotWord (n, twisted i b w j) := fun j => knot_rep n i j b w hw hi
  refine hyp (n, twisted i b w k) (n, w) (hk k) hw ?_
  intro v hv m hfin
  have hD : ∀ j, iterDiff (m + 1) (fun j => v (n, twisted i b w j)) j = 0 := by
    intro j
    rw [← cube_eq_iterDiff v hv n i b w hw hi (m + 1) j]
    unfold cube
    exact hfin (n, ladder i b w (m + 1) j) (knot_ladder n i b w hw hi (m + 1) j)
      (oddSet (m + 1)) (oddSet_card _) (fun l hl => by
        have := oddSet_lt _ l hl
        simp only [ladder, List.length_append, List.length_replicate]
        omega)
  have hB : ∃ B, ∀ j, |(fun j => v (n, twisted i b w j)) j| ≤ B := by
    refine ⟨∑ j ∈ F, |v (n, twisted i b w j)|, fun j => ?_⟩
    obtain ⟨l, hl, hiso⟩ := hF j
    show |v (n, twisted i b w j)| ≤ _
    rw [hv _ _ (hk j) (hk l) hiso]
    exact Finset.single_le_sum (f := fun j => |v (n, twisted i b w j)|)
      (fun j _ => abs_nonneg _) hl
  have hc := const_of_iterDiff m _ hD hB k
  have h0 : twisted i b w 0 = w := by simp [twisted]
  have e : v (n, twisted i b w 0) = v (n, w) := by rw [h0]
  exact hc.trans e
