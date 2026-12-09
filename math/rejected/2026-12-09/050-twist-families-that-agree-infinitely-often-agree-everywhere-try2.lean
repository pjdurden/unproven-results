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

/-- If two full-twist families of knots are isotopic for infinitely many twist numbers,
they are isotopic for every twist number (in particular the untwisted knots agree). -/
def Result : Prop :=
  ∀ (n i n' j : ℕ) (r r' : BWord), i + 1 < n → j + 1 < n' →
    IsKnotWord (n, r) → IsKnotWord (n', r') →
    Set.Infinite {k : ℕ | Isotopic (n, twistWord i k r) (n', twistWord j k r')} →
    ∀ k : ℕ, Isotopic (n, twistWord i k r) (n', twistWord j k r')

-- @@ Proof
def Sset : ℕ → Finset ℕ
  | 0 => ∅
  | N + 1 => insert (2 * N) (Sset N)

lemma Sset_lt : ∀ N, ∀ j ∈ Sset N, j < 2 * N
  | 0 => by
      intro j hj
      rw [show Sset 0 = ∅ from rfl] at hj
      simp at hj
  | N + 1 => by
      intro j hj
      rw [show Sset (N + 1) = insert (2 * N) (Sset N) from rfl, Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · omega
      · have := Sset_lt N j hj
        omega

lemma Sset_card : ∀ N, (Sset N).card = N
  | 0 => rfl
  | N + 1 => by
      have h : 2 * N ∉ Sset N := fun h => by have := Sset_lt N _ h; omega
      rw [show Sset (N + 1) = insert (2 * N) (Sset N) from rfl,
        Finset.card_insert_of_notMem h, Sset_card N]

lemma mapIdx_id' (f : ℕ → ℕ × Bool → ℕ × Bool) (l : BWord) (h : ∀ j x, f j x = x) :
    l.mapIdx f = l := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [List.getElem_mapIdx, h]

lemma mapIdx_congr' (f g : ℕ → ℕ × Bool → ℕ × Bool) (l : BWord)
    (h : ∀ j < l.length, ∀ x, f j x = g j x) : l.mapIdx f = l.mapIdx g := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_mapIdx]
    exact h j (by simpa using h1) _

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  unfold flipAt
  apply mapIdx_id'
  intro j x
  simp

lemma flip_app (T : Finset ℕ) (X Y : BWord) (hT : ∀ j ∈ T, j < X.length) :
    flipAt T (X ++ Y) = flipAt T X ++ Y := by
  unfold flipAt
  rw [List.mapIdx_append]
  congr 1
  apply mapIdx_id'
  intro j x
  have h1 : j + X.length ∉ T := fun h => by have := hT _ h; omega
  have h2 : X.length + j ∉ T := fun h => by have := hT _ h; omega
  simp [h1, h2]

lemma flip_ins (T : Finset ℕ) (X Y : BWord) (a : ℕ × Bool) (hT : ∀ j ∈ T, j < X.length) :
    flipAt (insert X.length T) (X ++ a :: Y) = flipAt T X ++ (a.1, !a.2) :: Y := by
  unfold flipAt
  rw [List.mapIdx_append, List.mapIdx_cons]
  congr 1
  · apply mapIdx_congr'
    intro j hj x
    have hne : j ≠ X.length := by omega
    by_cases h : j ∈ T <;> simp [Finset.mem_insert, hne, h]
  · congr 1
    · simp
    · apply mapIdx_id'
      intro j x
      split_ifs with h
      · exfalso
        rw [Finset.mem_insert] at h
        rcases h with h | h
        · omega
        · have := hT _ h
          omega
      · rfl

lemma flipAt_fst (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    simp only [List.getElem_map, flipAt, List.getElem_mapIdx]
    split_ifs <;> rfl

lemma tw_zero (i : ℕ) (r : BWord) : twistWord i 0 r = r := by
  simp [twistWord]

lemma tw_succ (i k : ℕ) (r : BWord) :
    twistWord i (k + 1) r = (i, true) :: (i, true) :: twistWord i k r := by
  unfold twistWord
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.replicate_succ, List.replicate_succ]
  rfl

lemma tw_split (i N k : ℕ) (r : BWord) :
    twistWord i (k + N) r = List.replicate (2 * N) (i, true) ++ twistWord i k r := by
  unfold twistWord
  rw [show 2 * (k + N) = 2 * N + 2 * k by ring, List.replicate_add, List.append_assoc]

lemma sp_cc (a : ℕ × Bool) (w : BWord) : strandPerm (a :: a :: w) = strandPerm w := by
  unfold strandPerm
  rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
    Equiv.swap_mul_self, one_mul]

lemma sp_fst (w : BWord) :
    strandPerm w = ((w.map Prod.fst).map fun a => Equiv.swap a (a + 1)).prod := by
  unfold strandPerm
  rw [List.map_map]
  try rfl

lemma knot_cc (n i : ℕ) (w : BWord) (hi : i + 1 < n) (hw : IsKnotWord (n, w)) :
    IsKnotWord (n, (i, true) :: (i, true) :: w) := by
  unfold IsKnotWord at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ (i, true) :: (i, true) :: w, x.1 + 1 < n
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hi
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hi
    exact h2 x hx
  · intro k hk
    obtain ⟨m, hm⟩ := h3 k hk
    refine ⟨m, ?_⟩
    show (strandPerm ((i, true) :: (i, true) :: w) ^ m) 0 = k
    rw [sp_cc]
    exact hm

lemma knot_tw (n i : ℕ) (r : BWord) (hi : i + 1 < n) (hr : IsKnotWord (n, r)) :
    ∀ k, IsKnotWord (n, twistWord i k r)
  | 0 => by rw [tw_zero]; exact hr
  | k + 1 => by rw [tw_succ]; exact knot_cc n i _ hi (knot_tw n i r hi hr k)

lemma knot_fst (n : ℕ) (w w' : BWord) (hw : IsKnotWord (n, w))
    (he : w'.map Prod.fst = w.map Prod.fst) : IsKnotWord (n, w') := by
  unfold IsKnotWord at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ w', x.1 + 1 < n
    intro x hx
    have hm : x.1 ∈ w.map Prod.fst := by
      rw [← he]
      exact List.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hm
    rw [← hyx]
    exact h2 y hy
  · intro k hk
    obtain ⟨m, hm⟩ := h3 k hk
    refine ⟨m, ?_⟩
    have hs : strandPerm w' = strandPerm w := by rw [sp_fst w', sp_fst w, he]
    show (strandPerm w' ^ m) 0 = k
    rw [hs]
    exact hm

def G (v : ℕ × BWord → ℚ) (n i : ℕ) (r : BWord) (N k : ℕ) : ℚ :=
  ∑ T ∈ (Sset N).powerset, (-1 : ℚ) ^ T.card * v (n, flipAt T (twistWord i (k + N) r))

lemma G_zero (v : ℕ × BWord → ℚ) (n i : ℕ) (r : BWord) (k : ℕ) :
    G v n i r 0 k = v (n, twistWord i k r) := by
  simp [G, Sset, flipAt_empty]

lemma G_rec (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (n i : ℕ) (r : BWord)
    (hi : i + 1 < n) (hr : IsKnotWord (n, r)) (N k : ℕ) :
    G v n i r (N + 1) k = G v n i r N (k + 1) - G v n i r N k := by
  have hnot : 2 * N ∉ Sset N := fun h => by have := Sset_lt N _ h; omega
  have hlen : (List.replicate (2 * N) (i, true)).length = 2 * N := List.length_replicate ..
  have e1 : (∑ T ∈ (Sset N).powerset, (-1 : ℚ) ^ T.card *
      v (n, flipAt T (twistWord i (k + (N + 1)) r))) = G v n i r N (k + 1) := by
    unfold G
    rw [show k + 1 + N = k + (N + 1) by omega]
  have e2 : (∑ T ∈ (Sset N).powerset, (-1 : ℚ) ^ (insert (2 * N) T).card *
      v (n, flipAt (insert (2 * N) T) (twistWord i (k + (N + 1)) r))) = - G v n i r N k := by
    unfold G
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have htS : ∀ j ∈ t, j < 2 * N := fun j hj => Sset_lt N j (Finset.mem_powerset.1 ht hj)
    have hnt : 2 * N ∉ t := fun h => by have := htS _ h; omega
    have htS' : ∀ j ∈ t, j < (List.replicate (2 * N) (i, true)).length := by
      rw [hlen]; exact htS
    have hw2 : flipAt (insert (2 * N) t) (twistWord i (k + (N + 1)) r) =
        flipAt t (List.replicate (2 * N) (i, true)) ++ (i, false) :: (i, true) ::
          twistWord i k r := by
      rw [show k + (N + 1) = (k + 1) + N by omega, tw_split, tw_succ]
      have := flip_ins t (List.replicate (2 * N) (i, true)) ((i, true) :: twistWord i k r)
        (i, true) htS'
      rw [hlen] at this
      exact this
    have hw3 : flipAt t (twistWord i (k + N) r) =
        flipAt t (List.replicate (2 * N) (i, true)) ++ twistWord i k r := by
      rw [tw_split]
      exact flip_app t _ _ htS'
    have hK2 : IsKnotWord (n, flipAt (insert (2 * N) t) (twistWord i (k + (N + 1)) r)) :=
      knot_fst n _ _ (knot_tw n i r hi hr _) (flipAt_fst _ _)
    have hK3 : IsKnotWord (n, flipAt t (twistWord i (k + N) r)) :=
      knot_fst n _ _ (knot_tw n i r hi hr _) (flipAt_fst _ _)
    have hV : Valid n (flipAt t (List.replicate (2 * N) (i, true)) ++ twistWord i k r) := by
      rw [← hw3]
      unfold IsKnotWord at hK3
      exact hK3.2.1
    have hstep := Step.cancel n i false (flipAt t (List.replicate (2 * N) (i, true)))
      (twistWord i k r) hV hi
    have hiso : Isotopic (n, flipAt (insert (2 * N) t) (twistWord i (k + (N + 1)) r))
        (n, flipAt t (twistWord i (k + N) r)) := by
      rw [hw2, hw3]
      show Relation.EqvGen Step _ _
      exact Relation.EqvGen.rel _ _ (by simpa using hstep)
    rw [hv _ _ hK2 hK3 hiso, Finset.card_insert_of_notMem hnt, pow_succ]
    ring
  have e3 : G v n i r (N + 1) k = (∑ T ∈ (Sset N).powerset, (-1 : ℚ) ^ T.card *
      v (n, flipAt T (twistWord i (k + (N + 1)) r))) + (∑ T ∈ (Sset N).powerset,
      (-1 : ℚ) ^ (insert (2 * N) T).card *
      v (n, flipAt (insert (2 * N) T) (twistWord i (k + (N + 1)) r))) := by
    unfold G
    rw [show Sset (N + 1) = insert (2 * N) (Sset N) from rfl, Finset.sum_powerset_insert hnot]
  rw [e3, e1, e2]
  ring

lemma G_iter (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (n i : ℕ) (r : BWord)
    (hi : i + 1 < n) (hr : IsKnotWord (n, r)) :
    ∀ N, G v n i r N = (fwdDiff 1)^[N] (G v n i r 0)
  | 0 => rfl
  | N + 1 => by
      rw [Function.iterate_succ_apply', ← G_iter v hv n i r hi hr N]
      funext k
      show G v n i r (N + 1) k = G v n i r N (k + 1) - G v n i r N k
      exact G_rec v hv n i r hi hr N k

lemma G_iter' (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (n i : ℕ) (r : BWord)
    (hi : i + 1 < n) (hr : IsKnotWord (n, r)) (N k : ℕ) :
    (fwdDiff 1)^[N] (G v n i r 0) k = G v n i r N k := by
  rw [G_iter v hv n i r hi hr N]

lemma poly_rep (a : ℕ → ℚ) (m : ℕ) : ∃ P : Polynomial ℚ, ∀ k : ℕ,
    P.eval (k : ℚ) = ∑ j ∈ Finset.range (m + 1), (k.choose j : ℚ) * a j := by
  refine ⟨∑ j ∈ Finset.range (m + 1),
    Polynomial.C (a j / (j.factorial : ℚ)) * descPochhammer ℚ j, ?_⟩
  intro k
  first
    | rw [Polynomial.eval_finsetSum]
    | (rw [← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom])
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
  try ring

lemma family_poly (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (m : ℕ)
    (hft : IsFiniteType v m) (n i : ℕ) (r : BWord) (hi : i + 1 < n)
    (hr : IsKnotWord (n, r)) :
    ∃ P : Polynomial ℚ, ∀ k : ℕ, P.eval (k : ℚ) = v (n, twistWord i k r) := by
  have hz : ∀ k, G v n i r (m + 1) k = 0 := by
    intro k
    have hK := knot_tw n i r hi hr (k + (m + 1))
    have h := hft _ hK (Sset (m + 1)) (Sset_card _) (by
      intro j hj
      have := Sset_lt _ j hj
      show j < (twistWord i (k + (m + 1)) r).length
      simp only [twistWord, List.length_append, List.length_replicate]
      omega)
    exact h
  have hbig : ∀ d k, G v n i r (m + 1 + d) k = 0 := by
    intro d
    induction d with
    | zero => intro k; exact hz k
    | succ d ih =>
      intro k
      rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega, G_rec v hv n i r hi hr, ih, ih,
        sub_zero]
  have hnewton : ∀ k, G v n i r 0 k =
      ∑ j ∈ Finset.range (m + 1), (k.choose j : ℚ) * G v n i r j 0 := by
    intro k
    have key := shift_eq_sum_fwdDiff_iter (1 : ℕ) (G v n i r 0) k 0
    simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at key
    simp only [G_iter' v hv n i r hi hr] at key
    have h1 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * G v n i r j 0 =
        ∑ j ∈ Finset.range (k + m + 1), (k.choose j : ℚ) * G v n i r j 0 := by
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro x hx hx'
        simp only [Finset.mem_range] at hx hx'
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have h2 : ∑ j ∈ Finset.range (m + 1), (k.choose j : ℚ) * G v n i r j 0 =
        ∑ j ∈ Finset.range (k + m + 1), (k.choose j : ℚ) * G v n i r j 0 := by
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro x hx hx'
        simp only [Finset.mem_range] at hx hx'
        obtain ⟨d, rfl⟩ : ∃ d, x = m + 1 + d := ⟨x - (m + 1), by omega⟩
        rw [hbig d 0, mul_zero]
    rw [key, h1, h2]
  obtain ⟨P, hP⟩ := poly_rep (fun j => G v n i r j 0) m
  refine ⟨P, fun k => ?_⟩
  rw [← G_zero v n i r k, hnewton k]
  exact hP k

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro H n i n' j r r' hi hj hr hr' hinf k
  apply H _ _ (knot_tw n i r hi hr k) (knot_tw n' j r' hj hr' k)
  intro v hv m hft
  obtain ⟨P, hP⟩ := family_poly v hv m hft n i r hi hr
  obtain ⟨Q, hQ⟩ := family_poly v hv m hft n' j r' hj hr'
  have himg : ((fun l : ℕ => (l : ℚ)) ''
      {l : ℕ | Isotopic (n, twistWord i l r) (n', twistWord j l r')}).Infinite :=
    hinf.image (by
      intro a _ b _ h
      exact Nat.cast_injective h)
  have hzero : P - Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ himg
    rintro x ⟨l, hl, rfl⟩
    have hl' : Isotopic (n, twistWord i l r) (n', twistWord j l r') := hl
    have := hv _ _ (knot_tw n i r hi hr l) (knot_tw n' j r' hj hr' l) hl'
    show Polynomial.IsRoot (P - Q) (l : ℚ)
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, hP, hQ, this, sub_self]
  have := congrArg (Polynomial.eval (k : ℚ)) hzero
  rw [Polynomial.eval_sub, hP, hQ, Polynomial.eval_zero, sub_eq_zero] at this
  exact this
