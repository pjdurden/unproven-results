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
/-- `K_k`: the closure of `σ_i^(2k) β`, i.e. the knot `(n, β)` with `k` extra full twists
inserted at the crossing `σ_i`. -/
def twistKnot (n i : ℕ) (w : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k) (i, true) ++ w)

/-- A twist family whose knot type is periodic in the number of twists is constant. -/
def Result : Prop :=
  ∀ (n i : ℕ) (w : BWord) (p : ℕ), i + 1 < n → IsKnotWord (n, w) → 0 < p →
    (∀ k, Isotopic (twistKnot n i w (k + p)) (twistKnot n i w k)) →
    ∀ k, Isotopic (twistKnot n i w k) (n, w)

-- @@ Proof
def fd (f : ℕ → ℚ) : ℕ → ℚ := fun y => f (y + 1) - f y

theorem alt_sum (f : ℕ → ℚ) (S : Finset ℕ) :
    ∀ y, ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * f (y + (S.card - T.card)) = (fd^[S.card] f) y := by
  refine Finset.induction_on S ?_ ?_
  · intro y
    simp
  · intro a S ha ih y
    have hc : (insert a S).card = S.card + 1 := by
      first
        | exact Finset.card_insert_of_notMem ha
        | exact Finset.card_insert_of_not_mem ha
        | simp [ha]
    rw [hc, Finset.sum_powerset_insert ha, Function.iterate_succ_apply']
    show _ = (fd^[S.card] f) (y + 1) - (fd^[S.card] f) y
    rw [← ih (y + 1), ← ih y, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have haT : a ∉ T := fun h => ha (hTS h)
    have hcT : T.card ≤ S.card := Finset.card_le_card hTS
    have hci : (insert a T).card = T.card + 1 := by
      first
        | exact Finset.card_insert_of_notMem haT
        | exact Finset.card_insert_of_not_mem haT
        | simp [haT]
    rw [hci]
    have e1 : y + (S.card + 1 - T.card) = y + 1 + (S.card - T.card) := by omega
    have e2 : y + (S.card + 1 - (T.card + 1)) = y + (S.card - T.card) := by omega
    rw [e1, e2, pow_succ]
    ring

theorem fd_period (p : ℕ) (f : ℕ → ℚ) (hf : ∀ y, f (y + p) = f y) :
    ∀ y, fd f (y + p) = fd f y := by
  intro y
  show f (y + p + 1) - f (y + p) = f (y + 1) - f y
  rw [show y + p + 1 = y + 1 + p by omega, hf, hf]

theorem fd_const (f : ℕ → ℚ) (h : ∀ y, fd f y = 0) : ∀ y, f y = f 0 := by
  intro y
  induction y with
  | zero => rfl
  | succ y ih =>
    have h1 := h y
    simp only [fd] at h1
    linarith

theorem key_period (p : ℕ) (hp : 0 < p) (f : ℕ → ℚ) (hf : ∀ y, f (y + p) = f y)
    (h : ∀ y, fd (fd f) y = 0) : ∀ y, fd f y = 0 := by
  have hc := fd_const (fd f) h
  have hsum : ∑ y ∈ Finset.range p, fd f y = f p - f 0 := Finset.sum_range_sub f p
  have hp0 : f p = f 0 := by simpa using hf 0
  have h2 : ∑ y ∈ Finset.range p, fd f y = ∑ y ∈ Finset.range p, fd f 0 :=
    Finset.sum_congr rfl (fun y _ => hc y)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : (p : ℚ) * fd f 0 = 0 := by rw [← h2, hsum, hp0, sub_self]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h0 : fd f 0 = 0 := by
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hp'
    · exact h4
  intro y
  rw [hc y, h0]

theorem periodic_const (p : ℕ) (hp : 0 < p) :
    ∀ (c : ℕ) (f : ℕ → ℚ), (∀ y, f (y + p) = f y) → (∀ y, (fd^[c + 1] f) y = 0) →
      ∀ y, fd f y = 0 := by
  intro c
  induction c with
  | zero =>
    intro f _ h y
    exact h y
  | succ c ih =>
    intro f hf h
    have h1 : ∀ y, (fd^[c + 1] (fd f)) y = 0 := by
      first
        | exact fun y => h y
        | (intro y
           have := h y
           rwa [Function.iterate_succ_apply] at this)
    exact key_period p hp f hf (ih (fd f) (fd_period p f hf) h1)

theorem valid_rep_append {n i : ℕ} {w : BWord} (hi : i + 1 < n) (hw : Valid n w) (N : ℕ) :
    Valid n (List.replicate N (i, true) ++ w) := by
  unfold Valid at hw ⊢
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · rw [List.eq_of_mem_replicate h]
    exact hi
  · exact hw x h

theorem valid_cons {n i : ℕ} {w : BWord} (hi : i + 1 < n) (hw : Valid n w) (b : Bool) :
    Valid n ((i, b) :: w) := by
  unfold Valid at hw ⊢
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · rw [h]
    exact hi
  · exact hw x h

theorem strandPerm_fst (l : BWord) :
    strandPerm l = ((l.map Prod.fst).map fun j => Equiv.swap j (j + 1)).prod := by
  unfold strandPerm
  rw [List.map_map] <;> rfl

theorem flipAt_fst (T : Finset ℕ) (l : BWord) :
    (flipAt T l).map Prod.fst = l.map Prod.fst := by
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  simp only [List.getElem_map, flipAt, List.getElem_mapIdx]
  first
    | (split_ifs <;> rfl)
    | rfl
    | simp

theorem perm_flipAt (T : Finset ℕ) (l : BWord) : strandPerm (flipAt T l) = strandPerm l := by
  rw [strandPerm_fst, strandPerm_fst l, flipAt_fst]

theorem valid_of_fst {n : ℕ} {l l' : BWord} (h : l.map Prod.fst = l'.map Prod.fst)
    (hv : Valid n l) : Valid n l' := by
  unfold Valid at hv ⊢
  intro x hx
  have hx' : x.1 ∈ l.map Prod.fst := by
    rw [h]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx'
  rw [← hyx]
  exact hv y hy

theorem knot_of_perm {n : ℕ} {l l' : BWord} (hk : IsKnotWord (n, l)) (hv : Valid n l')
    (hp : strandPerm l' = strandPerm l) : IsKnotWord (n, l') := by
  unfold IsKnotWord at hk ⊢
  refine ⟨hk.1, hv, ?_⟩
  show ∀ j < n, ∃ m : ℕ, (strandPerm l' ^ m) 0 = j
  rw [hp]
  exact hk.2.2

theorem perm_twist (i k : ℕ) (w : BWord) :
    strandPerm (List.replicate (2 * k) (i, true) ++ w) = strandPerm w := by
  first
    | (simp only [strandPerm, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate]
       rw [pow_mul, pow_two, Equiv.swap_mul_self, one_pow, one_mul])
    | simp [strandPerm, pow_mul, sq, Equiv.swap_mul_self]

theorem twist_knot (n i : ℕ) (w : BWord) (hi : i + 1 < n) (hw : IsKnotWord (n, w)) (k : ℕ) :
    IsKnotWord (twistKnot n i w k) := by
  have hv : Valid n w := hw.2.1
  exact knot_of_perm hw (valid_rep_append hi hv (2 * k)) (perm_twist i k w)

theorem mapIdx_id' (l : BWord) (f : ℕ → ℕ × Bool → ℕ × Bool)
    (h : ∀ j (hj : j < l.length), f j l[j] = l[j]) : l.mapIdx f = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_mapIdx]
  exact h j h2

theorem flipAt_of_forall (T : Finset ℕ) (l : BWord) (h : ∀ j ∈ T, l.length ≤ j) :
    flipAt T l = l := by
  unfold flipAt
  apply mapIdx_id'
  intro j hj
  exact if_neg (fun hm => by have := h j hm; omega)

theorem flipAt_congr (T T' : Finset ℕ) (l : BWord) (h : ∀ j < l.length, (j ∈ T ↔ j ∈ T')) :
    flipAt T l = flipAt T' l := by
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  have hj : j < l.length := by simpa [flipAt] using h1
  simp only [flipAt, List.getElem_mapIdx]
  by_cases hT : j ∈ T
  · rw [if_pos hT, if_pos ((h j hj).mp hT)]
  · rw [if_neg hT, if_neg (fun h' => hT ((h j hj).mpr h'))]

theorem flipAt_append_cons (T : Finset ℕ) (u : BWord) (x : ℕ × Bool) (v : BWord)
    (h : ∀ j ∈ T, j ≤ u.length) :
    flipAt T (u ++ x :: v) = flipAt T u ++ (if u.length ∈ T then (x.1, !x.2) else x) :: v := by
  unfold flipAt
  rw [List.mapIdx_append, List.mapIdx_cons]
  congr 1
  congr 1
  · simp
  · apply mapIdx_id'
    intro j hj
    exact if_neg (fun hm => by have := h _ hm; omega)

theorem twist_isotopic (n i : ℕ) (hi : i + 1 < n) (R : ℕ) :
    ∀ (q : ℕ) (T : Finset ℕ) (w : BWord), q ≤ R → T ⊆ Finset.Ico R (R + q) → Valid n w →
      Isotopic (n, flipAt T (List.replicate (R + q) (i, true) ++ w))
        (n, List.replicate (R + q - 2 * T.card) (i, true) ++ w) := by
  intro q
  induction q with
  | zero =>
    intro T w _ hTS _
    have hT : T = ∅ := by simpa using hTS
    subst hT
    rw [flipAt_of_forall ∅ _ (fun j hj => by simp at hj)]
    simp only [Finset.card_empty, Nat.mul_zero, Nat.sub_zero]
    exact Relation.EqvGen.refl _
  | succ q ih =>
    intro T w hqR hTS hw
    have hTS' : T.erase (R + q) ⊆ Finset.Ico R (R + q) := by
      intro j hj
      rw [Finset.mem_erase] at hj
      have h3 := hTS hj.2
      rw [Finset.mem_Ico] at h3 ⊢
      obtain ⟨h4, h5⟩ := h3
      have h6 := hj.1
      exact ⟨h4, by omega⟩
    have hcard' : (T.erase (R + q)).card ≤ q := by
      have := Finset.card_le_card hTS'
      simpa using this
    have hle : ∀ j ∈ T, j ≤ (List.replicate (R + q) (i, true)).length := by
      intro j hj
      have h3 := hTS hj
      rw [Finset.mem_Ico] at h3
      rw [List.length_replicate]
      omega
    have hle' : ∀ j ∈ T.erase (R + q), j ≤ (List.replicate (R + q) (i, true)).length :=
      fun j hj => hle j (Finset.mem_of_mem_erase hj)
    have e : List.replicate (R + (q + 1)) (i, true) ++ w
        = List.replicate (R + q) (i, true) ++ (i, true) :: w := by
      rw [← Nat.add_assoc, List.replicate_succ', List.append_assoc] <;> rfl
    have hsplit : flipAt T (List.replicate (R + (q + 1)) (i, true) ++ w)
        = flipAt (T.erase (R + q))
            (List.replicate (R + q) (i, true) ++
              (if R + q ∈ T then (i, false) else (i, true)) :: w) := by
      rw [e, flipAt_append_cons T _ _ _ hle, flipAt_append_cons _ _ _ _ hle']
      congr 1
      · apply flipAt_congr
        intro j hj
        rw [List.length_replicate] at hj
        rw [Finset.mem_erase]
        exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · by_cases hm : R + q ∈ T <;> simp [hm]
    rw [hsplit]
    by_cases hm : R + q ∈ T
    · rw [if_pos hm]
      have hc : (T.erase (R + q)).card + 1 = T.card := Finset.card_erase_add_one hm
      have ih' := ih (T.erase (R + q)) ((i, false) :: w) (by omega) hTS' (valid_cons hi hw false)
      have hx : R + q - 2 * (T.erase (R + q)).card = (R + (q + 1) - 2 * T.card) + 1 := by
        omega
      rw [hx, List.replicate_succ'] at ih'
      have e2 : List.replicate (R + (q + 1) - 2 * T.card) (i, true) ++ [(i, true)] ++ (i, false) :: w
          = List.replicate (R + (q + 1) - 2 * T.card) (i, true) ++ [(i, true), (i, !true)] ++ w := by
        simp
      rw [e2] at ih'
      exact Relation.EqvGen.trans _ _ _ ih'
        (Relation.EqvGen.rel _ _ (Step.cancel n i true _ w (valid_rep_append hi hw _) hi))
    · rw [if_neg hm]
      have hT' : T.erase (R + q) = T := by
        ext j
        rw [Finset.mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hm (by rw [← e]; exact h), h⟩⟩
      rw [hT'] at hTS' hcard' ⊢
      have ih' := ih T ((i, true) :: w) (by omega) hTS' (valid_cons hi hw true)
      have hx : R + (q + 1) - 2 * T.card = (R + q - 2 * T.card) + 1 := by omega
      rw [hx, List.replicate_succ', List.append_assoc]
      exact ih'

theorem twist_fd (n i : ℕ) (w : BWord) (hi : i + 1 < n) (hw : IsKnotWord (n, w))
    (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (m : ℕ) (hm : IsFiniteType v m) (y : ℕ) :
    (fd^[m + 1] (fun k => v (twistKnot n i w k))) y = 0 := by
  have hS : (Finset.Ico (2 * y + m + 1) (2 * y + m + 1 + (m + 1))).card = m + 1 := by simp
  have hsum := alt_sum (fun k => v (twistKnot n i w k))
    (Finset.Ico (2 * y + m + 1) (2 * y + m + 1 + (m + 1))) y
  rw [hS] at hsum
  rw [← hsum]
  have hk1 : IsKnotWord (twistKnot n i w (y + m + 1)) := twist_knot n i w hi hw (y + m + 1)
  have hidx : ∀ j ∈ Finset.Ico (2 * y + m + 1) (2 * y + m + 1 + (m + 1)),
      j < (twistKnot n i w (y + m + 1)).2.length := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    first
      | (simp only [twistKnot, List.length_append, List.length_replicate]; omega)
      | (simp [twistKnot]; omega)
  have hft := hm (twistKnot n i w (y + m + 1)) hk1 _ hS hidx
  refine Eq.trans (Finset.sum_congr rfl ?_) hft
  intro T hT
  have hTS := Finset.mem_powerset.mp hT
  have hcT : T.card ≤ m + 1 := by
    have := Finset.card_le_card hTS
    rw [hS] at this
    exact this
  have hrep : 2 * (y + m + 1) = 2 * y + m + 1 + (m + 1) := by omega
  have hA : IsKnotWord (n, flipAt T (List.replicate (2 * y + m + 1 + (m + 1)) (i, true) ++ w)) := by
    have h0 := twist_knot n i w hi hw (y + m + 1)
    unfold twistKnot at h0
    rw [hrep] at h0
    exact knot_of_perm h0 (valid_of_fst (flipAt_fst T _).symm h0.2.1) (perm_flipAt _ _)
  have hB := twist_knot n i w hi hw (y + (m + 1 - T.card))
  have hiso := twist_isotopic n i hi (2 * y + m + 1) (m + 1) T w (by omega) hTS hw.2.1
  have hexp : 2 * y + m + 1 + (m + 1) - 2 * T.card = 2 * (y + (m + 1 - T.card)) := by omega
  rw [hexp] at hiso
  have key := hv _ _ hA hB hiso
  congr 1
  show v (twistKnot n i w (y + (m + 1 - T.card)))
    = v (n, flipAt T (List.replicate (2 * (y + m + 1)) (i, true) ++ w))
  rw [hrep]
  exact key.symm

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro n i w p hi hw hp hper k
  have hk : ∀ k, IsKnotWord (twistKnot n i w k) := fun k => twist_knot n i w hi hw k
  have h0 : twistKnot n i w 0 = (n, w) := by simp [twistKnot]
  rw [← h0]
  refine H _ _ (hk k) (hk 0) ?_
  intro v hv m hm
  have hper' : ∀ y, (fun k => v (twistKnot n i w k)) (y + p)
      = (fun k => v (twistKnot n i w k)) y :=
    fun y => hv _ _ (hk _) (hk _) (hper y)
  have hfd : ∀ y, (fd^[m + 1] (fun k => v (twistKnot n i w k))) y = 0 :=
    fun y => twist_fd n i w hi hw v hv m hm y
  have h1 := periodic_const p hp m _ hper' hfd
  exact fd_const _ h1 k
