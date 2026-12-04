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
/-- The twist family: the closure of `σ_i^(2k+1) · w` on `n` strands. -/
def twist (n i : ℕ) (w : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k + 1) (i, true) ++ w)

/-- Two twist families of knots that are isotopic for infinitely many twist numbers
are isotopic for all twist numbers. -/
def Result : Prop :=
  ∀ (n i n' i' : ℕ) (w w' : BWord),
    (∀ k, IsKnotWord (twist n i w k)) → (∀ k, IsKnotWord (twist n' i' w' k)) →
    {k : ℕ | Isotopic (twist n i w k) (twist n' i' w' k)}.Infinite →
    ∀ k, Isotopic (twist n i w k) (twist n' i' w' k)

-- @@ Proof
def nf : List Bool → ℕ
  | [] => 0
  | true :: l => nf l
  | false :: l => nf l + 1

theorem nf_append (l1 l2 : List Bool) : nf (l1 ++ l2) = nf l1 + nf l2 := by
  induction l1 with
  | nil => simp [nf]
  | cons b l ih => cases b <;> simp [nf, ih] <;> omega

theorem nf_le (l : List Bool) : nf l ≤ l.length := by
  induction l with
  | nil => simp [nf]
  | cons b l ih => cases b <;> simp [nf] <;> omega

theorem nf_range (T : Finset ℕ) (L : ℕ) :
    nf ((List.range L).map (fun j => decide (j ∉ T))) =
      ∑ j ∈ Finset.range L, (if j ∈ T then 1 else 0) := by
  induction L with
  | zero => simp [nf]
  | succ L ih =>
    rw [List.range_succ, List.map_append, nf_append, ih, Finset.sum_range_succ]
    by_cases h : L ∈ T <;> simp [h, nf]

theorem nf_flip (T : Finset ℕ) (L : ℕ) (hT : T ⊆ Finset.range L) :
    nf ((List.range L).map (fun j => decide (j ∉ T))) = T.card := by
  rw [nf_range]
  first
  | (rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT,
      Finset.card_eq_sum_ones])
  | (rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hT, Finset.card_eq_sum_ones])
  | (simp only [Finset.sum_boole, Nat.cast_id]; congr 1; ext j
     simp only [Finset.mem_filter, Finset.mem_range]
     exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.1 (hT h), h⟩⟩)

theorem valid_append {n : ℕ} {l1 l2 : BWord} (h1 : Valid n l1) (h2 : Valid n l2) :
    Valid n (l1 ++ l2) :=
  fun x hx => (List.mem_append.1 hx).elim (h1 x) (h2 x)

theorem valid_single {n i : ℕ} (hi : i + 1 < n) (b : Bool) : Valid n [(i, b)] :=
  fun x hx => by rw [List.mem_singleton.1 hx]; exact hi

theorem valid_rep {n i : ℕ} (hi : i + 1 < n) (r : ℕ) : Valid n (List.replicate r (i, true)) :=
  fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hi

theorem flipAt_fst (T : Finset ℕ) (l : BWord) :
    (flipAt T l).map Prod.fst = l.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j ∈ T <;> simp [flipAt, hj]

theorem flipAt_append (T : Finset ℕ) (l1 l2 : BWord) (h : ∀ j ∈ T, j < l1.length) :
    flipAt T (l1 ++ l2) = flipAt T l1 ++ l2 := by
  first
  | (apply List.ext_getElem
     · simp [flipAt]
     · intro j h1 h2
       by_cases hj : j < l1.length
       · simp [flipAt, List.getElem_append, hj]
       · have hjT : j ∉ T := fun hT => hj (h j hT)
         simp [flipAt, List.getElem_append, hj, hjT])
  | (unfold flipAt
     rw [List.mapIdx_append]
     congr 1
     apply List.ext_getElem (by simp)
     intro j h1 h2
     simp only [List.getElem_mapIdx]
     rw [if_neg]
     intro hj'
     have := h _ hj'
     omega)

theorem flipAt_rep (T : Finset ℕ) (i L : ℕ) :
    flipAt T (List.replicate L (i, true)) =
      ((List.range L).map (fun j => decide (j ∉ T))).map (fun b => (i, b)) := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j ∈ T <;> simp [flipAt, hj]

theorem strandPerm_fst {l1 l2 : BWord} (h : l1.map Prod.fst = l2.map Prod.fst) :
    strandPerm l1 = strandPerm l2 := by
  have key : ∀ l : BWord, strandPerm l =
      ((l.map Prod.fst).map (fun a => Equiv.swap a (a + 1))).prod := by
    intro l; unfold strandPerm; rw [List.map_map]; rfl
  rw [key l1, key l2, h]

theorem valid_fst {n : ℕ} {l1 l2 : BWord} (h : l1.map Prod.fst = l2.map Prod.fst)
    (hv : Valid n l1) : Valid n l2 := by
  intro x hx
  have h1 : x.1 ∈ l1.map Prod.fst := by rw [h]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h1
  rw [← hyx]; exact hv y hy

theorem knot_fst {n : ℕ} {l1 l2 : BWord} (h : l1.map Prod.fst = l2.map Prod.fst)
    (hk : IsKnotWord (n, l1)) : IsKnotWord (n, l2) := by
  refine ⟨hk.1, valid_fst h hk.2.1, fun k hk' => ?_⟩
  obtain ⟨m, hm⟩ := hk.2.2 k hk'
  refine ⟨m, ?_⟩
  rw [← hm]
  show (strandPerm l2 ^ m) 0 = (strandPerm l1 ^ m) 0
  rw [strandPerm_fst h]

theorem iso_C (n i : ℕ) (hi : i + 1 < n) (w : BWord) (hw : Valid n w) (e : List Bool) :
    ∀ (a : BWord) (M : ℕ), Valid n a → nf e ≤ M →
    Isotopic (n, a ++ (e.map (fun b => (i, b)) ++ (List.replicate M (i, true) ++ w)))
      (n, a ++ (List.replicate (M + e.length - 2 * nf e) (i, true) ++ w)) := by
  induction e with
  | nil =>
    intro a M _ _
    simp only [List.map_nil, List.nil_append, List.length_nil, nf, Nat.add_zero,
      Nat.mul_zero, Nat.sub_zero]
    exact Relation.EqvGen.refl _
  | cons x e ih =>
    intro a M ha hM
    have hle := nf_le e
    cases x with
    | true =>
      have hM' : nf e ≤ M := by simpa [nf] using hM
      have key := ih (a ++ [(i, true)]) M (valid_append ha (valid_single hi true)) hM'
      have e1 : a ++ [(i, true)] ++ (e.map (fun b => (i, b)) ++ (List.replicate M (i, true) ++ w))
          = a ++ ((true :: e).map (fun b => (i, b)) ++ (List.replicate M (i, true) ++ w)) := by
        simp
      have e2 : a ++ [(i, true)] ++ (List.replicate (M + e.length - 2 * nf e) (i, true) ++ w)
          = a ++ (List.replicate (M + (true :: e).length - 2 * nf (true :: e)) (i, true) ++ w) := by
        have h3 : M + (true :: e).length - 2 * nf (true :: e)
            = (M + e.length - 2 * nf e) + 1 := by
          simp only [nf, List.length_cons]; omega
        rw [h3]; simp [List.replicate_succ]
      rw [e1, e2] at key
      exact key
    | false =>
      have hM' : nf e + 1 ≤ M := by simpa [nf] using hM
      obtain ⟨r, hr⟩ : ∃ r, M + e.length - 2 * nf e = r + 1 :=
        ⟨M + e.length - 2 * nf e - 1, by omega⟩
      have key := ih (a ++ [(i, false)]) M (valid_append ha (valid_single hi false)) (by omega)
      rw [hr] at key
      have e1 : a ++ [(i, false)] ++ (e.map (fun b => (i, b)) ++ (List.replicate M (i, true) ++ w))
          = a ++ ((false :: e).map (fun b => (i, b)) ++ (List.replicate M (i, true) ++ w)) := by
        simp
      have e2 : a ++ [(i, false)] ++ (List.replicate (r + 1) (i, true) ++ w)
          = a ++ [(i, false), (i, !false)] ++ (List.replicate r (i, true) ++ w) := by
        simp [List.replicate_succ]
      have e3 : M + (false :: e).length - 2 * nf (false :: e) = r := by
        simp only [nf, List.length_cons]; omega
      rw [e1, e2] at key
      rw [e3]
      have hv : Valid n (a ++ (List.replicate r (i, true) ++ w)) :=
        valid_append ha (valid_append (valid_rep hi r) hw)
      exact Relation.EqvGen.trans _ _ _ key
        (Relation.EqvGen.rel _ _ (Step.cancel n i false a _ hv hi))

theorem flip_twist (n i : ℕ) (w : BWord) (hi : i + 1 < n) (hw : Valid n w) (m k : ℕ)
    (T : Finset ℕ) (hT : T ⊆ Finset.range (m + 1)) :
    Isotopic (n, flipAt T (List.replicate (2 * (k + (m + 1)) + 1) (i, true) ++ w))
      (twist n i w (k + (m + 1) - T.card)) := by
  have hTc : T.card ≤ m + 1 := by
    first
    | (have h5 := Finset.card_le_card hT; rwa [Finset.card_range] at h5)
    | (have h5 := Finset.card_le_of_subset hT; rwa [Finset.card_range] at h5)
  have hsplit : List.replicate (2 * (k + (m + 1)) + 1) (i, true)
      = List.replicate (m + 1) (i, true) ++ List.replicate (2 * k + m + 2) (i, true) := by
    rw [← List.replicate_add]; congr 1; omega
  have hlen : ∀ j ∈ T, j < (List.replicate (m + 1) (i, true)).length := by
    intro j hj; rw [List.length_replicate]; exact Finset.mem_range.1 (hT hj)
  rw [hsplit, List.append_assoc, flipAt_append T _ _ hlen, flipAt_rep]
  have hnf : nf ((List.range (m + 1)).map (fun j => decide (j ∉ T))) = T.card :=
    nf_flip T (m + 1) hT
  have hC := iso_C n i hi w hw ((List.range (m + 1)).map (fun j => decide (j ∉ T))) []
    (2 * k + m + 2) (fun x hx => by simp at hx) (by rw [hnf]; omega)
  rw [hnf, List.length_map, List.length_range] at hC
  simp only [List.nil_append] at hC
  rw [show 2 * k + m + 2 + (m + 1) - 2 * T.card = 2 * (k + (m + 1) - T.card) + 1 by omega] at hC
  exact hC

def Dn : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, g => g
  | n + 1, g => fun k => Dn n g (k + 1) - Dn n g k

theorem Dn_succ (n : ℕ) (g : ℕ → ℚ) (k : ℕ) : Dn (n + 1) g k = Dn n g (k + 1) - Dn n g k := rfl

theorem Dn_zero' (g : ℕ → ℚ) (k : ℕ) : Dn 0 g k = g k := rfl

theorem Dn_shift (n : ℕ) : ∀ (g : ℕ → ℚ) (k : ℕ),
    Dn n (fun j => g (j + 1) - g j) k = Dn (n + 1) g k := by
  induction n with
  | zero => intro g k; rfl
  | succ n ih =>
    intro g k
    rw [Dn_succ n (fun j => g (j + 1) - g j) k, ih g (k + 1), ih g k, Dn_succ (n + 1) g k]

theorem sum_powerset_eq_Dn (g : ℕ → ℚ) (S : Finset ℕ) : ∀ k : ℕ,
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * g (k + S.card - T.card) = Dn S.card g k := by
  induction S using Finset.induction_on with
  | empty => intro k; simp [Dn_zero']
  | @insert a s ha ih =>
    intro k
    have hc : (insert a s).card = s.card + 1 := by
      first
      | rw [Finset.card_insert_eq_ite, if_neg ha]
      | exact Finset.card_insert_of_not_mem ha
      | exact Finset.card_insert_of_notMem ha
    have hA : ∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card * g (k + (s.card + 1) - t.card)
        = ∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card * g (k + 1 + s.card - t.card) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [show k + (s.card + 1) - t.card = k + 1 + s.card - t.card by omega]
    have hB : ∑ t ∈ s.powerset,
          (-1 : ℚ) ^ (insert a t).card * g (k + (s.card + 1) - (insert a t).card)
        = -∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card * g (k + s.card - t.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
      have hct : (insert a t).card = t.card + 1 := by
        first
        | rw [Finset.card_insert_eq_ite, if_neg hat]
        | exact Finset.card_insert_of_not_mem hat
        | exact Finset.card_insert_of_notMem hat
      rw [hct, show k + (s.card + 1) - (t.card + 1) = k + s.card - t.card by omega, pow_succ]
      ring
    rw [Finset.sum_powerset_insert ha, hc, Dn_succ s.card g k, ← ih (k + 1), ← ih k, hA, hB]
    ring

theorem grow (g : ℕ → ℚ) (ε : ℚ) (hε : 0 < ε) (N : ℕ)
    (h : ∀ k, N ≤ k → ε ≤ g (k + 1) - g k) : ∃ N', ∀ k, N' ≤ k → ε ≤ g k := by
  have hlin : ∀ t : ℕ, g N + t * ε ≤ g (N + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have h1 := h (N + t) (by omega)
      have e : N + (t + 1) = N + t + 1 := by omega
      rw [e]; push_cast; linarith
  obtain ⟨n0, hn0⟩ := Archimedean.arch (ε - g N) hε
  rw [nsmul_eq_mul] at hn0
  refine ⟨N + n0, fun k hk => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = N + t := ⟨k - N, by omega⟩
  have h2 := hlin t
  have ht : (n0 : ℚ) ≤ t := by exact_mod_cast (show n0 ≤ t by omega)
  have h3 : (n0 : ℚ) * ε ≤ t * ε := mul_le_mul_of_nonneg_right ht hε.le
  linarith

theorem tri (n : ℕ) : ∀ g : ℕ → ℚ, (∀ k, Dn n g k = 0) →
    (∀ k, g k = 0) ∨ (∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ k, N ≤ k → ε ≤ g k) ∨
      (∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ k, N ≤ k → g k ≤ -ε) := by
  induction n with
  | zero => intro g h; exact Or.inl h
  | succ n ih =>
    intro g h
    have h' : ∀ k, Dn n (fun j => g (j + 1) - g j) k = 0 :=
      fun k => (Dn_shift n g k).trans (h k)
    rcases ih _ h' with h0 | ⟨ε, hε, N, hN⟩ | ⟨ε, hε, N, hN⟩
    · have hconst : ∀ k, g k = g 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          have h4 : g (k + 1) - g k = 0 := h0 k
          linarith
      rcases lt_trichotomy (g 0) 0 with hl | he | hg
      · exact Or.inr (Or.inr ⟨-g 0, by linarith, 0, fun k _ => by rw [hconst k]; linarith⟩)
      · exact Or.inl (fun k => by rw [hconst k, he])
      · exact Or.inr (Or.inl ⟨g 0, hg, 0, fun k _ => by rw [hconst k]⟩)
    · obtain ⟨N', hN'⟩ := grow g ε hε N (fun k hk => hN k hk)
      exact Or.inr (Or.inl ⟨ε, hε, N', hN'⟩)
    · obtain ⟨N', hN'⟩ := grow (fun j => -g j) ε hε N (fun k hk => by
        have h1 : g (k + 1) - g k ≤ -ε := hN k hk
        show ε ≤ -g (k + 1) - -g k
        linarith)
      refine Or.inr (Or.inr ⟨ε, hε, N', fun k hk => ?_⟩)
      have h2 : ε ≤ -g k := hN' k hk
      linarith

theorem zero_of_inf (n : ℕ) (g : ℕ → ℚ) (h : ∀ k, Dn n g k = 0)
    (hinf : {k | g k = 0}.Infinite) : ∀ k, g k = 0 := by
  rcases tri n g h with h0 | ⟨ε, hε, N, hN⟩ | ⟨ε, hε, N, hN⟩
  · exact h0
  · exfalso
    apply hinf
    apply (Set.finite_lt_nat N).subset
    intro k hk
    simp only [Set.mem_setOf_eq] at hk ⊢
    by_contra hc
    have := hN k (by omega)
    linarith
  · exfalso
    apply hinf
    apply (Set.finite_lt_nat N).subset
    intro k hk
    simp only [Set.mem_setOf_eq] at hk ⊢
    by_contra hc
    have := hN k (by omega)
    linarith

theorem family_sum (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (m : ℕ)
    (hfin : IsFiniteType v m) (n i : ℕ) (w : BWord)
    (hK : ∀ k, IsKnotWord (twist n i w k)) (j : ℕ) :
    ∑ T ∈ (Finset.range (m + 1)).powerset,
      (-1 : ℚ) ^ T.card * v (twist n i w (j + (m + 1) - T.card)) = 0 := by
  have hK0 : Valid n (List.replicate (2 * 0 + 1) (i, true) ++ w) := (hK 0).2.1
  have hi : i + 1 < n := hK0 (i, true) (by simp)
  have hw : Valid n w := fun x hx => hK0 x (List.mem_append.2 (Or.inr hx))
  have hpos : ∀ x ∈ Finset.range (m + 1), x < (twist n i w (j + (m + 1))).2.length := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    show x < (List.replicate (2 * (j + (m + 1)) + 1) (i, true) ++ w).length
    rw [List.length_append, List.length_replicate]
    omega
  have h0 := hfin (twist n i w (j + (m + 1))) (hK _) (Finset.range (m + 1))
    (Finset.card_range _) hpos
  refine Eq.trans (Finset.sum_congr rfl (fun T hT => ?_)) h0
  have hT' : T ⊆ Finset.range (m + 1) := Finset.mem_powerset.1 hT
  have hflipK : IsKnotWord
      (n, flipAt T (List.replicate (2 * (j + (m + 1)) + 1) (i, true) ++ w)) :=
    knot_fst (flipAt_fst T (List.replicate (2 * (j + (m + 1)) + 1) (i, true) ++ w)).symm
      (hK (j + (m + 1)))
  congr 1
  exact (hv _ _ hflipK (hK (j + (m + 1) - T.card)) (flip_twist n i w hi hw m j T hT')).symm

theorem main : Hypothesis → Result := by
  intro H n i n' i' w w' hK hK' hinf k
  refine H _ _ (hK k) (hK' k) ?_
  intro v hv m hfin
  have hD : ∀ j, Dn (m + 1) (fun j => v (twist n i w j) - v (twist n' i' w' j)) j = 0 := by
    intro j
    have e := sum_powerset_eq_Dn (fun j => v (twist n i w j) - v (twist n' i' w' j))
      (Finset.range (m + 1)) j
    rw [Finset.card_range] at e
    rw [← e]
    simp only [mul_sub, Finset.sum_sub_distrib, family_sum v hv m hfin n i w hK j,
      family_sum v hv m hfin n' i' w' hK' j, sub_zero]
  have hz : {j | (fun j => v (twist n i w j) - v (twist n' i' w' j)) j = 0}.Infinite := by
    refine Set.Infinite.mono ?_ hinf
    intro j hj
    simp only [Set.mem_setOf_eq] at hj ⊢
    rw [hv _ _ (hK j) (hK' j) hj, sub_self]
  have key : v (twist n i w k) - v (twist n' i' w' k) = 0 := zero_of_inf (m + 1) _ hD hz k
  linarith
