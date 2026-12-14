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
/-- `p` is `n`-close to `q`: some braid word for the knot `p` has `n+1` crossings such that
changing any nonempty selection of them yields a braid whose closure is isotopic to `q`. -/
def CrossClose (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
    ∃ S : Finset ℕ, S.card = n + 1 ∧ (∀ j ∈ S, j < p'.2.length) ∧
      ∀ T ⊆ S, T.Nonempty → Isotopic (p'.1, flipAt T p'.2) q

/-- Knots that are `n`-close for every `n` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n : ℕ, CrossClose n p q) → Isotopic p q

-- @@ Proof
theorem map_fst_flipAt (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j ∈ T <;> simp [flipAt, hj]

theorem strandPerm_eq (w : BWord) :
    strandPerm w = ((w.map Prod.fst).map fun a => Equiv.swap a (a + 1)).prod := by
  unfold strandPerm
  rw [List.map_map]
  rfl

theorem strandPerm_flipAt (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  rw [strandPerm_eq, strandPerm_eq, map_fst_flipAt]

theorem flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    simp [flipAt]

theorem flip_knot (p : ℕ × BWord) (T : Finset ℕ) (hp : IsKnotWord p) :
    IsKnotWord (p.1, flipAt T p.2) := by
  unfold IsKnotWord at hp ⊢
  obtain ⟨h1, hv, hk⟩ := hp
  unfold Valid at hv
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ flipAt T p.2, x.1 + 1 < p.1
    intro x hx
    have hx' : x.1 ∈ (flipAt T p.2).map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [map_fst_flipAt] at hx'
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hx'
    rw [← hyx]
    exact hv y hy
  · show ∀ k < p.1, ∃ m : ℕ, ((strandPerm (flipAt T p.2)) ^ m) 0 = k
    intro k hk'
    rw [strandPerm_flipAt]
    exact hk k hk'

theorem alt_sum (S : Finset ℕ) (h : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card = 0 := by
  obtain ⟨c, hc⟩ := h
  have hnot : c ∉ S.erase c := by simp
  rw [← Finset.insert_erase hc, Finset.sum_powerset_insert hnot, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro T hT
  have hcT : c ∉ T := fun h' => hnot (Finset.mem_powerset.1 hT h')
  have hcard : (insert c T).card = T.card + 1 := by simp [hcT]
  rw [hcard]
  ring

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro p q hp hq hc
  apply H p q hp hq
  intro v hv m hm
  obtain ⟨p', hp', hpp', S, hS, hSl, hT⟩ := hc m
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hS]
    exact Nat.succ_pos m
  have hvq : ∀ T ∈ S.powerset, T ≠ ∅ → v (p'.1, flipAt T p'.2) = v q := by
    intro T hTm hTne
    exact hv _ _ (flip_knot p' T hp') hq
      (hT T (Finset.mem_powerset.1 hTm) (Finset.nonempty_iff_ne_empty.2 hTne))
  have h0 := hm p' hp' S hS hSl
  have hsplit : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (p'.1, flipAt T p'.2) =
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v q +
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * (v (p'.1, flipAt T p'.2) - v q) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    ring
  have h1 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v q = 0 := by
    rw [← Finset.sum_mul, alt_sum S hne, zero_mul]
  have h2 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * (v (p'.1, flipAt T p'.2) - v q) =
      (-1 : ℚ) ^ (∅ : Finset ℕ).card * (v (p'.1, flipAt ∅ p'.2) - v q) := by
    refine Finset.sum_eq_single ∅ ?_ ?_
    · intro T hTm hTne
      rw [hvq T hTm hTne, sub_self, mul_zero]
    · intro h
      exact absurd (Finset.empty_mem_powerset S) h
  rw [hsplit, h1, h2, flipAt_empty] at h0
  have h3 : v p' = v q := by
    simp at h0
    linarith
  rw [hv p p' hp hp' hpp', h3]
