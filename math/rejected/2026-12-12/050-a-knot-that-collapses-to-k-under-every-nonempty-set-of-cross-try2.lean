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
/-- For every `n`, the knot `p` has a diagram `p'` with `n` marked crossings such that
changing any nonempty subset of them yields a knot isotopic to `q`; then `p` is
isotopic to `q`. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n : ℕ, ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
      ∃ S : Finset ℕ, S.card = n ∧ (∀ j ∈ S, j < p'.2.length) ∧
        ∀ T ⊆ S, T.Nonempty → Isotopic (p'.1, flipAt T p'.2) q) →
    Isotopic p q

-- @@ Proof
lemma flip_fst (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem (by simp [flipAt])
  intro i h1 h2
  first
    | (simp only [flipAt, List.getElem_map, List.getElem_mapIdx]; split_ifs <;> rfl)
    | (simp [flipAt]; split_ifs <;> simp)
    | simp [flipAt]
    | (simp [flipAt]; split_ifs <;> rfl)

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem (by simp [flipAt])
  intro i h1 h2
  simp [flipAt, List.getElem_mapIdx]

lemma strandPerm_eq (w : BWord) :
    strandPerm w = ((w.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
  rw [strandPerm, List.map_map]
  rfl

lemma strandPerm_flip (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  rw [strandPerm_eq, strandPerm_eq, flip_fst]

lemma valid_flip (n : ℕ) (T : Finset ℕ) (w : BWord) (hv : Valid n w) :
    Valid n (flipAt T w) := by
  intro x hx
  have h : x.1 ∈ w.map Prod.fst := by
    rw [← flip_fst T]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
  rw [← hyx]
  exact hv y hy

lemma knot_flip (T : Finset ℕ) (p : ℕ × BWord) (h : IsKnotWord p) :
    IsKnotWord (p.1, flipAt T p.2) := by
  refine ⟨h.1, valid_flip p.1 T p.2 h.2.1, ?_⟩
  intro k hk
  obtain ⟨m, hm⟩ := h.2.2 k hk
  refine ⟨m, ?_⟩
  show (strandPerm (flipAt T p.2) ^ m) 0 = k
  rw [strandPerm_flip]
  exact hm

lemma alt_sum_zero (S : Finset ℕ) (h : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card = 0 := by
  obtain ⟨a, ha⟩ := h
  have hna : a ∉ S.erase a := by simp
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert hna, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have hat : a ∉ t := fun h' => hna (Finset.mem_powerset.1 ht h')
  have hc : (insert a t).card = t.card + 1 := by
    first
      | exact Finset.card_insert_of_not_mem hat
      | exact Finset.card_insert_of_notMem hat
      | simp [hat]
  rw [hc, pow_succ]
  ring

lemma key (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (m : ℕ) (hm : IsFiniteType v m)
    (p q : ℕ × BWord) (hp : IsKnotWord p) (hq : IsKnotWord q)
    (S : Finset ℕ) (hS : S.card = m + 1) (hlt : ∀ j ∈ S, j < p.2.length)
    (hfl : ∀ T ⊆ S, T.Nonempty → Isotopic (p.1, flipAt T p.2) q) : v p = v q := by
  have hsum := hm p hp S hS hlt
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have h1 : (-1 : ℚ) ^ (∅ : Finset ℕ).card * v (p.1, flipAt ∅ p.2)
      + ∑ T ∈ S.powerset.erase ∅, (-1 : ℚ) ^ T.card * v (p.1, flipAt T p.2)
      = ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (p.1, flipAt T p.2) :=
    Finset.add_sum_erase S.powerset (fun T => (-1 : ℚ) ^ T.card * v (p.1, flipAt T p.2))
      (Finset.empty_mem_powerset S)
  have h2 : (-1 : ℚ) ^ (∅ : Finset ℕ).card + ∑ T ∈ S.powerset.erase ∅, (-1 : ℚ) ^ T.card
      = ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card :=
    Finset.add_sum_erase S.powerset (fun T => (-1 : ℚ) ^ T.card)
      (Finset.empty_mem_powerset S)
  have h3 : ∑ T ∈ S.powerset.erase ∅, (-1 : ℚ) ^ T.card * v (p.1, flipAt T p.2)
      = (∑ T ∈ S.powerset.erase ∅, (-1 : ℚ) ^ T.card) * v q := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨hT0, hTS⟩ := Finset.mem_erase.1 hT
    rw [hv _ _ (knot_flip T p hp) hq
      (hfl T (Finset.mem_powerset.1 hTS) (Finset.nonempty_iff_ne_empty.2 hT0))]
  have h0 : v (p.1, flipAt ∅ p.2) = v p := by rw [flipAt_empty]
  rw [alt_sum_zero S hne] at h2
  rw [hsum, h3, h0] at h1
  simp only [Finset.card_empty, pow_zero, one_mul] at h1 h2
  have hY : ∑ T ∈ S.powerset.erase ∅, (-1 : ℚ) ^ T.card = -1 := by linarith
  rw [hY] at h1
  linarith

theorem main : Hypothesis → Result := by
  intro H p q hp hq hcond
  apply H p q hp hq
  intro v hv m hm
  obtain ⟨p', hp', hpp', S, hS, hlt, hfl⟩ := hcond (m + 1)
  rw [hv p p' hp hp' hpp']
  exact key v hv m hm p' q hp' hq S hS hlt hfl
