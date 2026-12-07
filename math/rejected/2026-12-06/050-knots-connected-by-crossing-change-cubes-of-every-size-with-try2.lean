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
/-- The crossings `S` of the knot diagram `r` form a "resolution cube" between `p` and `q`:
every resolution of `S` is a diagram of `p` or of `q`, the ones in `A` give `q`, and the
signed count of `A` is nonzero. -/
def ResolvesBetween (p q r : ℕ × BWord) (S : Finset ℕ) (A : Finset (Finset ℕ)) : Prop :=
  IsKnotWord r ∧ (∀ j ∈ S, j < r.2.length) ∧ A ⊆ S.powerset ∧
  (∀ T ∈ S.powerset, T ∈ A → Isotopic (r.1, flipAt T r.2) q) ∧
  (∀ T ∈ S.powerset, T ∉ A → Isotopic (r.1, flipAt T r.2) p) ∧
  (∑ T ∈ A, (-1 : ℚ) ^ T.card) ≠ 0

/-- Two knots joined by resolution cubes of every dimension are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ m : ℕ, ∃ (r : ℕ × BWord) (S : Finset ℕ) (A : Finset (Finset ℕ)),
      S.card = m + 1 ∧ ResolvesBetween p q r S A) →
    Isotopic p q

-- @@ Proof
lemma map_fst_flipAt (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro k h1 h2
    by_cases hk : k ∈ T <;> simp [flipAt, hk]

lemma strandPerm_flipAt (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  have h : ∀ l : BWord, l.map (fun x => Equiv.swap x.1 (x.1 + 1)) =
      (l.map Prod.fst).map (fun i => Equiv.swap i (i + 1)) := by
    intro l
    rw [List.map_map]
    rfl
  unfold strandPerm
  rw [h (flipAt T w), h w, map_fst_flipAt]

lemma valid_flipAt {n : ℕ} (T : Finset ℕ) {w : BWord} (h : Valid n w) :
    Valid n (flipAt T w) := by
  intro x hx
  have hm : x.1 ∈ w.map Prod.fst := by
    rw [← map_fst_flipAt T w]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hm
  rw [← hyx]
  exact h y hy

lemma isKnotWord_flipAt (T : Finset ℕ) {r : ℕ × BWord} (h : IsKnotWord r) :
    IsKnotWord (r.1, flipAt T r.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, valid_flipAt T h2, ?_⟩
  intro k hk
  show ∃ m : ℕ, ((strandPerm (flipAt T r.2)) ^ m) 0 = k
  rw [strandPerm_flipAt]
  exact h3 k hk

lemma sum_powerset_sign (S : Finset ℕ) (hS : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card = 0 := by
  obtain ⟨a, ha⟩ := hS
  have hna : a ∉ S.erase a := fun h => (Finset.mem_erase.1 h).1 rfl
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert hna, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have hat : a ∉ t := fun h => hna (Finset.mem_powerset.1 ht h)
  rw [Finset.card_insert_eq_ite, if_neg hat, pow_succ]
  ring

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro p q hp hq hres
  apply H p q hp hq
  intro v hv m hm
  obtain ⟨r, S, A, hcard, hR⟩ := hres m
  unfold ResolvesBetween at hR
  obtain ⟨hr, hlen, hA, hAq, hAp, hsign⟩ := hR
  have hsum := hm r hr S hcard hlen
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact Nat.succ_pos m)
  have key : ∀ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (r.1, flipAt T r.2) =
      (-1 : ℚ) ^ T.card * v p +
        (if T ∈ A then (-1 : ℚ) ^ T.card * (v q - v p) else 0) := by
    intro T hT
    have hk := isKnotWord_flipAt T hr
    by_cases hTA : T ∈ A
    · rw [if_pos hTA, hv _ _ hk hq (hAq T hT hTA)]
      ring
    · rw [if_neg hTA, hv _ _ hk hp (hAp T hT hTA)]
      ring
  have h1 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v p = 0 := by
    rw [← Finset.sum_mul, sum_powerset_sign S hne, zero_mul]
  have h2 : ∑ T ∈ S.powerset,
      (if T ∈ A then (-1 : ℚ) ^ T.card * (v q - v p) else 0)
      = (∑ T ∈ A, (-1 : ℚ) ^ T.card) * (v q - v p) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA, Finset.sum_mul]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, h1, h2, zero_add] at hsum
  have h3 := (mul_eq_zero.1 hsum).resolve_left hsign
  linarith
