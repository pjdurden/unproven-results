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
def Result : Prop :=
  ∃ f : ℕ → (ℕ × BWord → ℚ),
    (∀ k, IsKnotInvariant (f k) ∧ ∃ m, IsFiniteType (f k) m) ∧
    ∀ p q, IsKnotWord p → IsKnotWord q → (∀ k, f k p = f k q) → Isotopic p q

-- @@ Proof
theorem zero_inv : IsKnotInvariant (fun _ => (0 : ℚ)) := fun _ _ _ _ _ => rfl

theorem zero_ft : IsFiniteType (fun _ => (0 : ℚ)) 0 := by
  intro p _ S _ _
  simp

open Classical in
def sep (d : (ℕ × BWord) × (ℕ × BWord)) : ℕ × BWord → ℚ :=
  if h : ∃ v : ℕ × BWord → ℚ, (IsKnotInvariant v ∧ ∃ m, IsFiniteType v m) ∧ v d.1 ≠ v d.2
  then Classical.choose h else fun _ => 0

theorem sep_good (d : (ℕ × BWord) × (ℕ × BWord)) :
    IsKnotInvariant (sep d) ∧ ∃ m, IsFiniteType (sep d) m := by
  by_cases h : ∃ v : ℕ × BWord → ℚ,
      (IsKnotInvariant v ∧ ∃ m, IsFiniteType v m) ∧ v d.1 ≠ v d.2
  · unfold sep
    rw [dif_pos h]
    exact (Classical.choose_spec h).1
  · unfold sep
    rw [dif_neg h]
    exact ⟨zero_inv, 0, zero_ft⟩

theorem sep_sep (d : (ℕ × BWord) × (ℕ × BWord))
    (h : ∃ v : ℕ × BWord → ℚ,
      (IsKnotInvariant v ∧ ∃ m, IsFiniteType v m) ∧ v d.1 ≠ v d.2) :
    sep d d.1 ≠ sep d d.2 := by
  unfold sep
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

theorem main : Hypothesis → Result := by
  intro H
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℕ × BWord) × (ℕ × BWord))
  refine ⟨fun k => sep (e k), fun k => sep_good (e k), ?_⟩
  intro p q hp hq hall
  by_contra hni
  obtain ⟨k, hk⟩ := he (p, q)
  have hex : ∃ v : ℕ × BWord → ℚ,
      (IsKnotInvariant v ∧ ∃ m, IsFiniteType v m) ∧ v (p, q).1 ≠ v (p, q).2 := by
    by_contra hno
    apply hni
    apply H p q hp hq
    intro v hv m hm
    by_contra hne
    exact hno ⟨v, ⟨hv, m, hm⟩, hne⟩
  have h2 : sep (e k) p = sep (e k) q := hall k
  rw [hk] at h2
  exact sep_sep (p, q) hex h2

theorem reverse : Result → Hypothesis := by
  rintro ⟨f, hf, hsep⟩ p q hp hq hall
  exact hsep p q hp hq fun k =>
    hall (f k) (hf k).1 (hf k).2.choose (hf k).2.choose_spec
