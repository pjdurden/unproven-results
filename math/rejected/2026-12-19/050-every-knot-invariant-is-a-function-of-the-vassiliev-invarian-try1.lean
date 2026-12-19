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
/-- The Vassiliev invariants: rational knot invariants of finite type of some order. -/
abbrev VassilievInv : Type :=
  {v : ℕ × BWord → ℚ // IsKnotInvariant v ∧ ∃ m : ℕ, IsFiniteType v m}

/-- Every knot invariant, with values in any type, factors through the values of the
Vassiliev invariants. -/
def Result : Prop :=
  ∀ (α : Type) (f : ℕ × BWord → α),
    (∀ p q, IsKnotWord p → IsKnotWord q → Isotopic p q → f p = f q) →
    ∃ g : (VassilievInv → ℚ) → α, ∀ p, IsKnotWord p → f p = g (fun v => v.1 p)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH α f hf
  classical
  refine ⟨fun x => if h : ∃ p', IsKnotWord p' ∧ (fun v : VassilievInv => v.1 p') = x
      then f h.choose else f (1, []), ?_⟩
  intro p hp
  have hex : ∃ p', IsKnotWord p' ∧
      (fun v : VassilievInv => v.1 p') = (fun v : VassilievInv => v.1 p) := ⟨p, hp, rfl⟩
  show f p = (if h : ∃ p', IsKnotWord p' ∧
      (fun v : VassilievInv => v.1 p') = (fun v : VassilievInv => v.1 p)
      then f h.choose else f (1, []))
  rw [dif_pos hex]
  obtain ⟨hk, heq⟩ := hex.choose_spec
  have hiso : Isotopic hex.choose p := by
    apply hH _ _ hk hp
    intro v hv m hm
    exact congrFun heq ⟨v, hv, m, hm⟩
  exact (hf _ _ hk hp hiso).symm

theorem reverse : Result → Hypothesis := by
  intro hR p q hp hq hall
  obtain ⟨g, hg⟩ := hR (Set (ℕ × BWord)) (fun x => {y | Isotopic x y}) (by
    intro a b _ _ hab
    show {y | Isotopic a y} = {y | Isotopic b y}
    ext y
    constructor
    · intro hy
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hab) hy
    · intro hy
      exact Relation.EqvGen.trans _ _ _ hab hy)
  have h1 : {y | Isotopic p y} = g (fun v : VassilievInv => v.1 p) := hg p hp
  have h2 : {y | Isotopic q y} = g (fun v : VassilievInv => v.1 q) := hg q hq
  have hev : (fun v : VassilievInv => v.1 p) = (fun v : VassilievInv => v.1 q) := by
    funext v
    obtain ⟨v, hv, m, hm⟩ := v
    exact hall v hv m hm
  have key : {y | Isotopic p y} = {y | Isotopic q y} :=
    h1.trans ((congrArg g hev).trans h2.symm)
  have hq' : q ∈ {y | Isotopic q y} := (Relation.EqvGen.refl q : Relation.EqvGen Step q q)
  rw [← key] at hq'
  exact hq'
