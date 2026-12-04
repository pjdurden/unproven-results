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
/-- `k` full twists `σ_i^{2k}` on strands `i, i+1`. -/
def twist (i k : ℕ) : BWord := List.replicate (2 * k) (i, true)

/-- If adding full twists between two adjacent strands of a knot is periodic up to
isotopy, then the twists never change the knot type. -/
def Result : Prop :=
  ∀ (n i : ℕ) (u : BWord) (p : ℕ), IsKnotWord (n, u) → i + 1 < n → 0 < p →
    (∀ k, Isotopic (n, twist i k ++ u) (n, twist i (k + p) ++ u)) →
    ∀ k, Isotopic (n, u) (n, twist i k ++ u)

-- @@ Proof
def tcount : List Bool → ℕ
  | [] => 0
  | b :: L => (if b then 1 else 0) + tcount L

lemma tcount_append (L M : List Bool) : tcount (L ++ M) = tcount L + tcount M := by
  induction L with
  | nil => simp [tcount]
  | cons b L ih => simp [tcount, ih, Nat.add_assoc]

lemma tcount_map_range (T : Finset ℕ) : ∀ r : ℕ,
    tcount ((List.range r).map (fun j => decide (j ∈ T))) =
      ∑ j ∈ Finset.range r, if j ∈ T then 1 else 0
  | 0 => by simp [tcount]
  | r + 1 => by
      rw [List.range_succ, List.map_append, tcount_append, tcount_map_range T r,
        Finset.sum_range_succ]
      simp [tcount]

lemma tcount_card (r : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range r) :
    tcount ((List.range r).map (fun j => decide (j ∈ T))) = T.card := by
  rw [tcount_map_range]
  have h1 : (Finset.range r).filter (fun j => j ∈ T) = T := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by simpa using hT h, h⟩
  have h2 : (Finset.range r ∩ T) = T := Finset.inter_eq_right.2 hT
  first
    | (rw [Finset.sum_ite_mem, h2]; simp)
    | (rw [← Finset.sum_filter, h1]; simp)
    | (simp [h1, h2])

lemma strandPerm_fst (w : BWord) :
    strandPerm w = ((w.map Prod.fst).map fun a => Equiv.swap a (a + 1)).prod := by
  unfold strandPerm
  rw [List.map_map]
  rfl

lemma knot_of_fst (n i j : ℕ) (u w : BWord) (hu : IsKnotWord (n, u)) (hi : i + 1 < n)
    (hw : w.map Prod.fst = List.replicate (2 * j) i ++ u.map Prod.fst) :
    IsKnotWord (n, w) := by
  have hp : strandPerm w = strandPerm u := by
    rw [strandPerm_fst w, strandPerm_fst u, hw, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, pow_mul]
    simp [pow_two, Equiv.swap_mul_self]
  refine ⟨hu.1, ?_, ?_⟩
  · show Valid n w
    intro x hx
    have hx' : x.1 ∈ w.map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [hw] at hx'
    rcases List.mem_append.1 hx' with h | h
    · rw [List.eq_of_mem_replicate h]; exact hi
    · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
      rw [← hyx]; exact hu.2.1 y hy
  · show ∀ k < n, ∃ m : ℕ, ((strandPerm w) ^ m) 0 = k
    rw [hp]
    exact hu.2.2

lemma flipAt_fst (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases h : j ∈ T <;> simp [flipAt, h]

lemma W_fst (i r k : ℕ) (u : BWord) :
    (List.replicate r (i, false) ++ (List.replicate (r + 2 * k) (i, true) ++ u)).map Prod.fst
      = List.replicate (2 * (r + k)) i ++ u.map Prod.fst := by
  simp only [List.map_append, List.map_replicate, ← List.append_assoc,
    List.replicate_append_replicate]
  congr 2
  omega

lemma valid_mid {n : ℕ} {A X B : BWord} (hX : ∀ x ∈ X, x.1 + 1 < n)
    (h : Valid n (A ++ B)) : Valid n (A ++ X ++ B) := by
  intro x hx
  rcases List.mem_append.1 hx with h1 | h1
  · rcases List.mem_append.1 h1 with h2 | h2
    · exact h x (List.mem_append.2 (Or.inl h2))
    · exact hX x h2
  · exact h x (List.mem_append.2 (Or.inr h1))

lemma red (n i : ℕ) (hi : i + 1 < n) (B : BWord) (c : ℕ) :
    ∀ (L : List Bool) (A : BWord), Valid n (A ++ B) → L.length ≤ c →
      Isotopic (n, A ++ (L.map (fun x => (i, x)) ++ (List.replicate c (i, true) ++ B)))
        (n, A ++ (List.replicate (c + 2 * tcount L - L.length) (i, true) ++ B))
  | [], A, hv, hL => by
      have e : c + 2 * tcount [] - ([] : List Bool).length = c := by simp [tcount]
      rw [e]
      simp only [List.map_nil, List.nil_append]
      exact Relation.EqvGen.refl _
  | b :: L, A, hv, hL => by
      have hL' : L.length + 1 ≤ c := by simpa using hL
      have hv' : Valid n (A ++ [(i, b)] ++ B) :=
        valid_mid (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hi) hv
      have ih := red n i hi B c L (A ++ [(i, b)]) hv' (by omega)
      have e1 : A ++ ((b :: L).map (fun x => (i, x)) ++ (List.replicate c (i, true) ++ B))
          = A ++ [(i, b)] ++ (L.map (fun x => (i, x)) ++ (List.replicate c (i, true) ++ B)) := by
        simp
      rw [e1]
      refine Relation.EqvGen.trans _ _ _ ih ?_
      cases b with
      | true =>
        have h3 : c + 2 * tcount (true :: L) - (true :: L).length
            = (c + 2 * tcount L - L.length) + 1 := by
          (simp [tcount]) <;> omega
        rw [h3]
        have e2 : A ++ [(i, true)] ++ (List.replicate (c + 2 * tcount L - L.length) (i, true) ++ B)
            = A ++ (List.replicate (c + 2 * tcount L - L.length + 1) (i, true) ++ B) := by
          simp [List.replicate_succ]
        rw [e2]
        exact Relation.EqvGen.refl _
      | false =>
        obtain ⟨d, hd⟩ : ∃ d, c + 2 * tcount L - L.length = d + 1 :=
          ⟨c + 2 * tcount L - L.length - 1, by omega⟩
        have e3 : c + 2 * tcount (false :: L) - (false :: L).length = d := by
          (simp [tcount]) <;> omega
        rw [hd, e3]
        have e4 : A ++ [(i, false)] ++ (List.replicate (d + 1) (i, true) ++ B)
            = A ++ [(i, false), (i, !false)] ++ (List.replicate d (i, true) ++ B) := by
          simp [List.replicate_succ]
        rw [e4]
        have hvd : Valid n (A ++ (List.replicate d (i, true) ++ B)) := by
          rw [← List.append_assoc]
          exact valid_mid (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hi) hv
        exact Relation.EqvGen.rel _ _ (Step.cancel n i false A _ hvd hi)

lemma flip_eq (i r : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range r) (X : BWord) :
    flipAt T (List.replicate r (i, false) ++ X)
      = ((List.range r).map (fun j => decide (j ∈ T))).map (fun x => (i, x)) ++ X := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j < r
    · by_cases hjT : j ∈ T <;> simp [flipAt, List.getElem_append, hj, hjT]
    · have hjT : j ∉ T := fun h => hj (by simpa using hT h)
      simp [flipAt, List.getElem_append, hj, hjT]

lemma flip_iso (n i : ℕ) (hi : i + 1 < n) (u : BWord) (hu : Valid n u) (r k : ℕ)
    (T : Finset ℕ) (hT : T ⊆ Finset.range r) :
    Isotopic (n, flipAt T (List.replicate r (i, false) ++ (List.replicate (r + 2 * k) (i, true) ++ u)))
      (n, twist i (k + T.card) ++ u) := by
  rw [flip_eq i r T hT]
  have h := red n i hi u (r + 2 * k) ((List.range r).map (fun j => decide (j ∈ T))) []
    (by simpa using hu) (by simp)
  have hc := tcount_card r T hT
  have e : r + 2 * k + 2 * tcount ((List.range r).map (fun j => decide (j ∈ T)))
      - ((List.range r).map (fun j => decide (j ∈ T))).length = 2 * (k + T.card) := by
    rw [hc, List.length_map, List.length_range]; omega
  rw [e] at h
  simp only [List.nil_append] at h
  exact h

lemma range_succ_insert (r : ℕ) : Finset.range (r + 1) = insert r (Finset.range r) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert]
  constructor <;> intro h <;> omega

lemma rec_sum (f : ℕ → ℚ) (r k : ℕ) :
    ∑ T ∈ (Finset.range (r + 1)).powerset, (-1 : ℚ) ^ T.card * f (k + T.card) =
      -∑ T ∈ (Finset.range r).powerset,
        (-1 : ℚ) ^ T.card * (f (k + T.card + 1) - f (k + T.card)) := by
  have hr : r ∉ Finset.range r := by simp
  rw [range_succ_insert, Finset.sum_powerset_insert hr, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hrT : r ∉ T := fun h => by simpa using Finset.mem_powerset.1 hT h
  have hc : (insert r T).card = T.card + 1 := by
    first
      | exact Finset.card_insert_of_notMem hrT
      | exact Finset.card_insert_of_not_mem hrT
      | (rw [Finset.card_insert_eq_ite]; simp [hrT])
  have e : k + (T.card + 1) = k + T.card + 1 := by omega
  rw [hc, e]
  ring

lemma periodic_const : ∀ (r : ℕ) (f : ℕ → ℚ) (p : ℕ), 0 < p → (∀ k, f (k + p) = f k) →
    (∀ k, ∑ T ∈ (Finset.range (r + 1)).powerset, (-1 : ℚ) ^ T.card * f (k + T.card) = 0) →
    ∀ k, f (k + 1) = f k
  | 0, f, p, hp, hper, hs, k => by
      have h := hs k
      rw [rec_sum] at h
      simp at h
      linarith
  | r + 1, f, p, hp, hper, hs, k => by
      have hgc : ∀ j, f (j + 1 + 1) - f (j + 1) = f (j + 1) - f j := by
        have := periodic_const r (fun j => f (j + 1) - f j) p hp
          (fun j => by
            show f (j + p + 1) - f (j + p) = f (j + 1) - f j
            rw [show j + p + 1 = (j + 1) + p by omega, hper, hper])
          (fun j => by
            have h := hs j
            rw [rec_sum] at h
            have h' : ∑ T ∈ (Finset.range (r + 1)).powerset,
                (-1 : ℚ) ^ T.card * (f (j + T.card + 1) - f (j + T.card)) = 0 := by linarith
            exact h')
        intro j; exact this j
      have hconst : ∀ j, f (j + 1) - f j = f 1 - f 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [hgc j, ih]
      have hlin : ∀ j : ℕ, f j = f 0 + (j : ℚ) * (f 1 - f 0) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have := hconst j
          push_cast
          linear_combination ih + this
      have h1 := hper 0
      rw [zero_add, hlin p] at h1
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      have hd : f 1 - f 0 = 0 := by
        have : (p : ℚ) * (f 1 - f 0) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hp'
        · exact h
      have := hconst k
      linarith

theorem main : Hypothesis → Result := by
  intro H n i u p hu hi hp hper k
  have hK : ∀ j, IsKnotWord (n, twist i j ++ u) :=
    fun j => knot_of_fst n i j u _ hu hi (by simp [twist])
  refine H (n, u) (n, twist i k ++ u) hu (hK k) ?_
  intro v hv m hm
  have hfper : ∀ j, v (n, twist i (j + p) ++ u) = v (n, twist i j ++ u) :=
    fun j => (hv _ _ (hK j) (hK (j + p)) (hper j)).symm
  have hs : ∀ j, ∑ T ∈ (Finset.range (m + 1)).powerset,
      (-1 : ℚ) ^ T.card * v (n, twist i (j + T.card) ++ u) = 0 := by
    intro j
    have hWk : IsKnotWord (n, List.replicate (m + 1) (i, false) ++
        (List.replicate (m + 1 + 2 * j) (i, true) ++ u)) :=
      knot_of_fst n i (m + 1 + j) u _ hu hi (W_fst i (m + 1) j u)
    have h := hm (n, List.replicate (m + 1) (i, false) ++
        (List.replicate (m + 1 + 2 * j) (i, true) ++ u)) hWk (Finset.range (m + 1))
      (Finset.card_range _) (fun x hx => by simp only [Finset.mem_range] at hx; simp; omega)
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro T hT
    have hTs : T ⊆ Finset.range (m + 1) := Finset.mem_powerset.1 hT
    congr 1
    exact hv _ _ (hK _)
      (knot_of_fst n i (m + 1 + j) u (flipAt T (List.replicate (m + 1) (i, false) ++
        (List.replicate (m + 1 + 2 * j) (i, true) ++ u))) hu hi
        (by rw [flipAt_fst]; exact W_fst i (m + 1) j u))
      (Relation.EqvGen.symm _ _ (flip_iso n i hi u hu.2.1 (m + 1) j T hTs))
  have hc := periodic_const m (fun j => v (n, twist i j ++ u)) p hp hfper hs
  have hall : ∀ j, v (n, twist i j ++ u) = v (n, u) := by
    intro j
    induction j with
    | zero => simp [twist]
    | succ j ih => exact (hc j).trans ih
  exact (hall k).symm
