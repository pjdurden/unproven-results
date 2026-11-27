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
/-- The twist family: `k` extra full twists `σ_i^{2k}` appended to the braid word `w`. -/
def twistFamily (n : ℕ) (w : BWord) (i k : ℕ) : ℕ × BWord :=
  (n, w ++ List.replicate (2 * k) (i, true))

/-- If a twist family of knots realises only finitely many knot types, all its members
are isotopic. -/
def Result : Prop :=
  ∀ (n : ℕ) (w : BWord) (i : ℕ), IsKnotWord (n, w) → i + 1 < n →
    (∃ M : ℕ, ∀ k, ∃ j < M, Isotopic (twistFamily n w i k) (twistFamily n w i j)) →
    ∀ k l, Isotopic (twistFamily n w i k) (twistFamily n w i l)

-- @@ Proof
def bdiff (f : ℕ → ℚ) : ℕ → ℚ := fun k => f k - f (k + 1)

def bigW (N i k : ℕ) (w : BWord) : BWord :=
  List.replicate N (i, false) ++ (List.replicate (N + 2 * k) (i, true) ++ w)

lemma sp_append (u u' : BWord) : strandPerm (u ++ u') = strandPerm u * strandPerm u' := by
  simp [strandPerm, List.map_append, List.prod_append]

lemma sp_rep (j i : ℕ) (b : Bool) :
    strandPerm (List.replicate j (i, b)) = (Equiv.swap i (i + 1)) ^ j := by
  simp [strandPerm, List.map_replicate, List.prod_replicate]

lemma swap_pow_even (a b t : ℕ) : (Equiv.swap a b) ^ (2 * t) = 1 := by
  rw [pow_mul, sq, Equiv.swap_mul_self, one_pow]

lemma sp_flip (T : Finset ℕ) (u : BWord) : strandPerm (flipAt T u) = strandPerm u := by
  unfold strandPerm
  congr 1
  apply List.ext_getElem
  · simp [flipAt]
  · intro p h1 h2
    by_cases hp : p ∈ T <;> simp [flipAt, hp]

lemma valid_flip {N : ℕ} {u : BWord} (T : Finset ℕ) (hv : Valid N u) :
    Valid N (flipAt T u) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  have hp' : p < u.length := by simpa [flipAt] using hp
  have hu : u[p].1 + 1 < N := hv _ (by simp)
  by_cases hpT : p ∈ T <;> simp [flipAt, hpT, hu]

lemma knot_of_perm {N : ℕ} {u w : BWord} (hK : IsKnotWord (N, w)) (hv : Valid N u)
    (hp : strandPerm u = strandPerm w) : IsKnotWord (N, u) := by
  obtain ⟨h1, -, h3⟩ := hK
  refine ⟨h1, hv, fun k hk => ?_⟩
  obtain ⟨m, hm⟩ := h3 k hk
  exact ⟨m, by show (strandPerm u ^ m) 0 = k; rw [hp]; exact hm⟩

lemma knot_twist {n : ℕ} {w : BWord} {i : ℕ} (hK : IsKnotWord (n, w)) (hi : i + 1 < n)
    (k : ℕ) : IsKnotWord (twistFamily n w i k) := by
  show IsKnotWord (n, w ++ List.replicate (2 * k) (i, true))
  apply knot_of_perm hK
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact hK.2.1 x hx
    · exact hi
  · rw [sp_append, sp_rep, swap_pow_even, mul_one]

lemma flip_eq (T : Finset ℕ) (n i : ℕ) (rest : BWord) (hT : ∀ j ∈ T, j < n) :
    flipAt T (List.replicate n (i, false) ++ rest)
      = (List.range n).map (fun j => (i, decide (j ∈ T))) ++ rest := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro p h1 h2
    by_cases hp : p < n
    · by_cases hT' : p ∈ T <;> simp [flipAt, List.getElem_append, hp, hT']
    · have hT' : p ∉ T := fun h => hp (hT p h)
      simp [flipAt, List.getElem_append, hp, hT']

lemma count_eq (T : Finset ℕ) (n : ℕ) (hT : ∀ j ∈ T, j < n) :
    (∑ j ∈ Finset.range n, if j ∈ T then 1 else 0) = T.card := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (fun j hj => Finset.mem_range.mpr (hT j hj))]
  simp

lemma iso_X (N i : ℕ) (hi : i + 1 < N) (T : Finset ℕ) (n : ℕ) :
    ∀ (e : ℕ) (r : BWord), Valid N r →
      Isotopic (N, (List.range n).map (fun j => (i, decide (j ∈ T)))
          ++ (List.replicate (n + e) (i, true) ++ r))
        (N, List.replicate (2 * (∑ j ∈ Finset.range n, if j ∈ T then 1 else 0) + e) (i, true)
          ++ r) := by
  induction n with
  | zero =>
    intro e r _
    simp only [List.range_zero, List.map_nil, List.nil_append, Finset.sum_range_zero,
      mul_zero, zero_add]
    exact Relation.EqvGen.refl _
  | succ n ih =>
    intro e r hr
    rw [Finset.sum_range_succ]
    by_cases h : n ∈ T
    · rw [if_pos h]
      have e1 : (List.range (n + 1)).map (fun j => (i, decide (j ∈ T)))
            ++ (List.replicate (n + 1 + e) (i, true) ++ r)
          = (List.range n).map (fun j => (i, decide (j ∈ T)))
            ++ (List.replicate (n + (e + 2)) (i, true) ++ r) := by
        rw [List.range_succ, List.map_append, show n + (e + 2) = (n + 1 + e) + 1 by omega,
          List.replicate_succ]
        simp [h]
      rw [e1, show 2 * ((∑ j ∈ Finset.range n, if j ∈ T then 1 else 0) + 1) + e
          = 2 * (∑ j ∈ Finset.range n, if j ∈ T then 1 else 0) + (e + 2) by ring]
      exact ih (e + 2) r hr
    · rw [if_neg h, add_zero]
      have e1 : (List.range (n + 1)).map (fun j => (i, decide (j ∈ T)))
            ++ (List.replicate (n + 1 + e) (i, true) ++ r)
          = (List.range n).map (fun j => (i, decide (j ∈ T))) ++ [(i, false), (i, !false)]
            ++ (List.replicate (n + e) (i, true) ++ r) := by
        rw [List.range_succ, List.map_append, show n + 1 + e = (n + e) + 1 by omega,
          List.replicate_succ]
        simp [h]
      rw [e1]
      refine Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Step.cancel N i false _ _ ?_ hi)) (ih e r hr)
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_replicate, List.mem_range] at hx
      rcases hx with ⟨j, _, rfl⟩ | ⟨_, rfl⟩ | hx
      · exact hi
      · exact hi
      · exact hr x hx

lemma range_succ_insert (n : ℕ) : Finset.range (n + 1) = insert n (Finset.range n) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_range]
  constructor
  · intro h; omega
  · intro h; omega

lemma altsum_eq (f : ℕ → ℚ) (n : ℕ) : ∀ k,
    ∑ T ∈ (Finset.range n).powerset, (-1 : ℚ) ^ T.card * f (k + T.card) = (bdiff^[n] f) k := by
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    have e : ∑ T ∈ (insert n (Finset.range n)).powerset, (-1 : ℚ) ^ T.card * f (k + T.card)
        = ∑ T ∈ (Finset.range n).powerset, (-1 : ℚ) ^ T.card * f (k + T.card)
          + ∑ T ∈ (Finset.range n).powerset,
              (-1 : ℚ) ^ (insert n T).card * f (k + (insert n T).card) :=
      Finset.sum_powerset_insert (by simp) (fun T => (-1 : ℚ) ^ T.card * f (k + T.card))
    have h2 : ∑ T ∈ (Finset.range n).powerset,
          (-1 : ℚ) ^ (insert n T).card * f (k + (insert n T).card)
        = -∑ T ∈ (Finset.range n).powerset, (-1 : ℚ) ^ T.card * f (k + 1 + T.card) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      have hnT : n ∉ T := fun h => by
        have := Finset.mem_powerset.mp hT h
        simp at this
      rw [Finset.card_insert_eq_ite, if_neg hnT, show k + (T.card + 1) = k + 1 + T.card by omega]
      ring
    rw [range_succ_insert, e, h2, Function.iterate_succ_apply']
    show _ = (bdiff^[n] f) k - (bdiff^[n] f) (k + 1)
    rw [ih k, ih (k + 1)]
    ring

lemma step_const (n : ℕ) : ∀ f : ℕ → ℚ, (∀ k, (bdiff^[n] f) k = 0) →
    (∃ L : Finset ℚ, ∀ k, f k ∈ L) → ∀ k, f (k + 1) = f k := by
  induction n with
  | zero =>
    intro f h _ k
    have h1 := h k
    have h2 := h (k + 1)
    simp only [Function.iterate_zero_apply] at h1 h2
    rw [h1, h2]
  | succ n ih =>
    intro f h hL k
    obtain ⟨L, hL⟩ := hL
    have hg : ∀ k, bdiff f (k + 1) = bdiff f k :=
      ih (bdiff f) (fun k => by have := h k; rwa [Function.iterate_succ_apply] at this)
        ⟨(L ×ˢ L).image (fun x => x.1 - x.2), fun k => Finset.mem_image.mpr
          ⟨(f k, f (k + 1)), Finset.mem_product.mpr ⟨hL k, hL (k + 1)⟩, rfl⟩⟩
    obtain ⟨c, hc⟩ : ∃ c, ∀ k, bdiff f k = c := ⟨bdiff f 0, fun k => by
      induction k with
      | zero => rfl
      | succ k ihk => rw [hg k, ihk]⟩
    have hf : ∀ j : ℕ, f j = f 0 - j * c := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have := hc j
        simp only [bdiff] at this
        rw [show f (j + 1) = f j - c by linarith, ihj]
        push_cast
        ring
    by_cases hc0 : c = 0
    · have := hc k
      simp only [bdiff] at this
      rw [hc0] at this
      linarith
    · exfalso
      have hinj : Function.Injective f := by
        intro a b hab
        rw [hf a, hf b] at hab
        have : (a : ℚ) = b := mul_right_cancel₀ hc0 (by linarith)
        exact_mod_cast this
      exact (Set.infinite_of_injective_forall_mem hinj
        (fun x => Finset.mem_coe.mpr (hL x))) L.finite_toSet

lemma family_const {n : ℕ} {w : BWord} {i : ℕ} (hK : IsKnotWord (n, w)) (hi : i + 1 < n)
    (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (m : ℕ) (hfin : IsFiniteType v m)
    (hM : ∃ M : ℕ, ∀ k, ∃ j < M, Isotopic (twistFamily n w i k) (twistFamily n w i j)) :
    ∀ k, v (twistFamily n w i k) = v (twistFamily n w i 0) := by
  have hw : Valid n w := hK.2.1
  have hE : ∀ k, (bdiff^[m + 1] (fun j => v (twistFamily n w i j))) k = 0 := by
    intro k
    have hWv : Valid n (bigW (m + 1) i k w) := by
      intro x hx
      simp only [bigW, List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx
      · exact hi
      · exact hi
      · exact hw x hx
    have hWp : strandPerm (bigW (m + 1) i k w) = strandPerm w := by
      unfold bigW
      rw [sp_append, sp_append, sp_rep, sp_rep, ← mul_assoc, ← pow_add,
        show m + 1 + (m + 1 + 2 * k) = 2 * (m + 1 + k) by ring, swap_pow_even, one_mul]
    have hWK : IsKnotWord (n, bigW (m + 1) i k w) := knot_of_perm hK hWv hWp
    have hfl : ∀ T : Finset ℕ, IsKnotWord (n, flipAt T (bigW (m + 1) i k w)) := fun T =>
      knot_of_perm hK (valid_flip T hWv) ((sp_flip T _).trans hWp)
    have hsum := hfin (n, bigW (m + 1) i k w) hWK (Finset.range (m + 1))
      (Finset.card_range _) (by
        intro j hj
        have := Finset.mem_range.mp hj
        show j < (bigW (m + 1) i k w).length
        simp only [bigW, List.length_append, List.length_replicate]
        omega)
    have hterm : ∀ T ∈ (Finset.range (m + 1)).powerset,
        (-1 : ℚ) ^ T.card * v (twistFamily n w i (k + T.card))
          = (-1 : ℚ) ^ T.card * v (n, flipAt T (bigW (m + 1) i k w)) := by
      intro T hT
      have hTs : ∀ j ∈ T, j < m + 1 := fun j hj =>
        Finset.mem_range.mp (Finset.mem_powerset.mp hT hj)
      congr 1
      refine (hv _ _ (hfl T) (knot_twist hK hi _) ?_).symm
      have hc := count_eq T (m + 1) hTs
      have h1 := iso_X n i hi T (m + 1) (2 * k) w hw
      rw [hc] at h1
      unfold bigW
      rw [flip_eq T (m + 1) i _ hTs]
      refine Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ ?_)
      have hrv : Valid n (List.replicate (2 * T.card + 2 * k) (i, true) ++ w) := by
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | hx
        · exact hi
        · exact hw x hx
      have hst := Step.rotate n (List.replicate (2 * T.card + 2 * k) (i, true)) w hrv
      show Step (n, List.replicate (2 * T.card + 2 * k) (i, true) ++ w)
        (n, w ++ List.replicate (2 * (k + T.card)) (i, true))
      rw [show 2 * (k + T.card) = 2 * T.card + 2 * k by ring]
      exact hst
    calc (bdiff^[m + 1] (fun j => v (twistFamily n w i j))) k
        = ∑ T ∈ (Finset.range (m + 1)).powerset,
            (-1 : ℚ) ^ T.card * v (twistFamily n w i (k + T.card)) :=
          (altsum_eq _ (m + 1) k).symm
      _ = ∑ T ∈ (Finset.range (m + 1)).powerset,
            (-1 : ℚ) ^ T.card * v (n, flipAt T (bigW (m + 1) i k w)) :=
          Finset.sum_congr rfl hterm
      _ = 0 := hsum
  have hfinR : ∃ L : Finset ℚ, ∀ k, v (twistFamily n w i k) ∈ L := by
    obtain ⟨M, hM⟩ := hM
    refine ⟨(Finset.range M).image (fun j => v (twistFamily n w i j)), fun k => ?_⟩
    obtain ⟨j, hj, hiso⟩ := hM k
    rw [Finset.mem_image]
    exact ⟨j, Finset.mem_range.mpr hj,
      hv _ _ (knot_twist hK hi j) (knot_twist hK hi k) (Relation.EqvGen.symm _ _ hiso)⟩
  have hstep := step_const (m + 1) (fun j => v (twistFamily n w i j)) hE hfinR
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact (hstep k).trans ih

theorem main : Hypothesis → Result := by
  intro hH n w i hK hi hM k l
  apply hH _ _ (knot_twist hK hi k) (knot_twist hK hi l)
  intro v hv m hfin
  rw [family_const hK hi v hv m hfin hM k, family_const hK hi v hv m hfin hM l]
