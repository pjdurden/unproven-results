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
/-- For every finite list of knots there is a single finite type invariant that
distinguishes every pair of non-isotopic knots in the list. -/
def Result : Prop :=
  ∀ F : List (ℕ × BWord), (∀ p ∈ F, IsKnotWord p) →
    ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
      ∀ p ∈ F, ∀ q ∈ F, v p = v q → Isotopic p q

-- @@ Proof
theorem flipAt_length (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

theorem flipAt_insert (a : ℕ) (T : Finset ℕ) (w : BWord) (ha : a ∉ T) :
    flipAt (insert a T) w = flipAt T (flipAt {a} w) := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    by_cases hi : i = a
    · simp [flipAt, hi, ha]
    · by_cases hT : i ∈ T
      · simp [flipAt, hi, hT]
      · simp [flipAt, hi, hT]

theorem map_flipAt {β : Type*} (g : ℕ × Bool → β) (hg : ∀ x : ℕ × Bool, g (x.1, !x.2) = g x)
    (T : Finset ℕ) (w : BWord) : (flipAt T w).map g = w.map g := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    by_cases hT : i ∈ T
    · simp [flipAt, hT, hg]
    · simp [flipAt, hT]

theorem strandPerm_flipAt (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  unfold strandPerm
  rw [map_flipAt (fun x : ℕ × Bool => Equiv.swap x.1 (x.1 + 1)) (fun _ => rfl)]

theorem valid_flipAt (T : Finset ℕ) {n : ℕ} {w : BWord} (h : Valid n w) :
    Valid n (flipAt T w) := by
  intro x hx
  have hx' : x.1 ∈ (flipAt T w).map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [map_flipAt Prod.fst (fun _ => rfl)] at hx'
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hx'
  rw [← hyx]
  exact h y hy

theorem knot_flipAt (T : Finset ℕ) {p : ℕ × BWord} (hp : IsKnotWord p) :
    IsKnotWord (p.1, flipAt T p.2) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, valid_flipAt T h2, ?_⟩
  show ∀ k < p.1, ∃ m : ℕ, (strandPerm (flipAt T p.2) ^ m) 0 = k
  rw [strandPerm_flipAt]
  exact h3

theorem ft_succ {v : ℕ × BWord → ℚ} {m : ℕ} (hv : IsFiniteType v m) :
    IsFiniteType v (m + 1) := by
  intro p hp S hS hSl
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hS]
    omega
  obtain ⟨a, ha⟩ := hne
  have hna : a ∉ S.erase a := by simp
  have hcard : (S.erase a).card = m + 1 := by
    have := Finset.card_erase_of_mem ha
    omega
  have hsub : ∀ j ∈ S.erase a, j < p.2.length :=
    fun j hj => hSl j (Finset.mem_of_mem_erase hj)
  have e1 := hv p hp (S.erase a) hcard hsub
  have e2 : ∑ T ∈ (S.erase a).powerset,
      (-1 : ℚ) ^ T.card * v (p.1, flipAt T (flipAt {a} p.2)) = 0 :=
    hv (p.1, flipAt {a} p.2) (knot_flipAt {a} hp) (S.erase a) hcard
      (fun j hj => by
        show j < (flipAt {a} p.2).length
        rw [flipAt_length]
        exact hsub j hj)
  have e3 : ∑ T ∈ (S.erase a).powerset,
      (-1 : ℚ) ^ (insert a T).card * v (p.1, flipAt (insert a T) p.2) =
      -∑ T ∈ (S.erase a).powerset,
        (-1 : ℚ) ^ T.card * v (p.1, flipAt T (flipAt {a} p.2)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have haT : a ∉ T := fun h => hna (Finset.mem_powerset.1 hT h)
    have hc : (insert a T).card = T.card + 1 := by simp [haT]
    rw [flipAt_insert a T p.2 haT, hc]
    ring
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert hna, e3, e1, e2, neg_zero,
    add_zero]

theorem ft_mono {v : ℕ × BWord → ℚ} {m k : ℕ} (h : IsFiniteType v m) (hmk : m ≤ k) :
    IsFiniteType v k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact ft_succ ih

theorem ft_comb {v u : ℕ × BWord → ℚ} {m : ℕ} (hv : IsFiniteType v m)
    (hu : IsFiniteType u m) (t : ℚ) : IsFiniteType (fun x => v x + t * u x) m := by
  intro p hp S hS hSl
  have h1 := hv p hp S hS hSl
  have h2 := hu p hp S hS hSl
  show ∑ T ∈ S.powerset,
    (-1 : ℚ) ^ T.card * (v (p.1, flipAt T p.2) + t * u (p.1, flipAt T p.2)) = 0
  have hsplit : ∑ T ∈ S.powerset,
      (-1 : ℚ) ^ T.card * (v (p.1, flipAt T p.2) + t * u (p.1, flipAt T p.2)) =
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (p.1, flipAt T p.2) +
        t * ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * u (p.1, flipAt T p.2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun T _ => by ring)
  rw [hsplit, h1, h2, mul_zero, add_zero]

theorem inv_comb {v u : ℕ × BWord → ℚ} (hv : IsKnotInvariant v) (hu : IsKnotInvariant u)
    (t : ℚ) : IsKnotInvariant (fun x => v x + t * u x) := by
  intro p q hp hq h
  show v p + t * u p = v q + t * u q
  rw [hv p q hp hq h, hu p q hp hq h]

theorem exists_gt_list : ∀ l : List ℚ, ∃ t : ℚ, ∀ x ∈ l, x < t
  | [] => ⟨0, fun x hx => by simp at hx⟩
  | a :: l => by
    obtain ⟨t, ht⟩ := exists_gt_list l
    refine ⟨max t (a + 1), ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]
      exact lt_of_lt_of_le (lt_add_one a) (le_max_right _ _)
    · exact lt_of_lt_of_le (ht x h) (le_max_left _ _)

theorem comb (H : Hypothesis) : ∀ P : List ((ℕ × BWord) × (ℕ × BWord)),
    (∀ pr ∈ P, IsKnotWord pr.1 ∧ IsKnotWord pr.2) →
    ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
      ∀ pr ∈ P, v pr.1 = v pr.2 → Isotopic pr.1 pr.2
  | [], _ => ⟨fun _ => 0, fun _ _ _ _ _ => rfl, ⟨0, fun _ _ _ _ _ => by simp⟩,
      fun pr hpr => by simp at hpr⟩
  | pr :: P, hP => by
    obtain ⟨v, hvi, ⟨m, hvm⟩, hvs⟩ :=
      comb H P (fun q hq => hP q (List.mem_cons.2 (Or.inr hq)))
    by_cases hiso : Isotopic pr.1 pr.2
    · refine ⟨v, hvi, ⟨m, hvm⟩, ?_⟩
      intro q hq hvq
      rcases List.mem_cons.1 hq with h | h
      · rw [h]
        exact hiso
      · exact hvs q h hvq
    · obtain ⟨hk1, hk2⟩ := hP pr (List.mem_cons.2 (Or.inl rfl))
      obtain ⟨u, hui, ⟨k, huk⟩, hne⟩ : ∃ u : ℕ × BWord → ℚ, IsKnotInvariant u ∧
          (∃ k : ℕ, IsFiniteType u k) ∧ u pr.1 ≠ u pr.2 := by
        by_contra hc
        apply hiso
        apply H pr.1 pr.2 hk1 hk2
        intro u hu k hk
        by_contra hne
        exact hc ⟨u, hu, ⟨k, hk⟩, hne⟩
      obtain ⟨t, ht⟩ := exists_gt_list
        ((pr :: P).map (fun q => (v q.2 - v q.1) / (u q.1 - u q.2)))
      refine ⟨fun x => v x + t * u x, inv_comb hvi hui t,
        ⟨m + k, ft_comb (ft_mono hvm (Nat.le_add_right m k))
          (ft_mono huk (Nat.le_add_left k m)) t⟩, ?_⟩
      intro q hq hwq
      have hw : v q.1 + t * u q.1 = v q.2 + t * u q.2 := hwq
      have key : v q.1 = v q.2 ∧ u q.1 = u q.2 := by
        by_cases hu : u q.1 = u q.2
        · refine ⟨?_, hu⟩
          linear_combination hw - t * hu
        · exfalso
          have hlt : (v q.2 - v q.1) / (u q.1 - u q.2) < t :=
            ht _ (List.mem_map.2 ⟨q, hq, rfl⟩)
          have hsub : u q.1 - u q.2 ≠ 0 := sub_ne_zero.2 hu
          have ht0 : t = (v q.2 - v q.1) / (u q.1 - u q.2) := by
            rw [eq_div_iff hsub]
            linear_combination hw
          rw [← ht0] at hlt
          exact lt_irrefl t hlt
      rcases List.mem_cons.1 hq with h | h
      · rw [h] at key
        exact absurd key.2 hne
      · exact hvs q h key.1

def allPairs : List (ℕ × BWord) → List (ℕ × BWord) → List ((ℕ × BWord) × (ℕ × BWord))
  | [], _ => []
  | x :: A, B => B.map (fun y => (x, y)) ++ allPairs A B

theorem mem_allPairs : ∀ (A B : List (ℕ × BWord)) (x y : ℕ × BWord),
    x ∈ A → y ∈ B → (x, y) ∈ allPairs A B
  | [], _, _, _, hx, _ => by simp at hx
  | a :: A, B, x, y, hx, hy => by
    simp only [allPairs]
    rcases List.mem_cons.1 hx with h | h
    · rw [h]
      exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, hy, rfl⟩))
    · exact List.mem_append.2 (Or.inr (mem_allPairs A B x y h hy))

theorem allPairs_mem : ∀ (A B : List (ℕ × BWord)) (pr : (ℕ × BWord) × (ℕ × BWord)),
    pr ∈ allPairs A B → pr.1 ∈ A ∧ pr.2 ∈ B
  | [], _, pr, h => by simp [allPairs] at h
  | a :: A, B, pr, h => by
    simp only [allPairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons.2 (Or.inl rfl), hy⟩
    · obtain ⟨h1, h2⟩ := allPairs_mem A B pr h
      exact ⟨List.mem_cons.2 (Or.inr h1), h2⟩

theorem main : Hypothesis → Result := by
  intro H F hF
  obtain ⟨v, hvi, hvm, hvs⟩ := comb H (allPairs F F)
    (fun pr hpr => ⟨hF _ (allPairs_mem F F pr hpr).1, hF _ (allPairs_mem F F pr hpr).2⟩)
  exact ⟨v, hvi, hvm, fun p hp q hq hpq => hvs (p, q) (mem_allPairs F F p q hp hq) hpq⟩

theorem reverse : Result → Hypothesis := by
  intro R p q hp hq h
  obtain ⟨v, hvi, ⟨m, hvm⟩, hvs⟩ := R [p, q] (by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption)
  exact hvs p (by simp) q (by simp) (h v hvi m hvm)
