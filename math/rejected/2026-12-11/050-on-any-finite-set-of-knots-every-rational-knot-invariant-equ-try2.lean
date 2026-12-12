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
  ∀ u : ℕ × BWord → ℚ, IsKnotInvariant u →
    ∀ L : Finset (ℕ × BWord), (∀ p ∈ L, IsKnotWord p) →
      ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
        ∀ p ∈ L, v p = u p

-- @@ Proof
lemma length_flipAt (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    simp [flipAt]

lemma flipAt_union (B T : Finset ℕ) (w : BWord) (h : Disjoint B T) :
    flipAt (B ∪ T) w = flipAt T (flipAt B w) := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    by_cases hB : i ∈ B
    · have hT : i ∉ T := Finset.disjoint_left.mp h hB
      simp [flipAt, hB, hT]
    · by_cases hT : i ∈ T
      · simp [flipAt, hB, hT]
      · simp [flipAt, hB, hT]

lemma map_fst_flipAt (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    by_cases hT : i ∈ T <;> simp [flipAt, hT]

lemma strandPerm_flipAt (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  have h := congrArg (List.map (fun i : ℕ => Equiv.swap i (i + 1))) (map_fst_flipAt T w)
  simp only [List.map_map] at h
  exact congrArg List.prod h

lemma valid_flipAt {n : ℕ} {T : Finset ℕ} {w : BWord} (h : Valid n w) :
    Valid n (flipAt T w) := by
  intro x hx
  have hx' : x.1 ∈ w.map Prod.fst := by
    rw [← map_fst_flipAt T w]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx'
  rw [← hyx]
  exact h y hy

lemma knot_flipAt {p : ℕ × BWord} (T : Finset ℕ) (hp : IsKnotWord p) :
    IsKnotWord (p.1, flipAt T p.2) := by
  refine ⟨hp.1, valid_flipAt hp.2.1, ?_⟩
  intro k hk
  show ∃ m : ℕ, ((strandPerm (flipAt T p.2)) ^ m) 0 = k
  rw [strandPerm_flipAt]
  exact hp.2.2 k hk

/-- Alternating sum over the face `S` of the crossing-change cube, based at `B`. -/
def cubeD (F : Finset ℕ → ℚ) (B S : Finset ℕ) : ℚ :=
  ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * F (B ∪ T)

lemma cubeD_empty (F : Finset ℕ → ℚ) (B : Finset ℕ) : cubeD F B ∅ = F B := by
  simp [cubeD]

lemma cubeD_insert (F : Finset ℕ → ℚ) (B S : Finset ℕ) (a : ℕ) (ha : a ∉ S) :
    cubeD F B (insert a S) = cubeD F B S - cubeD F (insert a B) S := by
  unfold cubeD
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
  simp only [Finset.card_insert_of_notMem haT, Finset.union_insert, Finset.insert_union,
    pow_succ]
  ring

lemma cubeD_sub_insert (H : Finset ℕ → ℚ) (B S : Finset ℕ) (a : ℕ) :
    cubeD (fun X => H X - H (insert a X)) B S = cubeD H B S - cubeD H (insert a B) S := by
  unfold cubeD
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  simp only [Finset.insert_union]
  ring

lemma cubeD_add_of (H H1 H2 : Finset ℕ → ℚ) (h : ∀ X, H X = H1 X + H2 X)
    (B S : Finset ℕ) : cubeD H B S = cubeD H1 B S + cubeD H2 B S := by
  unfold cubeD
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [h]
  ring

lemma cubeD_zero_of {U : Finset ℕ} {H : Finset ℕ → ℚ} (h : ∀ X, X ⊆ U → H X = 0)
    (B S : Finset ℕ) (hB : B ⊆ U) (hS : S ⊆ U) : cubeD H B S = 0 := by
  unfold cubeD
  apply Finset.sum_eq_zero
  intro T hT
  rw [h _ (Finset.union_subset hB ((Finset.mem_powerset.mp hT).trans hS)), mul_zero]

/-- Vanishing of all faces of size at least `k` inside the universe `U`. -/
def CubeOrd (U : Finset ℕ) (F : Finset ℕ → ℚ) (k : ℕ) : Prop :=
  ∀ B S : Finset ℕ, B ⊆ U → S ⊆ U → Disjoint B S → k ≤ S.card → cubeD F B S = 0

lemma cubeOrd_mono {U V : Finset ℕ} {F : Finset ℕ → ℚ} {k : ℕ} (h : CubeOrd U F k)
    (hVU : V ⊆ U) : CubeOrd V F k :=
  fun B S hB hS hBS hk => h B S (hB.trans hVU) (hS.trans hVU) hBS hk

lemma cubeOrd_of_exact {U : Finset ℕ} {F : Finset ℕ → ℚ} {k : ℕ}
    (h : ∀ B S : Finset ℕ, B ⊆ U → S ⊆ U → Disjoint B S → S.card = k → cubeD F B S = 0) :
    CubeOrd U F k := by
  intro B S
  induction S using Finset.induction_on generalizing B with
  | empty =>
    intro hB _ hBS hk
    exact h B ∅ hB (Finset.empty_subset _) hBS (by rw [Finset.card_empty] at hk ⊢; omega)
  | @insert a S ha ih =>
    intro hB hS hBS hk
    by_cases hc : (insert a S).card = k
    · exact h B _ hB hS hBS hc
    · rw [Finset.card_insert_of_notMem ha] at hk hc
      have hk' : k ≤ S.card := by omega
      have haU : a ∈ U := hS (Finset.mem_insert_self a S)
      have hSU : S ⊆ U := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have hBS' : Disjoint B S :=
        Finset.disjoint_of_subset_right (Finset.subset_insert a S) hBS
      have haB : Disjoint (insert a B) S := by
        rw [Finset.disjoint_insert_left]
        exact ⟨ha, hBS'⟩
      rw [cubeD_insert F B S a ha, ih B hB hSU hBS' hk',
        ih (insert a B) (Finset.insert_subset haU hB) hSU haB hk', sub_zero]

lemma cubeOrd_diff {U : Finset ℕ} {F : Finset ℕ → ℚ} {i a : ℕ} (h : CubeOrd U F i)
    (ha : a ∈ U) : CubeOrd (U.erase a) (fun X => F X - F (insert a X)) (i - 1) := by
  intro B S hB hS hBS hk
  have haS : a ∉ S := fun h' => (Finset.mem_erase.mp (hS h')).1 rfl
  have haB : a ∉ B := fun h' => (Finset.mem_erase.mp (hB h')).1 rfl
  rw [cubeD_sub_insert F B S a, ← cubeD_insert F B S a haS]
  apply h B (insert a S) (hB.trans (Finset.erase_subset a U))
    (Finset.insert_subset ha (hS.trans (Finset.erase_subset a U)))
  · rw [Finset.disjoint_insert_right]
    exact ⟨haB, hBS⟩
  · rw [Finset.card_insert_of_notMem haS]
    omega

lemma cubeOrd_shift {U : Finset ℕ} {F : Finset ℕ → ℚ} {i a : ℕ} (h : CubeOrd U F i)
    (ha : a ∈ U) : CubeOrd (U.erase a) (fun X => F (insert a X)) i := by
  intro B S hB hS hBS hk
  have haS : a ∉ S := fun h' => (Finset.mem_erase.mp (hS h')).1 rfl
  have hshift : cubeD (fun X => F (insert a X)) B S = cubeD F (insert a B) S := by
    unfold cubeD
    apply Finset.sum_congr rfl
    intro T _
    simp only [Finset.insert_union]
  rw [hshift]
  apply h (insert a B) S (Finset.insert_subset ha (hB.trans (Finset.erase_subset a U)))
    (hS.trans (Finset.erase_subset a U))
  · rw [Finset.disjoint_insert_left]
    exact ⟨haS, hBS⟩
  · exact hk

lemma cubeOrd_mul_aux (S : Finset ℕ) : ∀ (U : Finset ℕ) (i j : ℕ) (F G : Finset ℕ → ℚ),
    CubeOrd U F i → CubeOrd U G j → ∀ B : Finset ℕ, B ⊆ U → S ⊆ U → Disjoint B S →
      i + j ≤ S.card + 1 → cubeD (fun X => F X * G X) B S = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro U i j F G hF hG B hB _ _ hk
    rw [cubeD_empty]
    show F B * G B = 0
    rw [Finset.card_empty] at hk
    rcases Nat.eq_zero_or_pos i with hi | hi
    · have h0 := hF B ∅ hB (Finset.empty_subset _) (by simp) (by omega)
      rw [cubeD_empty] at h0
      rw [h0, zero_mul]
    · have h0 := hG B ∅ hB (Finset.empty_subset _) (by simp) (by omega)
      rw [cubeD_empty] at h0
      rw [h0, mul_zero]
  | @insert a S ha ih =>
    intro U i j F G hF hG B hB hS hBS hk
    rcases Nat.eq_zero_or_pos i with hi | hi
    · apply cubeD_zero_of (U := U) _ B _ hB hS
      intro X hX
      have h0 := hF X ∅ hX (Finset.empty_subset _) (by simp) (by omega)
      rw [cubeD_empty] at h0
      show F X * G X = 0
      rw [h0, zero_mul]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · apply cubeD_zero_of (U := U) _ B _ hB hS
      intro X hX
      have h0 := hG X ∅ hX (Finset.empty_subset _) (by simp) (by omega)
      rw [cubeD_empty] at h0
      show F X * G X = 0
      rw [h0, mul_zero]
    rw [Finset.card_insert_of_notMem ha] at hk
    have haU : a ∈ U := hS (Finset.mem_insert_self a S)
    have hB' : B ⊆ U.erase a := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hB hx⟩
      intro hxa
      rw [hxa] at hx
      exact Finset.disjoint_left.mp hBS hx (Finset.mem_insert_self a S)
    have hS' : S ⊆ U.erase a := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hS (Finset.mem_insert_of_mem hx)⟩
      intro hxa
      rw [hxa] at hx
      exact ha hx
    have hBS' : Disjoint B S :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a S) hBS
    have key : cubeD (fun X => F X * G X) B (insert a S) =
        cubeD (fun X => (F X - F (insert a X)) * G X) B S +
        cubeD (fun X => F (insert a X) * (G X - G (insert a X))) B S := by
      rw [cubeD_insert _ B S a ha, ← cubeD_sub_insert (fun X => F X * G X) B S a]
      apply cubeD_add_of
      intro X
      show F X * G X - F (insert a X) * G (insert a X) =
        (F X - F (insert a X)) * G X + F (insert a X) * (G X - G (insert a X))
      ring
    have h1 : cubeD (fun X => (F X - F (insert a X)) * G X) B S = 0 :=
      ih (U.erase a) (i - 1) j (fun X => F X - F (insert a X)) G (cubeOrd_diff hF haU)
        (cubeOrd_mono hG (Finset.erase_subset a U)) B hB' hS' hBS' (by omega)
    have h2 : cubeD (fun X => F (insert a X) * (G X - G (insert a X))) B S = 0 :=
      ih (U.erase a) i (j - 1) (fun X => F (insert a X)) (fun X => G X - G (insert a X))
        (cubeOrd_shift hF haU) (cubeOrd_diff hG haU) B hB' hS' hBS' (by omega)
    rw [key, h1, h2, add_zero]

/-- The crossing-change cube of an invariant at a braid word. -/
def cubeOf (v : ℕ × BWord → ℚ) (p : ℕ × BWord) (T : Finset ℕ) : ℚ :=
  v (p.1, flipAt T p.2)

lemma cubeD_cubeOf (v : ℕ × BWord → ℚ) (p : ℕ × BWord) (B S : Finset ℕ)
    (h : Disjoint B S) :
    cubeD (cubeOf v p) B S =
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (p.1, flipAt T (flipAt B p.2)) := by
  unfold cubeD cubeOf
  apply Finset.sum_congr rfl
  intro T hT
  rw [flipAt_union B T p.2 (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT) h)]

lemma ord_of_ft {v : ℕ × BWord → ℚ} {m : ℕ} {p : ℕ × BWord} (hv : IsFiniteType v m)
    (hp : IsKnotWord p) : CubeOrd (Finset.range p.2.length) (cubeOf v p) (m + 1) := by
  apply cubeOrd_of_exact
  intro B S _ hS hBS hc
  rw [cubeD_cubeOf v p B S hBS]
  exact hv (p.1, flipAt B p.2) (knot_flipAt B hp) S hc
    (fun j hj => by
      show j < (flipAt B p.2).length
      rw [length_flipAt]
      exact Finset.mem_range.mp (hS hj))

lemma ft_of_ord {v : ℕ × BWord → ℚ} {m : ℕ}
    (h : ∀ p, IsKnotWord p → CubeOrd (Finset.range p.2.length) (cubeOf v p) (m + 1)) :
    IsFiniteType v m := by
  intro p hp S hS hlt
  have h0 := h p hp ∅ S (Finset.empty_subset _)
    (fun j hj => Finset.mem_range.mpr (hlt j hj)) (by simp) (by omega)
  rw [cubeD_cubeOf v p ∅ S (by simp)] at h0
  simp only [flipAt_empty] at h0
  exact h0

lemma ft_const (c : ℚ) : IsFiniteType (fun _ => c) 0 := by
  apply ft_of_ord
  intro p _ B S _ _ _ hk
  obtain ⟨a, haS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hne : a ∉ S.erase a := by simp
  have hconst : ∀ B' : Finset ℕ, cubeD (cubeOf (fun _ => c) p) B' (S.erase a) =
      cubeD (fun _ => c) ∅ (S.erase a) := fun B' => rfl
  rw [← Finset.insert_erase haS, cubeD_insert _ B _ a hne, hconst, hconst, sub_self]

lemma ft_add {u v : ℕ × BWord → ℚ} {m n : ℕ} (hu : IsFiniteType u m)
    (hv : IsFiniteType v n) : IsFiniteType (fun q => u q + v q) (max m n) := by
  apply ft_of_ord
  intro p hp B S hB hS hBS hk
  have h1 := le_max_left m n
  have h2 := le_max_right m n
  rw [cubeD_add_of (cubeOf (fun q => u q + v q) p) (cubeOf u p) (cubeOf v p)
      (fun X => rfl) B S,
    ord_of_ft hu hp B S hB hS hBS (by omega), ord_of_ft hv hp B S hB hS hBS (by omega),
    add_zero]

lemma ft_mul {u v : ℕ × BWord → ℚ} {m n : ℕ} (hu : IsFiniteType u m)
    (hv : IsFiniteType v n) : IsFiniteType (fun q => u q * v q) (m + n) := by
  apply ft_of_ord
  intro p hp B S hB hS hBS hk
  exact cubeOrd_mul_aux S (Finset.range p.2.length) (m + 1) (n + 1) (cubeOf u p)
    (cubeOf v p) (ord_of_ft hu hp) (ord_of_ft hv hp) B hB hS hBS (by omega)

/-- Knot invariants of finite type. -/
def FT (v : ℕ × BWord → ℚ) : Prop := IsKnotInvariant v ∧ ∃ m : ℕ, IsFiniteType v m

lemma isFT_const (c : ℚ) : FT (fun _ => c) :=
  ⟨fun _ _ _ _ _ => rfl, 0, ft_const c⟩

lemma isFT_add {u v : ℕ × BWord → ℚ} (hu : FT u) (hv : FT v) :
    FT (fun q => u q + v q) := by
  obtain ⟨hu1, m, hm⟩ := hu
  obtain ⟨hv1, n, hn⟩ := hv
  refine ⟨fun p q hp hq h => ?_, max m n, ft_add hm hn⟩
  show u p + v p = u q + v q
  rw [hu1 p q hp hq h, hv1 p q hp hq h]

lemma isFT_mul {u v : ℕ × BWord → ℚ} (hu : FT u) (hv : FT v) :
    FT (fun q => u q * v q) := by
  obtain ⟨hu1, m, hm⟩ := hu
  obtain ⟨hv1, n, hn⟩ := hv
  refine ⟨fun p q hp hq h => ?_, m + n, ft_mul hm hn⟩
  show u p * v p = u q * v q
  rw [hu1 p q hp hq h, hv1 p q hp hq h]

lemma indicator (hyp : Hypothesis) (a : ℕ × BWord) (ha : IsKnotWord a)
    (L : Finset (ℕ × BWord)) : (∀ p ∈ L, IsKnotWord p) → (∀ q ∈ L, ¬ Isotopic a q) →
    ∃ e : ℕ × BWord → ℚ, FT e ∧ e a = 1 ∧ ∀ q ∈ L, e q = 0 := by
  induction L using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨fun _ => 1, isFT_const 1, rfl, by simp⟩
  | @insert q L hqL ih =>
    intro hL hn
    obtain ⟨e, he, hea, heL⟩ := ih (fun p hp => hL p (Finset.mem_insert_of_mem hp))
      (fun p hp => hn p (Finset.mem_insert_of_mem hp))
    have hq : IsKnotWord q := hL q (Finset.mem_insert_self q L)
    have hnq : ¬ Isotopic a q := hn q (Finset.mem_insert_self q L)
    have hsep : ∃ f : ℕ × BWord → ℚ, FT f ∧ f a ≠ f q := by
      by_contra hcon
      push_neg at hcon
      exact hnq (hyp a q ha hq (fun f hf m hm => hcon f ⟨hf, m, hm⟩))
    obtain ⟨f, hf, hfa⟩ := hsep
    have hd : f a - f q ≠ 0 := sub_ne_zero.mpr hfa
    refine ⟨fun r => e r * ((f a - f q)⁻¹ * (f r + -f q)),
      isFT_mul he (isFT_mul (isFT_const ((f a - f q)⁻¹)) (isFT_add hf (isFT_const (-f q)))),
      ?_, ?_⟩
    · show e a * ((f a - f q)⁻¹ * (f a + -f q)) = 1
      rw [hea, one_mul, ← sub_eq_add_neg]
      exact inv_mul_cancel₀ hd
    · intro p hp
      rcases Finset.mem_insert.mp hp with h | h
      · rw [h]
        show e q * ((f a - f q)⁻¹ * (f q + -f q)) = 0
        simp
      · show e p * ((f a - f q)⁻¹ * (f p + -f q)) = 0
        rw [heL p h, zero_mul]

theorem main : Hypothesis → Result := by
  intro hyp u hu L
  induction L using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => 0, (isFT_const 0).1, (isFT_const 0).2, by simp⟩
  | @insert a L haL ih =>
    intro hL
    have hLa : IsKnotWord a := hL a (Finset.mem_insert_self a L)
    have hL' : ∀ p ∈ L, IsKnotWord p := fun p hp => hL p (Finset.mem_insert_of_mem hp)
    obtain ⟨v, hv1, hv2, hv3⟩ := ih hL'
    by_cases hiso : ∃ q ∈ L, Isotopic a q
    · obtain ⟨q, hqL, haq⟩ := hiso
      refine ⟨v, hv1, hv2, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with h | h
      · rw [h, hv1 a q hLa (hL' q hqL) haq, hu a q hLa (hL' q hqL) haq, hv3 q hqL]
      · exact hv3 p h
    · push_neg at hiso
      obtain ⟨e, he, hea, heL⟩ := indicator hyp a hLa L hL' hiso
      have hw : FT (fun r => v r + (u a - v a) * e r) :=
        isFT_add ⟨hv1, hv2⟩ (isFT_mul (isFT_const (u a - v a)) he)
      refine ⟨fun r => v r + (u a - v a) * e r, hw.1, hw.2, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with h | h
      · rw [h]
        show v a + (u a - v a) * e a = u a
        rw [hea]
        ring
      · show v p + (u a - v a) * e p = u p
        rw [heL p h, hv3 p h]
        ring

theorem reverse : Result → Hypothesis := by
  intro hR p q hp hq hall
  classical
  let u : ℕ × BWord → ℚ := fun r => if Isotopic r p then 1 else 0
  have hu : IsKnotInvariant u := by
    intro r s _ _ hrs
    show (if Isotopic r p then (1 : ℚ) else 0) = if Isotopic s p then 1 else 0
    by_cases h : Isotopic r p
    · have hs : Isotopic s p :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrs) h
      rw [if_pos h, if_pos hs]
    · have hs : ¬ Isotopic s p := fun h' => h (Relation.EqvGen.trans _ _ _ hrs h')
      rw [if_neg h, if_neg hs]
  have hmem : ∀ r ∈ ({p, q} : Finset (ℕ × BWord)), IsKnotWord r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · rw [h]; exact hp
    · rw [Finset.mem_singleton.mp h]; exact hq
  obtain ⟨v, hv1, ⟨m, hm⟩, hv⟩ := hR u hu {p, q} hmem
  have hpp : Isotopic p p := Relation.EqvGen.refl p
  have h1 : v p = 1 := by
    rw [hv p (by simp)]
    show (if Isotopic p p then (1 : ℚ) else 0) = 1
    exact if_pos hpp
  have h2 := hv q (by simp)
  have h3 : v p = v q := hall v hv1 m hm
  by_contra hn
  have hnq : ¬ Isotopic q p := fun h => hn (Relation.EqvGen.symm _ _ h)
  have h4 : u q = 0 := if_neg hnq
  rw [h4, ← h3, h1] at h2
  exact one_ne_zero h2
