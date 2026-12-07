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
/-- The knot obtained by replacing the leading crossing `σ_i` of `σ_i c` by `σ_i^(2k+1)`,
i.e. by adding `k` full twists at that crossing. -/
def twist (n i : ℕ) (c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k + 1) (i, true) ++ c)

/-- If all sufficiently high twists of a crossing give one and the same knot, then
every twist (including the original knot) gives that knot. -/
def Result : Prop :=
  ∀ (n i : ℕ) (c : BWord) (K : ℕ), IsKnotWord (twist n i c 0) →
    (∀ k, K ≤ k → Isotopic (twist n i c k) (twist n i c K)) →
    ∀ k, Isotopic (twist n i c k) (twist n i c K)

-- @@ Proof
def flipF (P : ℕ → Prop) [DecidablePred P] (w : BWord) : BWord :=
  w.mapIdx fun j x => if P j then (x.1, !x.2) else x

def cnt (P : ℕ → Prop) [DecidablePred P] (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, if P j then 1 else 0

theorem flipF_cons (P : ℕ → Prop) [DecidablePred P] (y : ℕ × Bool) (w : BWord) :
    flipF P (y :: w) = (if P 0 then (y.1, !y.2) else y) :: flipF (fun j => P (j + 1)) w := by
  first
  | simp only [flipF, List.mapIdx_cons]
  | simp [flipF]

theorem flipF_none (P : ℕ → Prop) [DecidablePred P] (w : BWord) (h : ∀ j, ¬ P j) :
    flipF P w = w := by
  induction w generalizing P with
  | nil => simp [flipF]
  | cons y w ih =>
    rw [flipF_cons, if_neg (h 0), ih (fun j => P (j + 1)) (fun j => h (j + 1))]

theorem flipF_fst (P : ℕ → Prop) [DecidablePred P] (w : BWord) :
    (flipF P w).map Prod.fst = w.map Prod.fst := by
  induction w generalizing P with
  | nil => simp [flipF]
  | cons y w ih =>
    rw [flipF_cons, List.map_cons, List.map_cons, ih]
    split_ifs <;> rfl

theorem cnt_succ (P : ℕ → Prop) [DecidablePred P] (L : ℕ) :
    cnt P (L + 1) = cnt (fun j => P (j + 1)) L + (if P 0 then 1 else 0) := by
  unfold cnt
  rw [Finset.sum_range_succ']

theorem cnt_le (P : ℕ → Prop) [DecidablePred P] (L : ℕ) : cnt P L ≤ L := by
  induction L with
  | zero => simp [cnt]
  | succ L ih =>
    unfold cnt at *
    rw [Finset.sum_range_succ]
    split_ifs <;> omega

theorem cnt_mem {T : Finset ℕ} {L : ℕ} (hT : T ⊆ Finset.range L) :
    cnt (fun j => j ∈ T) L = T.card := by
  have hf : (Finset.range L).filter (fun j => j ∈ T) = T := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Finset.mem_range.mp (hT h), h⟩
  first
  | (unfold cnt; rw [← Finset.card_filter, hf]; done)
  | (unfold cnt; rw [← Finset.sum_filter, hf, Finset.card_eq_sum_ones]; done)
  | (simp [cnt, Finset.sum_boole, hf])

theorem valid_append {n : ℕ} {l1 l2 : BWord} :
    Valid n (l1 ++ l2) ↔ Valid n l1 ∧ Valid n l2 := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

theorem valid_single {n i : ℕ} {b : Bool} (hi : i + 1 < n) : Valid n [(i, b)] := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact hi

theorem valid_rep {n i : ℕ} {b : Bool} (hi : i + 1 < n) (k : ℕ) :
    Valid n (List.replicate k (i, b)) := by
  intro y hy
  rw [List.eq_of_mem_replicate hy]
  exact hi

theorem valid_of_fst {n : ℕ} {w w' : BWord} (h : w'.map Prod.fst = w.map Prod.fst)
    (hv : Valid n w) : Valid n w' := by
  intro y hy
  have h1 : y.1 ∈ w'.map Prod.fst := List.mem_map.mpr ⟨y, hy, rfl⟩
  rw [h] at h1
  obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h1
  rw [← hzy]
  exact hv z hz

theorem strandPerm_eq_of_fst {w w' : BWord} (h : w'.map Prod.fst = w.map Prod.fst) :
    strandPerm w' = strandPerm w := by
  have e : ∀ u : BWord,
      strandPerm u = ((u.map Prod.fst).map fun k => Equiv.swap k (k + 1)).prod := by
    intro u
    unfold strandPerm
    rw [List.map_map] <;> rfl
  rw [e w', e w, h]

theorem strandPerm_append (l1 l2 : BWord) :
    strandPerm (l1 ++ l2) = strandPerm l1 * strandPerm l2 := by
  unfold strandPerm
  rw [List.map_append, List.prod_append]

theorem perm_R (i k : ℕ) :
    strandPerm (List.replicate (2 * k + 1) (i, true)) = Equiv.swap i (i + 1) := by
  unfold strandPerm
  simp only [List.map_replicate, List.prod_replicate]
  rw [pow_succ, pow_mul, sq, Equiv.swap_mul_self, one_pow, one_mul]

theorem knot_of_perm {n : ℕ} {w w' : BWord} (h : IsKnotWord (n, w)) (hv : Valid n w')
    (hp : strandPerm w' = strandPerm w) : IsKnotWord (n, w') := by
  refine ⟨h.1, hv, ?_⟩
  intro k hk
  show ∃ m, (strandPerm w' ^ m) 0 = k
  rw [hp]
  exact h.2.2 k hk

theorem twist_hi {n i : ℕ} {c : BWord} (h : IsKnotWord (twist n i c 0)) : i + 1 < n :=
  h.2.1 (i, true) (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))

theorem twist_vc {n i : ℕ} {c : BWord} (h : IsKnotWord (twist n i c 0)) : Valid n c := by
  intro x hx
  exact h.2.1 x (List.mem_append_right _ hx)

theorem twist_knot {n i : ℕ} {c : BWord} (h : IsKnotWord (twist n i c 0)) (k : ℕ) :
    IsKnotWord (twist n i c k) := by
  have hi := twist_hi h
  have hc := twist_vc h
  have hv : Valid n (List.replicate (2 * k + 1) (i, true) ++ c) :=
    valid_append.mpr ⟨valid_rep hi _, hc⟩
  have hp : strandPerm (List.replicate (2 * k + 1) (i, true) ++ c)
      = strandPerm (List.replicate (2 * 0 + 1) (i, true) ++ c) := by
    rw [strandPerm_append, strandPerm_append, perm_R, perm_R]
  exact knot_of_perm h hv hp

theorem core (n i : ℕ) (hi : i + 1 < n) (L : ℕ) : ∀ (P : ℕ → Prop) [DecidablePred P],
    (∀ j, L ≤ j → ¬ P j) → ∀ (M : ℕ), L ≤ M → ∀ (a c : BWord), Valid n (a ++ c) →
    Isotopic (n, a ++ flipF P (List.replicate (L + M) (i, true) ++ c))
      (n, a ++ (List.replicate (L + M - 2 * cnt P L) (i, true) ++ c)) := by
  induction L with
  | zero =>
    intro P _ hP M _ a c _
    rw [flipF_none P _ (fun j => hP j (Nat.zero_le j))]
    have h0 : cnt P 0 = 0 := by simp [cnt]
    rw [h0, Nat.mul_zero, Nat.sub_zero]
    exact Relation.EqvGen.refl _
  | succ L ih =>
    intro P _ hP M hM a c hv
    have hac := valid_append.mp hv
    have hP' : ∀ j, L ≤ j → ¬ (fun j => P (j + 1)) j := fun j hj => hP (j + 1) (by omega)
    have hcnt := cnt_le (fun j => P (j + 1)) L
    have e1 : List.replicate (L + 1 + M) (i, true) ++ c
        = (i, true) :: (List.replicate (L + M) (i, true) ++ c) := by
      rw [show L + 1 + M = (L + M) + 1 by omega, List.replicate_succ, List.cons_append]
    rw [cnt_succ, e1, flipF_cons]
    by_cases h0 : P 0
    · obtain ⟨K, hK1, hK2⟩ : ∃ K, L + M - 2 * cnt (fun j => P (j + 1)) L = K + 1 ∧
          L + 1 + M - 2 * (cnt (fun j => P (j + 1)) L + 1) = K :=
        ⟨L + 1 + M - 2 * (cnt (fun j => P (j + 1)) L + 1), by omega, rfl⟩
      rw [if_pos h0, if_pos h0, hK2]
      have hv1 : Valid n (a ++ [(i, false)] ++ c) :=
        valid_append.mpr ⟨valid_append.mpr ⟨hac.1, valid_single hi⟩, hac.2⟩
      have h1 := ih (fun j => P (j + 1)) hP' M (by omega) (a ++ [(i, false)]) c hv1
      rw [hK1, List.replicate_succ] at h1
      have hv2 : Valid n (a ++ (List.replicate K (i, true) ++ c)) :=
        valid_append.mpr ⟨hac.1, valid_append.mpr ⟨valid_rep hi K, hac.2⟩⟩
      have h2 := Step.cancel n i false a (List.replicate K (i, true) ++ c) hv2 hi
      have e2 : a ++ (i, false) :: flipF (fun j => P (j + 1)) (List.replicate (L + M) (i, true) ++ c)
          = a ++ [(i, false)] ++ flipF (fun j => P (j + 1)) (List.replicate (L + M) (i, true) ++ c) := by
        simp
      have e3 : a ++ [(i, false)] ++ ((i, true) :: List.replicate K (i, true) ++ c)
          = a ++ [(i, false), (i, !false)] ++ (List.replicate K (i, true) ++ c) := by
        simp
      show Isotopic (n, a ++ (i, false) :: flipF (fun j => P (j + 1))
        (List.replicate (L + M) (i, true) ++ c)) (n, a ++ (List.replicate K (i, true) ++ c))
      rw [e2]
      rw [e3] at h1
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ h2)
    · obtain ⟨K, hK1, hK2⟩ : ∃ K, L + M - 2 * cnt (fun j => P (j + 1)) L = K ∧
          L + 1 + M - 2 * cnt (fun j => P (j + 1)) L = K + 1 :=
        ⟨_, rfl, by omega⟩
      have hK3 : L + 1 + M - 2 * (cnt (fun j => P (j + 1)) L + 0) = K + 1 := by omega
      rw [if_neg h0, if_neg h0]
      first
      | rw [hK3]
      | rw [Nat.add_zero, hK2]
      | simp only [Nat.add_zero, hK2]
      rw [List.replicate_succ]
      have hv1 : Valid n (a ++ [(i, true)] ++ c) :=
        valid_append.mpr ⟨valid_append.mpr ⟨hac.1, valid_single hi⟩, hac.2⟩
      have h1 := ih (fun j => P (j + 1)) hP' M (by omega) (a ++ [(i, true)]) c hv1
      rw [hK1] at h1
      have e2 : a ++ (i, true) :: flipF (fun j => P (j + 1)) (List.replicate (L + M) (i, true) ++ c)
          = a ++ [(i, true)] ++ flipF (fun j => P (j + 1)) (List.replicate (L + M) (i, true) ++ c) := by
        simp
      have e3 : a ++ ((i, true) :: List.replicate K (i, true) ++ c)
          = a ++ [(i, true)] ++ (List.replicate K (i, true) ++ c) := by
        simp
      rw [e2, e3]
      exact h1

theorem cube_term {n i : ℕ} {c : BWord} (h0 : IsKnotWord (twist n i c 0))
    {v : ℕ × BWord → ℚ} (hinv : IsKnotInvariant v) {m b : ℕ} (hmb : m + 1 ≤ b)
    {T : Finset ℕ} (hT : T ⊆ Finset.range (m + 1)) :
    v (n, flipAt T (List.replicate (2 * b + 1) (i, true) ++ c))
      = v (twist n i c (b - T.card)) := by
  have hi : i + 1 < n := twist_hi h0
  have hc : Valid n c := twist_vc h0
  have hTc : T.card ≤ m + 1 := by
    have := Finset.card_le_card hT
    rwa [Finset.card_range] at this
  have hP : ∀ j, m + 1 ≤ j → ¬ j ∈ T := by
    intro j hj hjT
    have := Finset.mem_range.mp (hT hjT)
    omega
  have h := core n i hi (m + 1) (fun j => j ∈ T) hP (2 * b + 1 - (m + 1)) (by omega) [] c
    (by rw [List.nil_append]; exact hc)
  rw [show m + 1 + (2 * b + 1 - (m + 1)) = 2 * b + 1 by omega, cnt_mem hT,
    show 2 * b + 1 - 2 * T.card = 2 * (b - T.card) + 1 by omega] at h
  simp only [List.nil_append] at h
  have hkb := twist_knot h0 b
  have hfst : (flipAt T (List.replicate (2 * b + 1) (i, true) ++ c)).map Prod.fst
      = (List.replicate (2 * b + 1) (i, true) ++ c).map Prod.fst :=
    flipF_fst (fun j => j ∈ T) _
  have hk1 : IsKnotWord (n, flipAt T (List.replicate (2 * b + 1) (i, true) ++ c)) :=
    knot_of_perm hkb (valid_of_fst hfst hkb.2.1) (strandPerm_eq_of_fst hfst)
  exact hinv _ _ hk1 (twist_knot h0 _) h

theorem main : Hypothesis → Result := by
  intro H n i c K h0 hstab k
  have hknot : ∀ j, IsKnotWord (twist n i c j) := twist_knot h0
  apply H _ _ (hknot k) (hknot K)
  intro v hinv m hft
  have hst : ∀ j, K ≤ j → v (twist n i c j) = v (twist n i c K) :=
    fun j hj => hinv _ _ (hknot j) (hknot K) (hstab j hj)
  have hsum : ∀ b, m + 1 ≤ b → ∑ T ∈ (Finset.range (m + 1)).powerset,
      (-1 : ℚ) ^ T.card * v (n, flipAt T (List.replicate (2 * b + 1) (i, true) ++ c)) = 0 := by
    intro b hb
    exact hft (twist n i c b) (hknot b) (Finset.range (m + 1)) (Finset.card_range _)
      (fun j hj => by
        have := Finset.mem_range.mp hj
        show j < (List.replicate (2 * b + 1) (i, true) ++ c).length
        rw [List.length_append, List.length_replicate]
        omega)
  have key : ∀ t j, K ≤ j + t → v (twist n i c j) = v (twist n i c K) := by
    intro t
    induction t with
    | zero => intro j hj; exact hst j (by omega)
    | succ t ih =>
      intro j hj
      have hA := hsum (j + m + 1) (by omega)
      have hB := hsum (K + m + 1) (by omega)
      have hC : ∑ T ∈ (Finset.range (m + 1)).powerset,
          ((-1 : ℚ) ^ T.card * v (n, flipAt T (List.replicate (2 * (j + m + 1) + 1) (i, true) ++ c))
            - (-1 : ℚ) ^ T.card *
              v (n, flipAt T (List.replicate (2 * (K + m + 1) + 1) (i, true) ++ c))) = 0 := by
        rw [Finset.sum_sub_distrib, hA, hB, sub_zero]
      rw [Finset.sum_eq_single (Finset.range (m + 1))] at hC
      · rw [cube_term (m := m) (b := j + m + 1) (T := Finset.range (m + 1)) h0 hinv (by omega)
            (Finset.Subset.refl _),
          cube_term (m := m) (b := K + m + 1) (T := Finset.range (m + 1)) h0 hinv (by omega)
            (Finset.Subset.refl _),
          Finset.card_range, show j + m + 1 - (m + 1) = j by omega,
          hst (K + m + 1 - (m + 1)) (by omega), ← mul_sub] at hC
        rcases mul_eq_zero.mp hC with h | h
        · exact absurd h (pow_ne_zero _ (by norm_num))
        · exact sub_eq_zero.mp h
      · intro T hT hne
        have hTS : T ⊆ Finset.range (m + 1) := Finset.mem_powerset.mp hT
        have hlt : T.card < m + 1 := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩)
          rwa [Finset.card_range] at this
        rw [cube_term (m := m) (b := j + m + 1) h0 hinv (by omega) hTS,
          cube_term (m := m) (b := K + m + 1) h0 hinv (by omega) hTS,
          ih (j + m + 1 - T.card) (by omega), hst (K + m + 1 - T.card) (by omega), sub_self]
      · intro h
        exact absurd (Finset.mem_powerset_self _) h
  exact key K k (by omega)
