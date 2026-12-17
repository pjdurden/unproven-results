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
/-- The closure of `σ_i^(2k) · c` on `n` strands: `c` with `k` full twists inserted
between strands `i` and `i+1`. -/
def twistKnot (n i : ℕ) (c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k) (i, true) ++ c)

/-- Two full-twist families of knots that are isotopic termwise for all large twist
numbers are isotopic termwise for every twist number (in particular at `k = 0`). -/
def Result : Prop :=
  ∀ (n i n' i' : ℕ) (c d : BWord), i + 1 < n → IsKnotWord (n, c) →
    i' + 1 < n' → IsKnotWord (n', d) →
    (∃ K : ℕ, ∀ k, K ≤ k → Isotopic (twistKnot n i c k) (twistKnot n' i' d k)) →
    ∀ k, Isotopic (twistKnot n i c k) (twistKnot n' i' d k)

-- @@ Proof
def twF (i : ℕ) (g : ℕ → Bool) : ℕ → BWord
  | 0 => []
  | K + 1 => twF i g K ++ [(i, g K), (i, true)]

def cntF (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | K + 1 => cntF g K + (if g K then 1 else 0)

def gT (T : Finset ℕ) (r : ℕ) : Bool := decide (2 * r ∉ T)

theorem iso_refl (p : ℕ × BWord) : Isotopic p p := Relation.EqvGen.refl p

theorem iso_trans {p q r : ℕ × BWord} (h1 : Isotopic p q) (h2 : Isotopic q r) :
    Isotopic p r := Relation.EqvGen.trans _ _ _ h1 h2

theorem iso_step {p q : ℕ × BWord} (h : Step p q) : Isotopic p q :=
  Relation.EqvGen.rel _ _ h

theorem valid_append {n : ℕ} {a b : BWord} : Valid n (a ++ b) ↔ Valid n a ∧ Valid n b := by
  unfold Valid
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append.2 (Or.inl hx)),
      fun x hx => h x (List.mem_append.2 (Or.inr hx))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

theorem valid_rep {n i : ℕ} (hi : i + 1 < n) (k : ℕ) :
    Valid n (List.replicate k (i, true)) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact hi

theorem valid_twF {n i : ℕ} (g : ℕ → Bool) (hi : i + 1 < n) : ∀ K, Valid n (twF i g K)
  | 0 => by
    intro x hx
    simp [twF] at hx
  | K + 1 => by
    show Valid n (twF i g K ++ [(i, g K), (i, true)])
    rw [valid_append]
    refine ⟨valid_twF g hi K, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact hi
    · rcases hx with hx | hx
      · rw [hx]; exact hi
      · simp at hx

theorem valid_of_knot {n : ℕ} {c : BWord} (hc : IsKnotWord (n, c)) : Valid n c := by
  unfold IsKnotWord at hc
  exact hc.2.1

theorem rep_succ2 (x : ℕ × Bool) (K : ℕ) :
    List.replicate (2 * (K + 1)) x = List.replicate (2 * K) x ++ [x, x] := by
  first
    | (rw [Nat.mul_add, Nat.mul_one, List.replicate_add] <;> rfl)
    | (show List.replicate (2 * K + 2) x = _; rw [List.replicate_add]; rfl)
    | simp [Nat.mul_add, List.replicate_add]

theorem strandPerm_append (u w : BWord) :
    strandPerm (u ++ w) = strandPerm u * strandPerm w := by
  unfold strandPerm
  rw [List.map_append, List.prod_append]

theorem strandPerm_pair (i : ℕ) (b e : Bool) : strandPerm [(i, b), (i, e)] = 1 := by
  unfold strandPerm
  simp [Equiv.swap_mul_self]

theorem strandPerm_twF (i : ℕ) (g : ℕ → Bool) : ∀ K, strandPerm (twF i g K) = 1
  | 0 => by first | rfl | simp [strandPerm, twF]
  | K + 1 => by
    rw [show twF i g (K + 1) = twF i g K ++ [(i, g K), (i, true)] from rfl,
      strandPerm_append, strandPerm_twF i g K, strandPerm_pair, one_mul]

theorem strandPerm_rep (i : ℕ) : ∀ k, strandPerm (List.replicate (2 * k) (i, true)) = 1
  | 0 => by simp [strandPerm]
  | k + 1 => by
    rw [rep_succ2, strandPerm_append, strandPerm_rep i k, strandPerm_pair, one_mul]

theorem knot_of_prefix {n : ℕ} {u c : BWord} (hu : strandPerm u = 1) (hv : Valid n u)
    (hc : IsKnotWord (n, c)) : IsKnotWord (n, u ++ c) := by
  unfold IsKnotWord at hc ⊢
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨h1, valid_append.2 ⟨hv, h2⟩, ?_⟩
  intro k hk
  obtain ⟨m, hm⟩ := h3 k hk
  refine ⟨m, ?_⟩
  show (strandPerm (u ++ c) ^ m) 0 = k
  rw [strandPerm_append, hu, one_mul]
  exact hm

theorem knot_twist {n i : ℕ} {c : BWord} (hi : i + 1 < n) (hc : IsKnotWord (n, c)) (k : ℕ) :
    IsKnotWord (twistKnot n i c k) :=
  knot_of_prefix (strandPerm_rep i k) (valid_rep hi _) hc

theorem twF_iso {n i : ℕ} (g : ℕ → Bool) (hi : i + 1 < n) :
    ∀ (K : ℕ) (c : BWord), Valid n c →
      Isotopic (n, twF i g K ++ c) (n, List.replicate (2 * cntF g K) (i, true) ++ c)
  | 0, c, _ => by
    have h : List.replicate (2 * cntF g 0) (i, true) ++ c = twF i g 0 ++ c := by
      simp [twF, cntF]
    rw [h]
    exact iso_refl _
  | K + 1, c, hc => by
    have hassoc : twF i g (K + 1) ++ c = twF i g K ++ ([(i, g K), (i, true)] ++ c) := by
      first | rfl | simp [twF, List.append_assoc]
    rw [hassoc]
    cases hg : g K with
    | false =>
      have hstep : Step (n, twF i g K ++ [(i, false), (i, !false)] ++ c) (n, twF i g K ++ c) :=
        Step.cancel n i false (twF i g K) c (valid_append.2 ⟨valid_twF g hi K, hc⟩) hi
      have e1 : twF i g K ++ ([(i, false), (i, true)] ++ c) =
          twF i g K ++ [(i, false), (i, !false)] ++ c := by simp
      have e2 : cntF g (K + 1) = cntF g K := by simp [cntF, hg]
      rw [e1, e2]
      exact iso_trans (iso_step hstep) (twF_iso g hi K c hc)
    | true =>
      have hc' : Valid n ([(i, true), (i, true)] ++ c) :=
        valid_append.2 ⟨valid_rep hi 2, hc⟩
      have h1 := twF_iso g hi K _ hc'
      have e3 : cntF g (K + 1) = cntF g K + 1 := by simp [cntF, hg]
      have e4 : List.replicate (2 * cntF g (K + 1)) (i, true) ++ c =
          List.replicate (2 * cntF g K) (i, true) ++ ([(i, true), (i, true)] ++ c) := by
        rw [e3, rep_succ2, List.append_assoc]
      rw [e4]
      exact h1

theorem flipAt_append (T : Finset ℕ) (l1 l2 : BWord) :
    flipAt T (l1 ++ l2) = flipAt T l1 ++
      l2.mapIdx (fun j x => if j + l1.length ∈ T then (x.1, !x.2) else x) := by
  unfold flipAt
  rw [List.mapIdx_append]

theorem mapIdx_id_of (l : BWord) :
    ∀ f : ℕ → ℕ × Bool → ℕ × Bool, (∀ j x, f j x = x) → l.mapIdx f = l := by
  induction l with
  | nil => intro f _; simp
  | cons a l ih =>
    intro f hf
    rw [List.mapIdx_cons, hf, ih (fun i => f (i + 1)) (fun j x => hf (j + 1) x)]

theorem mapIdx_pair (f : ℕ → ℕ × Bool → ℕ × Bool) (x y : ℕ × Bool) :
    List.mapIdx f [x, y] = [f 0 x, f 1 y] := by
  first | rfl | simp [List.mapIdx_cons]

theorem flipRep (T : Finset ℕ) (i : ℕ) (hT : ∀ t ∈ T, t % 2 = 0) :
    ∀ K, flipAt T (List.replicate (2 * K) (i, true)) = twF i (gT T) K
  | 0 => by simp [flipAt, twF]
  | K + 1 => by
    rw [rep_succ2, flipAt_append, flipRep T i hT K, List.length_replicate, mapIdx_pair]
    show twF i (gT T) K ++ _ = twF i (gT T) K ++ [(i, gT T K), (i, true)]
    congr 1
    have hodd1 : 1 + 2 * K ∉ T := fun h => by have := hT _ h; omega
    have hodd2 : 2 * K + 1 ∉ T := fun h => by have := hT _ h; omega
    by_cases h0 : 2 * K ∈ T
    · simp [gT, h0, hodd1, hodd2]
    · simp [gT, h0, hodd1, hodd2]

theorem flipTwist (T : Finset ℕ) (i K : ℕ) (c : BWord)
    (hT : ∀ t ∈ T, t % 2 = 0 ∧ t < 2 * K) :
    flipAt T (List.replicate (2 * K) (i, true) ++ c) = twF i (gT T) K ++ c := by
  rw [flipAt_append, flipRep T i (fun t ht => (hT t ht).1) K, List.length_replicate]
  congr 1
  apply mapIdx_id_of
  intro j x
  have hj : j + 2 * K ∉ T := fun h => by have := (hT _ h).2; omega
  first | rw [if_neg hj] | simp [hj]

theorem cnt_card (T : Finset ℕ) (hT : ∀ t ∈ T, t % 2 = 0) :
    ∀ K, cntF (gT T) K + (T.filter (· < 2 * K)).card = K
  | 0 => by
    first
      | simp [cntF]
      | (rw [show T.filter (· < 2 * 0) = ∅ from
            Finset.filter_false_of_mem (fun t _ => by omega)]
         simp [cntF])
  | K + 1 => by
    have ih := cnt_card T hT K
    by_cases h0 : 2 * K ∈ T
    · have hset : T.filter (· < 2 * (K + 1)) = insert (2 * K) (T.filter (· < 2 * K)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ht, hlt⟩
          by_cases hte : t = 2 * K
          · exact Or.inl hte
          · have := hT t ht
            exact Or.inr ⟨ht, by omega⟩
        · rintro (hte | ⟨ht, hlt⟩)
          · subst hte
            exact ⟨h0, by omega⟩
          · exact ⟨ht, by omega⟩
      have hnot : 2 * K ∉ T.filter (· < 2 * K) := by simp
      have hc : cntF (gT T) (K + 1) = cntF (gT T) K := by simp [cntF, gT, h0]
      rw [hset]
      first
        | rw [Finset.card_insert_of_not_mem hnot]
        | rw [Finset.card_insert_of_notMem hnot]
        | rw [Finset.card_insert_eq_ite, if_neg hnot]
      rw [hc]
      omega
    · have hset : T.filter (· < 2 * (K + 1)) = T.filter (· < 2 * K) := by
        ext t
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ht, hlt⟩
          have := hT t ht
          have hte : t ≠ 2 * K := fun h => h0 (by rw [← h]; exact ht)
          exact ⟨ht, by omega⟩
        · rintro ⟨ht, hlt⟩
          exact ⟨ht, by omega⟩
      have hc : cntF (gT T) (K + 1) = cntF (gT T) K + 1 := by simp [cntF, gT, h0]
      rw [hset, hc]
      omega

theorem v_flip {v : ℕ × BWord → ℚ} (hv : IsKnotInvariant v) {n i : ℕ} {c : BWord}
    (hi : i + 1 < n) (hc : IsKnotWord (n, c)) (K : ℕ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t % 2 = 0 ∧ t < 2 * K) :
    v (n, flipAt T (List.replicate (2 * K) (i, true) ++ c)) =
      v (twistKnot n i c (cntF (gT T) K)) := by
  rw [flipTwist T i K c hT]
  exact hv _ _ (knot_of_prefix (strandPerm_twF i (gT T) K) (valid_twF (gT T) hi K) hc)
    (knot_twist hi hc _) (twF_iso (gT T) hi K c (valid_of_knot hc))

theorem step_down {v : ℕ × BWord → ℚ} (hv : IsKnotInvariant v) {m : ℕ}
    (hm : IsFiniteType v m) {n i n' i' : ℕ} {c d : BWord} (hi : i + 1 < n)
    (hc : IsKnotWord (n, c)) (hi' : i' + 1 < n') (hd : IsKnotWord (n', d)) (k : ℕ)
    (hup : ∀ j, k < j → v (twistKnot n i c j) = v (twistKnot n' i' d j)) :
    v (twistKnot n i c k) = v (twistKnot n' i' d k) := by
  obtain ⟨K, hK⟩ : ∃ K, K = k + m + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range (m + 1)).image (fun r => 2 * r) :=
    ⟨_, rfl⟩
  have hSmem : ∀ t ∈ S, t % 2 = 0 ∧ t < 2 * K := by
    intro t ht
    rw [hS, Finset.mem_image] at ht
    obtain ⟨r, hr, hrt⟩ := ht
    have hr' := Finset.mem_range.1 hr
    have hrt' : 2 * r = t := hrt
    constructor <;> omega
  have hinj : Function.Injective (fun r : ℕ => 2 * r) := fun a b h => by
    have h' : 2 * a = 2 * b := h
    omega
  have hScard : S.card = m + 1 := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hTmem : ∀ T ∈ S.powerset, ∀ t ∈ T, t % 2 = 0 ∧ t < 2 * K :=
    fun T hT t ht => hSmem t (Finset.mem_powerset.1 hT ht)
  have hcnt : ∀ T ∈ S.powerset, cntF (gT T) K + T.card = K := by
    intro T hT
    have hsub := Finset.mem_powerset.1 hT
    have h := cnt_card T (fun t ht => (hSmem t (hsub ht)).1) K
    rwa [Finset.filter_true_of_mem (fun t ht => (hSmem t (hsub ht)).2)] at h
  have hpos : ∀ (n0 i0 : ℕ) (c0 : BWord), ∀ j ∈ S, j < (twistKnot n0 i0 c0 K).2.length := by
    intro n0 i0 c0 j hj
    have := (hSmem j hj).2
    show j < (List.replicate (2 * K) (i0, true) ++ c0).length
    rw [List.length_append, List.length_replicate]
    omega
  have h1 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      v (n, flipAt T (List.replicate (2 * K) (i, true) ++ c)) = 0 :=
    hm (twistKnot n i c K) (knot_twist hi hc K) S hScard (hpos n i c)
  have h2 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      v (n', flipAt T (List.replicate (2 * K) (i', true) ++ d)) = 0 :=
    hm (twistKnot n' i' d K) (knot_twist hi' hd K) S hScard (hpos n' i' d)
  have h1' : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      v (twistKnot n i c (cntF (gT T) K)) = 0 := by
    have e : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (twistKnot n i c (cntF (gT T) K)) =
        ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
          v (n, flipAt T (List.replicate (2 * K) (i, true) ++ c)) :=
      Finset.sum_congr rfl (fun T hT => by rw [v_flip hv hi hc K T (hTmem T hT)])
    rw [e]
    exact h1
  have h2' : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      v (twistKnot n' i' d (cntF (gT T) K)) = 0 := by
    have e : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (twistKnot n' i' d (cntF (gT T) K)) =
        ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
          v (n', flipAt T (List.replicate (2 * K) (i', true) ++ d)) :=
      Finset.sum_congr rfl (fun T hT => by rw [v_flip hv hi' hd K T (hTmem T hT)])
    rw [e]
    exact h2
  have hF : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      (v (twistKnot n i c (cntF (gT T) K)) - v (twistKnot n' i' d (cntF (gT T) K))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h1', h2', sub_self]
  have hzero : ∀ T ∈ S.powerset, T ≠ S → (-1 : ℚ) ^ T.card *
      (v (twistKnot n i c (cntF (gT T) K)) - v (twistKnot n' i' d (cntF (gT T) K))) = 0 := by
    intro T hT hne
    have hsub := Finset.mem_powerset.1 hT
    have hle : T.card ≤ m := by
      by_contra hlt
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hc1 := hcnt T hT
    rw [hup (cntF (gT T) K) (by omega), sub_self, mul_zero]
  have hsingle : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      (v (twistKnot n i c (cntF (gT T) K)) - v (twistKnot n' i' d (cntF (gT T) K))) =
      (-1 : ℚ) ^ S.card *
      (v (twistKnot n i c (cntF (gT S) K)) - v (twistKnot n' i' d (cntF (gT S) K))) :=
    Finset.sum_eq_single_of_mem S (Finset.mem_powerset_self S) hzero
  have hcS : cntF (gT S) K = k := by
    have := hcnt S (Finset.mem_powerset_self S)
    omega
  rw [hsingle, hcS] at hF
  rcases mul_eq_zero.1 hF with h | h
  · exact absurd h (pow_ne_zero _ (by norm_num))
  · exact sub_eq_zero.1 h

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  rintro n i n' i' c d hi hc hi' hd ⟨K0, hK0⟩ k
  refine H _ _ (knot_twist hi hc k) (knot_twist hi' hd k) ?_
  intro v hv m hm
  have key : ∀ e k, K0 ≤ k + e → v (twistKnot n i c k) = v (twistKnot n' i' d k) := by
    intro e
    induction e with
    | zero =>
      intro k hk
      exact hv _ _ (knot_twist hi hc k) (knot_twist hi' hd k) (hK0 k (by omega))
    | succ e ih =>
      intro k hk
      exact step_down hv hm hi hc hi' hd k (fun j hj => ih j (by omega))
  exact key K0 k (by omega)
