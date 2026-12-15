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
/-- There is one universal sequence `u` of finite type knot invariants such that every knot
is seen by only finitely many of them, and every rational knot invariant `f` is the sum of a
series `∑ c k * u k` with unique coefficients (normalized to `0` where `u k` is identically
zero). -/
def Result : Prop :=
  ∃ u : ℕ → ℕ × BWord → ℚ,
    (∀ k, IsKnotInvariant (u k) ∧ ∃ m, IsFiniteType (u k) m) ∧
    (∀ p, IsKnotWord p → {k : ℕ | u k p ≠ 0}.Finite) ∧
    ∀ f : ℕ × BWord → ℚ, IsKnotInvariant f →
      ∃! c : ℕ → ℚ, (∀ k, u k = 0 → c k = 0) ∧
        ∀ p, IsKnotWord p → f p = ∑ᶠ k, c k * u k p

-- @@ Proof
/-! Step 1: crossing changes. -/

theorem flip_length (A : Finset ℕ) (w : BWord) : (flipAt A w).length = w.length := by
  simp [flipAt]

theorem flip_fst (A : Finset ℕ) (w : BWord) :
    (flipAt A w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem?
  intro j
  simp only [flipAt, List.getElem?_map, List.getElem?_mapIdx]
  cases w[j]? with
  | none => simp
  | some x => by_cases h : j ∈ A <;> simp [h]

theorem flip_flip {A T : Finset ℕ} (h : Disjoint A T) (w : BWord) :
    flipAt (A ∪ T) w = flipAt T (flipAt A w) := by
  apply List.ext_getElem?
  intro j
  simp only [flipAt, List.getElem?_mapIdx]
  cases w[j]? with
  | none => simp
  | some x =>
    by_cases hA : j ∈ A
    · have hT : j ∉ T := fun hT => Finset.disjoint_left.1 h hA hT
      simp [hA, hT]
    · by_cases hT : j ∈ T <;> simp [hA, hT]

theorem valid_flip {n : ℕ} (A : Finset ℕ) {w : BWord} (h : Valid n w) :
    Valid n (flipAt A w) := by
  intro x hx
  have h1 : x.1 ∈ (flipAt A w).map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [flip_fst] at h1
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h1
  have h2 := h y hy
  omega

theorem strandPerm_flip (A : Finset ℕ) (w : BWord) :
    strandPerm (flipAt A w) = strandPerm w := by
  have key : ∀ l : BWord,
      strandPerm l = ((l.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
    intro l
    unfold strandPerm
    rw [List.map_map]
    rfl
  rw [key (flipAt A w), key w, flip_fst]

theorem knot_flip {n : ℕ} {w : BWord} (A : Finset ℕ) (h : IsKnotWord (n, w)) :
    IsKnotWord (n, flipAt A w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, valid_flip A h2, ?_⟩
  intro k hk
  obtain ⟨m, hm⟩ := h3 k hk
  refine ⟨m, ?_⟩
  show ((strandPerm (flipAt A w)) ^ m) 0 = k
  rw [strandPerm_flip]
  exact hm

/-! Step 2: alternating sums and products. -/

/-- Alternating sum over the subsets of `S`. -/
def alt (F : Finset ℕ → ℚ) (S : Finset ℕ) : ℚ :=
  ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * F T

theorem alt_insert (F : Finset ℕ → ℚ) {i : ℕ} {S : Finset ℕ} (h : i ∉ S) :
    alt F (insert i S) = alt (fun T => F T - F (insert i T)) S := by
  unfold alt
  rw [Finset.sum_powerset_insert h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hi : i ∉ T := fun h' => h (Finset.mem_powerset.1 hT h')
  have hc : (insert i T).card = T.card + 1 := by simp [hi]
  rw [hc, pow_succ]
  ring

theorem alt_congr {F G : Finset ℕ → ℚ} {S : Finset ℕ} (h : ∀ T, T ⊆ S → F T = G T) :
    alt F S = alt G S := by
  unfold alt
  apply Finset.sum_congr rfl
  intro T hT
  rw [h T (Finset.mem_powerset.1 hT)]

theorem alt_zero {F : Finset ℕ → ℚ} {S : Finset ℕ} (h : ∀ T, T ⊆ S → F T = 0) :
    alt F S = 0 := by
  unfold alt
  apply Finset.sum_eq_zero
  intro T hT
  rw [h T (Finset.mem_powerset.1 hT), mul_zero]

theorem alt_add (F G : Finset ℕ → ℚ) (S : Finset ℕ) :
    alt (fun T => F T + G T) S = alt F S + alt G S := by
  unfold alt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring

theorem alt_const (d : ℚ) {S : Finset ℕ} (h : S.Nonempty) : alt (fun _ => d) S = 0 := by
  obtain ⟨i, hi⟩ := h
  have hn : i ∉ S.erase i := by simp
  have h1 := alt_insert (fun _ => d) hn
  rw [Finset.insert_erase hi] at h1
  refine h1.trans ?_
  exact alt_zero fun T _ => sub_self d

/-- All alternating sums over `a` positions inside `S`, at any base point, vanish. -/
def Low (a : ℕ) (S : Finset ℕ) (F : Finset ℕ → ℚ) : Prop :=
  ∀ A R : Finset ℕ, Disjoint A R → A ⊆ S → R ⊆ S → R.card = a →
    alt (fun T => F (A ∪ T)) R = 0

theorem low_zero {S : Finset ℕ} {F : Finset ℕ → ℚ} (h : Low 0 S F) (T : Finset ℕ)
    (hT : T ⊆ S) : F T = 0 := by
  have h1 := h T ∅ (Finset.disjoint_empty_right T) hT (Finset.empty_subset S)
    Finset.card_empty
  simpa [alt] using h1

theorem low_sub {a i : ℕ} {S : Finset ℕ} {F : Finset ℕ → ℚ} (h : Low a (insert i S) F) :
    Low a S F := by
  intro A R hd hA hR hc
  exact h A R hd (hA.trans (Finset.subset_insert i S)) (hR.trans (Finset.subset_insert i S)) hc

theorem low_shift {a i : ℕ} {S : Finset ℕ} {F : Finset ℕ → ℚ} (hi : i ∉ S)
    (h : Low a (insert i S) F) : Low a S (fun T => F (insert i T)) := by
  intro A R hd hA hR hc
  have h1 := h (insert i A) R
    (Finset.disjoint_insert_left.2 ⟨fun h' => hi (hR h'), hd⟩)
    (Finset.insert_subset_insert i hA) (hR.trans (Finset.subset_insert i S)) hc
  simpa only [Finset.insert_union] using h1

theorem low_diff {a i : ℕ} {S : Finset ℕ} {F : Finset ℕ → ℚ} (hi : i ∉ S)
    (h : Low (a + 1) (insert i S) F) : Low a S (fun T => F T - F (insert i T)) := by
  intro A R hd hA hR hc
  have hiR : i ∉ R := fun h' => hi (hR h')
  have hcard : (insert i R).card = a + 1 := by simp [hiR, hc]
  have h1 := h A (insert i R)
    (Finset.disjoint_insert_right.2 ⟨fun h' => hi (hA h'), hd⟩)
    (hA.trans (Finset.subset_insert i S)) (Finset.insert_subset_insert i hR) hcard
  have h2 := (alt_insert (fun T => F (A ∪ T)) hiR).symm.trans h1
  simpa only [Finset.union_insert] using h2

theorem mul_zero_left {S : Finset ℕ} {F G : Finset ℕ → ℚ} (h : Low 0 S F) :
    alt (fun T => F T * G T) S = 0 := by
  apply alt_zero
  intro T hT
  show F T * G T = 0
  rw [low_zero h T hT, zero_mul]

theorem mul_zero_right {S : Finset ℕ} {F G : Finset ℕ → ℚ} (h : Low 0 S G) :
    alt (fun T => F T * G T) S = 0 := by
  apply alt_zero
  intro T hT
  show F T * G T = 0
  rw [low_zero h T hT, mul_zero]

/-- The discrete Leibniz rule, iterated. -/
theorem low_mul (S : Finset ℕ) : ∀ (a b : ℕ) (F G : Finset ℕ → ℚ),
    Low a S F → Low b S G → a + b = S.card + 1 → alt (fun T => F T * G T) S = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b F G hF hG hab
    rw [Finset.card_empty] at hab
    have h0 : a = 0 ∨ b = 0 := by omega
    rcases h0 with h0 | h0
    · subst h0
      exact mul_zero_left hF
    · subst h0
      exact mul_zero_right hG
  | insert i S hi ih =>
    intro a b F G hF hG hab
    have hc : (insert i S).card = S.card + 1 := by simp [hi]
    rw [hc] at hab
    rcases a with _ | a
    · exact mul_zero_left hF
    rcases b with _ | b
    · exact mul_zero_right hG
    have e1 : alt (fun T => (F T - F (insert i T)) * G T) S = 0 :=
      ih a (b + 1) (fun T => F T - F (insert i T)) G (low_diff hi hF) (low_sub hG) (by omega)
    have e2 : alt (fun T => F (insert i T) * (G T - G (insert i T))) S = 0 :=
      ih (a + 1) b (fun T => F (insert i T)) (fun T => G T - G (insert i T))
        (low_shift hi hF) (low_diff hi hG) (by omega)
    have e3 : alt (fun T => F T * G T - F (insert i T) * G (insert i T)) S
        = alt (fun T => (F T - F (insert i T)) * G T
            + F (insert i T) * (G T - G (insert i T))) S := by
      apply alt_congr
      intro T _
      show F T * G T - F (insert i T) * G (insert i T)
        = (F T - F (insert i T)) * G T + F (insert i T) * (G T - G (insert i T))
      ring
    refine (alt_insert (fun T => F T * G T) hi).trans ?_
    refine e3.trans ?_
    refine (alt_add (fun T => (F T - F (insert i T)) * G T)
      (fun T => F (insert i T) * (G T - G (insert i T))) S).trans ?_
    rw [e1, e2, add_zero]

theorem ft_low {v : ℕ × BWord → ℚ} {m : ℕ} (hv : IsFiniteType v m) {n : ℕ} {w : BWord}
    (hp : IsKnotWord (n, w)) (S : Finset ℕ) (hS : ∀ j ∈ S, j < w.length) :
    Low (m + 1) S (fun T => v (n, flipAt T w)) := by
  intro A R hd hA hR hc
  have hl : ∀ j ∈ R, j < (flipAt A w).length := by
    intro j hj
    rw [flip_length]
    exact hS j (hR hj)
  have h := hv (n, flipAt A w) (knot_flip A hp) R hc hl
  have e : alt (fun T => v (n, flipAt (A ∪ T) w)) R
      = alt (fun T => v (n, flipAt T (flipAt A w))) R := by
    apply alt_congr
    intro T hT
    show v (n, flipAt (A ∪ T) w) = v (n, flipAt T (flipAt A w))
    rw [flip_flip (Finset.disjoint_of_subset_right hT hd) w]
  exact e.trans h

theorem ft_mul {v w : ℕ × BWord → ℚ} {m n : ℕ} (hv : IsFiniteType v m)
    (hw : IsFiniteType w n) : IsFiniteType (fun p => v p * w p) (m + n) := by
  rintro ⟨k, x⟩ hp S hS hl
  have h := low_mul S (m + 1) (n + 1) (fun T => v (k, flipAt T x))
    (fun T => w (k, flipAt T x)) (ft_low hv hp S hl) (ft_low hw hp S hl) (by omega)
  exact h

theorem ft_const (d : ℚ) (m : ℕ) : IsFiniteType (fun _ => d) m := by
  intro p _ S hS _
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  exact alt_const d hne

theorem ft_affine {v : ℕ × BWord → ℚ} {m : ℕ} (hv : IsFiniteType v m) (c d : ℚ) :
    IsFiniteType (fun p => c * (v p - d)) m := by
  rintro ⟨k, x⟩ hp S hS hl
  have h : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (k, flipAt T x) = 0 :=
    hv (k, x) hp S hS hl
  have h0 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * d = 0 :=
    ft_const d m (k, x) hp S hS hl
  have e : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * (c * (v (k, flipAt T x) - d))
      = c * (∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (k, flipAt T x))
        - c * (∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * d) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    ring
  show ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * (c * (v (k, flipAt T x) - d)) = 0
  rw [e, h, h0]
  ring

/-! Step 3: separation, the only use of the hypothesis. -/

theorem sep (H : Hypothesis) {p q : ℕ × BWord} (hp : IsKnotWord p) (hq : IsKnotWord q)
    (hn : ¬ Isotopic p q) :
    ∃ (v : ℕ × BWord → ℚ) (m : ℕ), IsKnotInvariant v ∧ IsFiniteType v m ∧ v p ≠ v q := by
  by_contra hc
  apply hn
  apply H p q hp hq
  intro v hv m hm
  by_contra hne
  exact hc ⟨v, m, hv, hm, hne⟩

/-! Step 4: bump invariants. -/

theorem bump (H : Hypothesis) (e : ℕ → ℕ × BWord) {q : ℕ × BWord} (hq : IsKnotWord q) :
    ∀ k : ℕ, (∀ j, j < k → IsKnotWord (e j) → ¬ Isotopic q (e j)) →
      ∃ (u : ℕ × BWord → ℚ) (m : ℕ), IsKnotInvariant u ∧ IsFiniteType u m ∧ u q = 1 ∧
        ∀ j, j < k → IsKnotWord (e j) → u (e j) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => 1, 0, fun _ _ _ _ _ => rfl, ft_const 1 0, rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro h
    obtain ⟨u, m, hu, hm, h1, h0⟩ := ih fun j hj => h j (by omega)
    by_cases hk : IsKnotWord (e k)
    · obtain ⟨v, n, hv, hn, hne⟩ := sep H hq hk (h k (by omega) hk)
      refine ⟨fun p => u p * ((v q - v (e k))⁻¹ * (v p - v (e k))), m + n, ?_,
        ft_mul hm (ft_affine hn _ _), ?_, ?_⟩
      · intro a b ha hb hab
        show u a * ((v q - v (e k))⁻¹ * (v a - v (e k)))
          = u b * ((v q - v (e k))⁻¹ * (v b - v (e k)))
        have hua : u a = u b := hu a b ha hb hab
        have hva : v a = v b := hv a b ha hb hab
        exact congrArg₂ (fun s t : ℚ => s * ((v q - v (e k))⁻¹ * (t - v (e k)))) hua hva
      · show u q * ((v q - v (e k))⁻¹ * (v q - v (e k))) = 1
        rw [h1, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_mul]
      · intro j hj hkj
        show u (e j) * ((v q - v (e k))⁻¹ * (v (e j) - v (e k))) = 0
        have hj' : j < k ∨ j = k := by omega
        rcases hj' with hj' | hj'
        · rw [h0 j hj' hkj, zero_mul]
        · rw [hj', sub_self, mul_zero, mul_zero]
    · refine ⟨u, m, hu, hm, h1, ?_⟩
      intro j hj hkj
      have hj' : j < k ∨ j = k := by omega
      rcases hj' with hj' | hj'
      · exact h0 j hj' hkj
      · rw [hj'] at hkj
        exact absurd hkj hk

/-! Step 5: the triangular sequence. -/

theorem triangular (H : Hypothesis) (e : ℕ → ℕ × BWord) (k : ℕ) :
    ∃ u : ℕ × BWord → ℚ, (IsKnotInvariant u ∧ ∃ m, IsFiniteType u m) ∧
      (∀ j, j < k → IsKnotWord (e j) → u (e j) = 0) ∧
      ((u = 0 ∧ (IsKnotWord (e k) →
          ∃ j, j < k ∧ IsKnotWord (e j) ∧ Isotopic (e k) (e j))) ∨
        (IsKnotWord (e k) ∧ u (e k) = 1)) := by
  by_cases hk : IsKnotWord (e k) ∧
      ∀ j, j < k → IsKnotWord (e j) → ¬ Isotopic (e k) (e j)
  · obtain ⟨u, m, hu, hm, h1, h0⟩ := bump H e hk.1 k hk.2
    exact ⟨u, ⟨hu, m, hm⟩, h0, Or.inr ⟨hk.1, h1⟩⟩
  · refine ⟨0, ⟨fun _ _ _ _ _ => rfl, 0, ?_⟩, fun _ _ _ => rfl, Or.inl ⟨rfl, ?_⟩⟩
    · intro p _ S _ _
      apply Finset.sum_eq_zero
      intro T _
      simp
    · intro hk'
      by_contra hc
      exact hk ⟨hk', fun j hj hkj hi => hc ⟨j, hj, hkj, hi⟩⟩

theorem fin_eval {u : ℕ → ℕ × BWord → ℚ} {e : ℕ → ℕ × BWord}
    (htri : ∀ i k, k < i → IsKnotWord (e k) → u i (e k) = 0) {k : ℕ}
    (hk : IsKnotWord (e k)) (c : ℕ → ℚ) :
    (∑ᶠ i, c i * u i (e k))
      = (∑ i ∈ Finset.range k, c i * u i (e k)) + c k * u k (e k) := by
  refine Eq.trans ?_ (Finset.sum_range_succ (fun i => c i * u i (e k)) k)
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hn
  refine Function.mem_support.1 hi ?_
  have hki : k < i := by
    by_contra hh
    exact hn (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
  show c i * u i (e k) = 0
  rw [htri i k hki hk, mul_zero]

/-! Step 6: the recursive solution of the triangular system. -/

/-- Coefficients solving a triangular system with diagonal entries `0` or `1`. -/
def coef (d : ℕ → ℚ) (a : ℕ → ℕ → ℚ) (k : ℕ) : ℚ :=
  a k k * (d k - ∑ j : Fin k, coef d a j * a j k)

theorem coef_eq (d : ℕ → ℚ) (a : ℕ → ℕ → ℚ) (k : ℕ) :
    coef d a k = a k k * (d k - ∑ j ∈ Finset.range k, coef d a j * a j k) := by
  rw [coef, Finset.sum_range]

theorem main : Hypothesis → Result := by
  intro H
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × BWord)
  choose u hP using triangular H e
  have hu : ∀ k, IsKnotInvariant (u k) ∧ ∃ m, IsFiniteType (u k) m := fun k => (hP k).1
  have htri : ∀ i k, k < i → IsKnotWord (e k) → u i (e k) = 0 :=
    fun i k hik hk => (hP i).2.1 k hik hk
  refine ⟨u, hu, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, rfl⟩ := he p
    refine (Set.finite_Iic k).subset ?_
    intro i hi
    have hi' : u i (e k) ≠ 0 := hi
    by_contra hn
    have hki : k < i := by
      by_contra hh
      exact hn (Set.mem_Iic.2 (by omega))
    exact hi' (htri i k hki hp)
  · intro f hf
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, ∀ k, c k = u k (e k) *
        (f (e k) - ∑ j ∈ Finset.range k, c j * u j (e k)) :=
      ⟨coef (fun k => f (e k)) (fun i k => u i (e k)),
        fun k => coef_eq (fun k => f (e k)) (fun i k => u i (e k)) k⟩
    have hc0 : ∀ k, u k = 0 → c k = 0 := by
      intro k hk
      have hz : u k (e k) = 0 := congrFun hk (e k)
      rw [hc k, hz, zero_mul]
    have hval : ∀ k, IsKnotWord (e k) → f (e k) = ∑ᶠ i, c i * u i (e k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases (hP k).2.2 with ⟨_, hex⟩ | ⟨_, h1⟩
        · obtain ⟨j, hj, hkj, hiso⟩ := hex hk
          have s1 : f (e k) = f (e j) := hf _ _ hk hkj hiso
          have s2 : (∑ᶠ i, c i * u i (e k)) = ∑ᶠ i, c i * u i (e j) := by
            apply finsum_congr
            intro i
            rw [(hu i).1 _ _ hk hkj hiso]
          exact s1.trans ((ih j hj hkj).trans s2.symm)
        · have s1 := fin_eval htri hk c
          have s2 := hc k
          rw [h1] at s1 s2
          rw [s1, s2]
          ring
    refine ⟨c, ⟨hc0, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨k, rfl⟩ := he p
      exact hval k hp
    · rintro c' ⟨h0', h'⟩
      funext k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases (hP k).2.2 with ⟨hz, _⟩ | ⟨hk, h1⟩
        · rw [h0' k hz, hc0 k hz]
        · have a1 := h' (e k) hk
          have b1 := hval k hk
          rw [fin_eval htri hk c', h1] at a1
          rw [fin_eval htri hk c, h1] at b1
          have s : (∑ j ∈ Finset.range k, c' j * u j (e k))
              = ∑ j ∈ Finset.range k, c j * u j (e k) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [ih j (Finset.mem_range.1 hj)]
          rw [s] at a1
          linarith

/-- The converse: the expansion theorem gives back the classification of knots. -/
theorem reverse : Result → Hypothesis := by
  classical
  rintro ⟨u, hu, _, hf⟩
  intro p q hp hq hall
  have hinv : IsKnotInvariant (fun r => if Isotopic p r then (1 : ℚ) else 0) := by
    intro a b _ _ hab
    show (if Isotopic p a then (1 : ℚ) else 0) = if Isotopic p b then (1 : ℚ) else 0
    by_cases h : Isotopic p a
    · have hb : Isotopic p b := Relation.EqvGen.trans _ _ _ h hab
      rw [if_pos h, if_pos hb]
    · have hb : ¬ Isotopic p b := fun x =>
        h (Relation.EqvGen.trans _ _ _ x (Relation.EqvGen.symm _ _ hab))
      rw [if_neg h, if_neg hb]
  obtain ⟨c, ⟨_, hc⟩, _⟩ := hf _ hinv
  have h1 := hc p hp
  have h2 := hc q hq
  have e : (∑ᶠ k, c k * u k p) = ∑ᶠ k, c k * u k q := by
    apply finsum_congr
    intro k
    obtain ⟨m, hm⟩ := (hu k).2
    rw [hall (u k) (hu k).1 m hm]
  have h3 : (if Isotopic p p then (1 : ℚ) else 0) = if Isotopic p q then (1 : ℚ) else 0 :=
    h1.trans (e.trans h2.symm)
  by_contra hn
  have hpp : Isotopic p p := Relation.EqvGen.refl p
  rw [if_pos hpp, if_neg hn] at h3
  exact one_ne_zero h3
