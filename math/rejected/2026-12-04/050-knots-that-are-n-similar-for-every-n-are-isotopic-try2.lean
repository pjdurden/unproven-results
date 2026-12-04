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
/-- `n`-similarity (in the sense of Ohyama), read on one braid diagram `p`: there are `n`
pairwise disjoint nonempty sets of crossings `C 0, ..., C (n-1)` of `p` such that changing
the crossings in any nonempty union of them gives a braid whose closure is isotopic to `q`. -/
def NSimilar (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ C : ℕ → Finset ℕ, (∀ i < n, (C i).Nonempty) ∧
    (∀ i < n, ∀ j < n, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ i < n, ∀ x ∈ C i, x < p.2.length) ∧
    ∀ I ⊆ Finset.range n, I.Nonempty → Isotopic (p.1, flipAt (I.biUnion C) p.2) q

/-- If the knot `K` is `n`-similar to the knot `K'` for every `n` (the diagram may depend
on `n`), then `K` and `K'` are isotopic. -/
def Result : Prop :=
  ∀ K K' : ℕ × BWord, IsKnotWord K → IsKnotWord K' →
    (∀ n : ℕ, ∃ D : ℕ × BWord, Isotopic D K ∧ IsKnotWord D ∧ NSimilar n D K') →
    Isotopic K K'

-- @@ Proof
lemma length_flipAt (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    simp [flipAt]

lemma flipAt_flipAt (Y T : Finset ℕ) (w : BWord) :
    flipAt T (flipAt Y w) = flipAt (symmDiff Y T) w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hT : j ∈ T <;> by_cases hY : j ∈ Y <;>
      simp [flipAt, hT, hY, Finset.mem_symmDiff]

lemma map_fst_flipAt (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hT : j ∈ T <;> simp [flipAt, hT]

lemma valid_flipAt {n : ℕ} {w : BWord} (T : Finset ℕ) (h : Valid n w) :
    Valid n (flipAt T w) := by
  unfold Valid at h ⊢
  intro x hx
  have h1 : x.1 ∈ (flipAt T w).map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [map_fst_flipAt] at h1
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h1
  rw [← hyx]
  exact h y hy

lemma strandPerm_flipAt (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  have h : ∀ u : BWord,
      strandPerm u = ((u.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
    intro u
    unfold strandPerm
    rw [List.map_map]
    rfl
  rw [h, h, map_fst_flipAt]

lemma isKnotWord_flipAt {p : ℕ × BWord} (T : Finset ℕ) (h : IsKnotWord p) :
    IsKnotWord (p.1, flipAt T p.2) := by
  refine ⟨h.1, valid_flipAt T h.2.1, fun k hk => ?_⟩
  obtain ⟨m, hm⟩ := h.2.2 k hk
  refine ⟨m, ?_⟩
  show (strandPerm (flipAt T p.2) ^ m) 0 = k
  rw [strandPerm_flipAt]
  exact hm

lemma sd_empty_right (Y : Finset ℕ) : symmDiff Y ∅ = Y := by
  ext x; simp [Finset.mem_symmDiff]

lemma sd_empty_left (Y : Finset ℕ) : symmDiff ∅ Y = Y := by
  ext x; simp [Finset.mem_symmDiff]

lemma sd_eq_union {A B : Finset ℕ} (h : Disjoint A B) : symmDiff A B = A ∪ B := by
  ext x
  have hx : x ∈ A → x ∉ B := fun hA => Finset.disjoint_left.1 h hA
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  tauto

lemma sd_right_comm (A B E : Finset ℕ) :
    symmDiff (symmDiff A B) E = symmDiff (symmDiff A E) B := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

lemma sd_insert {c : ℕ} {D : Finset ℕ} (hc : c ∉ D) (Y : Finset ℕ) :
    symmDiff Y (insert c D) = symmDiff (symmDiff Y {c}) D := by
  ext x
  by_cases hx : x = c
  · rw [hx]
    by_cases hy : c ∈ Y <;> simp [Finset.mem_symmDiff, hy, hc]
  · by_cases hy : x ∈ Y <;> by_cases hd : x ∈ D <;>
      simp [Finset.mem_symmDiff, hx, hy, hd]

lemma sd_insert' {c : ℕ} {T : Finset ℕ} (hc : c ∉ T) (Y : Finset ℕ) :
    symmDiff Y (insert c T) = symmDiff (symmDiff Y T) {c} := by
  rw [sd_insert hc, sd_right_comm]

/-- `h` has order `< k` away from the used positions `R`, inside the positions `U`. -/
def OrdLT (U R : Finset ℕ) (k : ℕ) (h : Finset ℕ → ℚ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ U → Disjoint S R → S.card = k → ∀ Y : Finset ℕ,
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * h (symmDiff Y T) = 0

/-- Difference of `h` across the block `D`. -/
def ddiff (D : Finset ℕ) (h : Finset ℕ → ℚ) (Y : Finset ℕ) : ℚ :=
  h Y - h (symmDiff Y D)

lemma OrdLT_mono {U R R' : Finset ℕ} {k : ℕ} {h : Finset ℕ → ℚ} (hR : R ⊆ R')
    (H : OrdLT U R k h) : OrdLT U R' k h := by
  intro S hSU hSR hc Y
  exact H S hSU
    (Finset.disjoint_left.2 fun x hx hxR => Finset.disjoint_left.1 hSR hx (hR hxR)) hc Y

lemma OrdLT_add {U R : Finset ℕ} {k : ℕ} {h1 h2 : Finset ℕ → ℚ}
    (H1 : OrdLT U R k h1) (H2 : OrdLT U R k h2) :
    OrdLT U R k (fun Y => h1 Y + h2 Y) := by
  intro S hSU hSR hc Y
  simp only [mul_add, Finset.sum_add_distrib]
  rw [H1 S hSU hSR hc Y, H2 S hSU hSR hc Y, add_zero]

lemma OrdLT_shift {U R : Finset ℕ} {k : ℕ} {h : Finset ℕ → ℚ} {Z : Finset ℕ}
    (H : OrdLT U R k h) : OrdLT U R k (fun Y => h (symmDiff Y Z)) := by
  intro S hSU hSR hc Y
  show ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * h (symmDiff (symmDiff Y T) Z) = 0
  refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) (H S hSU hSR hc (symmDiff Y Z))
  rw [sd_right_comm]

lemma OrdLT_zero {U R : Finset ℕ} {k : ℕ} : OrdLT U R k (fun _ => 0) := by
  intro S _ _ _ Y
  simp

lemma OrdLT_const {U R : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (a : ℚ) :
    OrdLT U R k (fun _ => a) := by
  intro S _ _ hc Y
  have hS : S.Nonempty := by
    rw [← Finset.card_pos, hc]; omega
  have h : ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = 0 :=
    Finset.sum_powerset_neg_one_pow_card_of_nonempty hS
  have h' : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card = 0 := by exact_mod_cast h
  show ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * a = 0
  rw [← Finset.sum_mul, h', zero_mul]

lemma OrdLT_dif_single {U R : Finset ℕ} {k : ℕ} {g : Finset ℕ → ℚ} {c : ℕ}
    (H : OrdLT U R (k + 1) g) (hcU : c ∈ U) (hcR : c ∉ R) :
    OrdLT U (insert c R) k (ddiff {c} g) := by
  intro S hSU hSR hc Y
  have hcS : c ∉ S := fun h => Finset.disjoint_left.1 hSR h (Finset.mem_insert_self c R)
  have hSR' : Disjoint S R :=
    Finset.disjoint_left.2 fun x hx hxR =>
      Finset.disjoint_left.1 hSR hx (Finset.mem_insert_of_mem hxR)
  have h1 : insert c S ⊆ U := Finset.insert_subset_iff.2 ⟨hcU, hSU⟩
  have h2 : Disjoint (insert c S) R := Finset.disjoint_insert_left.2 ⟨hcR, hSR'⟩
  have h3 : (insert c S).card = k + 1 := by
    rw [Finset.card_insert_eq_ite, if_neg hcS, hc]
  have e : ∀ T ∈ S.powerset, (-1 : ℚ) ^ (insert c T).card * g (symmDiff Y (insert c T)) =
      -((-1 : ℚ) ^ T.card * g (symmDiff (symmDiff Y T) {c})) := by
    intro T hT
    have hcT : c ∉ T := fun h => hcS (Finset.mem_powerset.1 hT h)
    rw [Finset.card_insert_eq_ite, if_neg hcT, sd_insert' hcT]
    ring
  calc ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * ddiff {c} g (symmDiff Y T)
      = ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * g (symmDiff Y T)
        + ∑ T ∈ S.powerset, (-1 : ℚ) ^ (insert c T).card * g (symmDiff Y (insert c T)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        simp only [ddiff]
        rw [e T hT]
        ring
    _ = ∑ T ∈ (insert c S).powerset, (-1 : ℚ) ^ T.card * g (symmDiff Y T) :=
        (Finset.sum_powerset_insert hcS (fun T => (-1 : ℚ) ^ T.card * g (symmDiff Y T))).symm
    _ = 0 := H (insert c S) h1 h2 h3 Y

lemma OrdLT_ddiff {U R : Finset ℕ} {k : ℕ} {g : Finset ℕ → ℚ} (H : OrdLT U R (k + 1) g) :
    ∀ D : Finset ℕ, D ⊆ U → Disjoint D R → OrdLT U (R ∪ D) k (ddiff D g) := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ _
    have e : ddiff ∅ g = fun _ => 0 := by
      funext Y
      simp only [ddiff, sd_empty_right, sub_self]
    rw [e]
    exact OrdLT_zero
  | @insert c D hc ih =>
    intro hDU hDR
    have hcU : c ∈ U := hDU (Finset.mem_insert_self c D)
    have hDU' : D ⊆ U := fun x hx => hDU (Finset.mem_insert_of_mem hx)
    obtain ⟨hcR, hDR'⟩ := Finset.disjoint_insert_left.1 hDR
    have e : ddiff (insert c D) g = fun Y => ddiff {c} g Y + ddiff D g (symmDiff Y {c}) := by
      funext Y
      simp only [ddiff]
      rw [sd_insert hc]
      ring
    rw [e]
    refine OrdLT_add (OrdLT_mono ?_ (OrdLT_dif_single H hcU hcR))
      (OrdLT_shift (OrdLT_mono ?_ (ih hDU' hDR')))
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto

theorem group_vanish (U : Finset ℕ) (C : ℕ → Finset ℕ) :
    ∀ (n : ℕ) (R : Finset ℕ) (g : Finset ℕ → ℚ) (Y : Finset ℕ), OrdLT U R n g →
      (∀ i < n, C i ⊆ U) → (∀ i < n, ∀ j < n, i ≠ j → Disjoint (C i) (C j)) →
      (∀ i < n, Disjoint (C i) R) →
      (∀ I ⊆ Finset.range n, I.Nonempty → g (symmDiff Y (I.biUnion C)) = 0) → g Y = 0 := by
  intro n
  induction n with
  | zero =>
    intro R g Y H _ _ _ _
    have := H ∅ (Finset.empty_subset _) (by simp) Finset.card_empty Y
    simpa [sd_empty_right] using this
  | succ n ih =>
    intro R g Y H hU hd hR hz
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have H' : OrdLT U (R ∪ C n) n (ddiff (C n) g) :=
      OrdLT_ddiff H (C n) (hU n hlt) (hR n hlt)
    have hY : ddiff (C n) g Y = 0 := by
      refine ih (R ∪ C n) (ddiff (C n) g) Y H' (fun i hi => hU i (by omega))
        (fun i hi j hj hij => hd i (by omega) j (by omega) hij) (fun i hi => ?_)
        (fun J hJ hJne => ?_)
      · exact Finset.disjoint_union_right.2 ⟨hR i (by omega), hd i (by omega) n hlt (by omega)⟩
      · have hJ' : J ⊆ Finset.range (n + 1) := fun x hx => by
          have := Finset.mem_range.1 (hJ hx)
          exact Finset.mem_range.2 (by omega)
        have hdisj : Disjoint (J.biUnion C) (C n) := by
          rw [Finset.disjoint_biUnion_left]
          intro i hi
          have := Finset.mem_range.1 (hJ hi)
          exact hd i (by omega) n hlt (by omega)
        have e : symmDiff (symmDiff Y (J.biUnion C)) (C n) =
            symmDiff Y ((insert n J).biUnion C) := by
          rw [symmDiff_assoc, sd_eq_union hdisj, Finset.biUnion_insert, Finset.union_comm]
        have h1 := hz J hJ' hJne
        have h2 := hz (insert n J)
          (Finset.insert_subset_iff.2 ⟨Finset.mem_range.2 hlt, hJ'⟩) (Finset.insert_nonempty n J)
        simp only [ddiff]
        rw [e, h1, h2, sub_zero]
    have hn : g (symmDiff Y (C n)) = 0 := by
      have := hz {n} (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hlt))
        (Finset.singleton_nonempty n)
      rwa [Finset.singleton_biUnion] at this
    simp only [ddiff] at hY
    rw [hn, sub_zero] at hY
    exact hY

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro K K' hK hK' hsim
  apply hyp K K' hK hK'
  intro v hv m hm
  obtain ⟨⟨N, w⟩, hDK, hD, C, hne, hdisj, hrange, hiso⟩ := hsim (m + 1)
  have hG : OrdLT (Finset.range w.length) ∅ (m + 1) (fun X => v (N, flipAt X w)) := by
    intro S hSU _ hc Y
    have hlen : ∀ j ∈ S, j < (N, flipAt Y w).2.length := by
      intro j hj
      show j < (flipAt Y w).length
      rw [length_flipAt]
      exact Finset.mem_range.1 (hSU hj)
    have := hm (N, flipAt Y w) (isKnotWord_flipAt Y hD) S hc hlen
    simpa only [flipAt_flipAt] using this
  have hg := OrdLT_add hG
    (OrdLT_const (U := Finset.range w.length) (R := ∅) (k := m + 1) (by omega) (-v K'))
  have h0 : v (N, flipAt ∅ w) + -v K' = 0 := by
    refine group_vanish (Finset.range w.length) C (m + 1) ∅
      (fun X => v (N, flipAt X w) + -v K') ∅ hg ?_ hdisj ?_ ?_
    · intro i hi x hx
      exact Finset.mem_range.2 (hrange i hi x hx)
    · intro i _
      simp
    · intro I hI hIne
      have := hv (N, flipAt (I.biUnion C) w) K' (isKnotWord_flipAt _ hD) hK'
        (hiso I hI hIne)
      show v (N, flipAt (symmDiff ∅ (I.biUnion C)) w) + -v K' = 0
      rw [sd_empty_left, this]
      ring
  rw [flipAt_empty] at h0
  have hvK : v (N, w) = v K := hv (N, w) K hD hK hDK
  linarith
