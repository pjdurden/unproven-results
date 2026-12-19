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
/-- Gusarov `n`-equivalence: there are `n+1` nonempty, pairwise disjoint sets of
crossings of `p` such that changing the crossings in any nonempty union of them
yields a knot isotopic to `q`. -/
def GusarovEquiv (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ S : ℕ → Finset ℕ,
    (∀ i ≤ n, (S i).Nonempty) ∧
    (∀ i ≤ n, ∀ j ∈ S i, j < p.2.length) ∧
    (∀ i ≤ n, ∀ i' ≤ n, i ≠ i' → Disjoint (S i) (S i')) ∧
    ∀ I ⊆ Finset.range (n + 1), I.Nonempty →
      Isotopic (p.1, flipAt (I.biUnion S) p.2) q

/-- Two knots that are Gusarov `n`-equivalent for every `n` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n, GusarovEquiv n p q) → Isotopic p q

-- @@ Proof
theorem range_succ' (k : ℕ) : Finset.range (k + 1) = insert k (Finset.range k) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert]
  omega

theorem length_flipAt (B : Finset ℕ) (w : BWord) : (flipAt B w).length = w.length := by
  simp [flipAt]

theorem flipAt_flipAt (T B : Finset ℕ) (w : BWord) :
    flipAt T (flipAt B w) = flipAt (symmDiff B T) w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hB : j ∈ B <;> by_cases hT : j ∈ T <;>
      simp [flipAt, hB, hT, Finset.mem_symmDiff]

theorem flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    simp [flipAt]

theorem fst_flipAt (B : Finset ℕ) (w : BWord) :
    (flipAt B w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hB : j ∈ B <;> simp [flipAt, hB]

theorem strandPerm_flipAt (B : Finset ℕ) (w : BWord) :
    strandPerm (flipAt B w) = strandPerm w := by
  unfold strandPerm
  congr 1
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hB : j ∈ B <;> simp [flipAt, hB]

theorem isKnotWord_flipAt {p : ℕ × BWord} (hp : IsKnotWord p) (B : Finset ℕ) :
    IsKnotWord (p.1, flipAt B p.2) := by
  obtain ⟨h1, hv, hk⟩ := hp
  refine ⟨h1, ?_, ?_⟩
  · show ∀ x ∈ flipAt B p.2, x.1 + 1 < p.1
    intro x hx
    have hx' : x.1 ∈ (flipAt B p.2).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [fst_flipAt] at hx'
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx'
    rw [← hyx]
    exact hv y hy
  · intro k hk'
    obtain ⟨m, hm⟩ := hk k hk'
    refine ⟨m, ?_⟩
    show (strandPerm (flipAt B p.2) ^ m) 0 = k
    rw [strandPerm_flipAt]
    exact hm

theorem sd_empty (X : Finset ℕ) : symmDiff X ∅ = X := by
  ext x
  simp [Finset.mem_symmDiff]

theorem sd_empty_left (X : Finset ℕ) : symmDiff ∅ X = X := by
  ext x
  simp [Finset.mem_symmDiff]

theorem sd_union (B X Y : Finset ℕ) (h : Disjoint X Y) :
    symmDiff B (X ∪ Y) = symmDiff (symmDiff B X) Y := by
  ext x
  have h' : x ∈ X → x ∉ Y := fun hx => Finset.disjoint_left.mp h hx
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  tauto

/-- Iterated alternating difference of `v` over the groups `S 0, ..., S (k-1)`,
based at the crossing set `B`. -/
def gsum (v : ℕ × BWord → ℚ) (n : ℕ) (w : BWord) (S : ℕ → Finset ℕ) :
    Finset ℕ → ℕ → ℚ
  | B, 0 => v (n, flipAt B w)
  | B, k + 1 => gsum v n w S B k - gsum v n w S (symmDiff B (S k)) k

theorem gsum_eq (v : ℕ × BWord → ℚ) (n : ℕ) (w : BWord) (S : ℕ → Finset ℕ) :
    ∀ (k : ℕ) (B : Finset ℕ), (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (S i) (S i')) →
      gsum v n w S B k = ∑ I ∈ (Finset.range k).powerset,
        (-1 : ℚ) ^ I.card * v (n, flipAt (symmDiff B (I.biUnion S)) w) := by
  intro k
  induction k with
  | zero =>
    intro B _
    show v (n, flipAt B w) = _
    rw [Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, one_mul, Finset.biUnion_empty, sd_empty]
  | succ k ih =>
    intro B hd
    have hd' : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (S i) (S i') :=
      fun i hi i' hi' h => hd i (by omega) i' (by omega) h
    have hk : k ∉ Finset.range k := by simp
    have e1 : gsum v n w S B (k + 1)
        = gsum v n w S B k - gsum v n w S (symmDiff B (S k)) k := rfl
    rw [e1, ih B hd', ih (symmDiff B (S k)) hd', range_succ',
      Finset.sum_powerset_insert hk, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hkI : k ∉ I := fun h => hk (Finset.mem_powerset.mp hI h)
    have hcI : (insert k I).card = I.card + 1 := by simp [hkI]
    have hdisj : Disjoint (S k) (I.biUnion S) := by
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx'
      have hik : i < k := Finset.mem_range.mp (Finset.mem_powerset.mp hI hi)
      exact Finset.disjoint_left.mp (hd k (by omega) i (by omega) (by omega)) hx hxi
    rw [hcI, Finset.biUnion_insert, sd_union B (S k) (I.biUnion S) hdisj, pow_succ]
    ring

theorem vanish (v : ℕ × BWord → ℚ) (m : ℕ) (hv : IsFiniteType v m)
    (p : ℕ × BWord) (hp : IsKnotWord p) (S : ℕ → Finset ℕ) :
    ∀ (k : ℕ) (A B : Finset ℕ),
      (∀ i < k, ∀ j ∈ S i, j < p.2.length) →
      (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (S i) (S i')) →
      (∀ j ∈ A, j < p.2.length) →
      (∀ i < k, Disjoint A (S i)) →
      A.card + k = m + 1 →
      ∑ T ∈ A.powerset, (-1 : ℚ) ^ T.card * gsum v p.1 p.2 S (symmDiff B T) k = 0 := by
  intro k
  induction k with
  | zero =>
    intro A B _ _ hA _ hc
    have hc' : A.card = m + 1 := by simpa using hc
    have hk := hv (p.1, flipAt B p.2) (isKnotWord_flipAt hp B) A hc'
      (fun j hj => by
        show j < (flipAt B p.2).length
        rw [length_flipAt]
        exact hA j hj)
    refine (Finset.sum_congr rfl fun T _ => ?_).trans hk
    show _ = _ * v (p.1, flipAt T (flipAt B p.2))
    rw [flipAt_flipAt]
    rfl
  | succ k ih =>
    intro A B hSr hSd hA hAS hc
    have key : ∀ X : Finset ℕ, X ⊆ S k → ∀ B' : Finset ℕ,
        ∑ T ∈ A.powerset, (-1 : ℚ) ^ T.card *
          (gsum v p.1 p.2 S (symmDiff B' T) k
            - gsum v p.1 p.2 S (symmDiff (symmDiff B' T) X) k) = 0 := by
      intro X
      refine Finset.induction_on X ?_ ?_
      · intro _ B'
        apply Finset.sum_eq_zero
        intro T _
        rw [sd_empty, sub_self, mul_zero]
      · intro a X ha ihX hsub B'
        have haS : a ∈ S k := hsub (Finset.mem_insert_self a X)
        have hXS : X ⊆ S k := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have haA : a ∉ A := fun h =>
          Finset.disjoint_left.mp (hAS k (by omega)) h haS
        have hcA : (insert a A).card = A.card + 1 := by simp [haA]
        have h1 := ih (insert a A) B'
          (fun i hi => hSr i (by omega))
          (fun i hi i' hi' h => hSd i (by omega) i' (by omega) h)
          (fun j hj => by
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact hSr k (by omega) _ haS
            · exact hA j hj)
          (fun i hi => Finset.disjoint_left.mpr fun x hx hxS => by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact Finset.disjoint_left.mp
                (hSd k (by omega) i (by omega) (by omega)) haS hxS
            · exact Finset.disjoint_left.mp (hAS i (by omega)) hx hxS)
          (by omega)
        rw [Finset.sum_powerset_insert haA] at h1
        have h2 := ihX hXS (symmDiff B' {a})
        have e : ∀ T ∈ A.powerset,
            (-1 : ℚ) ^ T.card * (gsum v p.1 p.2 S (symmDiff B' T) k
              - gsum v p.1 p.2 S (symmDiff (symmDiff B' T) (insert a X)) k)
            = ((-1 : ℚ) ^ T.card * gsum v p.1 p.2 S (symmDiff B' T) k
                + (-1 : ℚ) ^ (insert a T).card
                  * gsum v p.1 p.2 S (symmDiff B' (insert a T)) k)
              + (-1 : ℚ) ^ T.card * (gsum v p.1 p.2 S (symmDiff (symmDiff B' {a}) T) k
                - gsum v p.1 p.2 S (symmDiff (symmDiff (symmDiff B' {a}) T) X) k) := by
          intro T hT
          have haT : a ∉ T := fun h => haA (Finset.mem_powerset.mp hT h)
          have hcT : (insert a T).card = T.card + 1 := by simp [haT]
          have s1 : symmDiff B' (insert a T) = symmDiff (symmDiff B' {a}) T := by
            ext x
            have hx : x = a → x ∉ T := fun h => by subst h; exact haT
            simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have s2 : symmDiff (symmDiff B' T) (insert a X)
              = symmDiff (symmDiff (symmDiff B' {a}) T) X := by
            ext x
            have hx : x = a → x ∉ X := fun h => by subst h; exact ha
            simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [hcT, s1, s2, pow_succ]
          ring
        refine (Finset.sum_congr rfl e).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith
    refine (Finset.sum_congr rfl fun T _ => ?_).trans (key (S k) (Finset.Subset.refl _) B)
    rfl

theorem main : Hypothesis → Result := by
  intro hH p q hp hq hGE
  apply hH p q hp hq
  intro v hv m hm
  obtain ⟨S, _, hSr, hSd, hiso⟩ := hGE m
  have hSr' : ∀ i < m + 1, ∀ j ∈ S i, j < p.2.length := fun i hi => hSr i (by omega)
  have hSd' : ∀ i < m + 1, ∀ i' < m + 1, i ≠ i' → Disjoint (S i) (S i') :=
    fun i hi i' hi' h => hSd i (by omega) i' (by omega) h
  have hz : gsum v p.1 p.2 S ∅ (m + 1) = 0 := by
    have h0 := vanish v m hm p hp S (m + 1) ∅ ∅ hSr' hSd' (by simp)
      (fun i _ => Finset.disjoint_empty_left _) (by simp)
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      sd_empty] at h0
    exact h0
  have hsum := gsum_eq v p.1 p.2 S (m + 1) ∅ hSd'
  have hval : ∀ J ⊆ Finset.range (m + 1), J.Nonempty →
      v (p.1, flipAt (symmDiff ∅ (J.biUnion S)) p.2) = v q := by
    intro J hJ hne
    rw [sd_empty_left]
    exact hv _ _ (isKnotWord_flipAt hp _) hq (hiso J hJ hne)
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ → ℚ,
      ∀ J, G J = v (p.1, flipAt (symmDiff ∅ (J.biUnion S)) p.2) := ⟨_, fun _ => rfl⟩
  have hs : ∑ I ∈ (Finset.range m).powerset,
      ((-1 : ℚ) ^ I.card * G I + (-1 : ℚ) ^ (insert m I).card * G (insert m I)) = 0 := by
    have h1 := hz
    rw [hsum, range_succ',
      Finset.sum_powerset_insert (by simp : m ∉ Finset.range m)] at h1
    rw [Finset.sum_add_distrib]
    simpa only [hG] using h1
  have h₀ : ∀ I ∈ (Finset.range m).powerset, I ≠ ∅ →
      (-1 : ℚ) ^ I.card * G I + (-1 : ℚ) ^ (insert m I).card * G (insert m I) = 0 := by
    intro I hI hne
    have hIm : I ⊆ Finset.range m := Finset.mem_powerset.mp hI
    have hmI : m ∉ I := fun h => by simpa using hIm h
    have hI1 : I ⊆ Finset.range (m + 1) := fun x hx => by
      have := Finset.mem_range.mp (hIm hx)
      exact Finset.mem_range.mpr (by omega)
    have hI2 : insert m I ⊆ Finset.range (m + 1) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr (by omega)
      · exact hI1 hx
    have hc : (insert m I).card = I.card + 1 := by simp [hmI]
    rw [hG, hG, hval I hI1 (Finset.nonempty_iff_ne_empty.mpr hne),
      hval (insert m I) hI2 ⟨m, Finset.mem_insert_self m I⟩, hc, pow_succ]
    ring
  have hF : (-1 : ℚ) ^ (∅ : Finset ℕ).card * G ∅
      + (-1 : ℚ) ^ (insert m (∅ : Finset ℕ)).card * G (insert m ∅) = 0 :=
    (Finset.sum_eq_single
      (f := fun I : Finset ℕ =>
        (-1 : ℚ) ^ I.card * G I + (-1 : ℚ) ^ (insert m I).card * G (insert m I))
      (∅ : Finset ℕ) h₀
      (fun h => absurd (Finset.empty_mem_powerset _) h)).symm.trans hs
  have hins : insert m (∅ : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_range.mpr (by omega)
    · simp at hx
  have hc1 : (insert m (∅ : Finset ℕ)).card = 1 := by simp
  rw [hG, hG, hval _ hins ⟨m, Finset.mem_insert_self m ∅⟩, Finset.biUnion_empty, sd_empty,
    flipAt_empty, Finset.card_empty, pow_zero, one_mul, hc1, pow_one, Prod.mk.eta] at hF
  linarith
