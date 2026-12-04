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
/-- `p` is `n`-similar to `q`: some braid diagram `p'` of `p` carries `n` pairwise disjoint
nonempty sets of crossings such that changing the crossings in any nonempty union of
these sets yields a diagram of `q`. -/
def NSimilar (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
    ∃ Cs : List (Finset ℕ), Cs.length = n ∧ Cs.Pairwise Disjoint ∧
      (∀ C ∈ Cs, C.Nonempty ∧ ∀ j ∈ C, j < p'.2.length) ∧
      ∀ J : List (Finset ℕ), J.Sublist Cs → J ≠ [] →
        Isotopic (p'.1, flipAt (J.foldr (· ∪ ·) ∅) p'.2) q

/-- Two knots such that the first is `n`-similar to the second for every `n` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q → (∀ n, NSimilar n p q) → Isotopic p q

-- @@ Proof
theorem length_flipAt (R : Finset ℕ) (w : BWord) : (flipAt R w).length = w.length := by
  simp [flipAt]

theorem flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    simp [flipAt]

theorem flipAt_flipAt (R T : Finset ℕ) (w : BWord) (h : Disjoint R T) :
    flipAt T (flipAt R w) = flipAt (R ∪ T) w := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    simp only [flipAt, List.getElem_mapIdx, Finset.mem_union]
    by_cases hR : i ∈ R
    · have hT : i ∉ T := Finset.disjoint_left.mp h hR
      simp [hR, hT]
    · by_cases hT : i ∈ T <;> simp [hR, hT]

theorem map_fst_flipAt (R : Finset ℕ) (w : BWord) :
    (flipAt R w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    simp only [flipAt, List.getElem_map, List.getElem_mapIdx]
    split_ifs <;> rfl

theorem strandPerm_flipAt (R : Finset ℕ) (w : BWord) :
    strandPerm (flipAt R w) = strandPerm w := by
  have h : ∀ u : BWord,
      strandPerm u = ((u.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
    intro u
    unfold strandPerm
    rw [List.map_map]
    rfl
  rw [h, h, map_fst_flipAt]

theorem knot_flip (R : Finset ℕ) (p : ℕ × BWord) (hp : IsKnotWord p) :
    IsKnotWord (p.1, flipAt R p.2) := by
  obtain ⟨h1, hv, ht⟩ := hp
  refine ⟨h1, ?_, ?_⟩
  · show Valid p.1 (flipAt R p.2)
    intro x hx
    have hx' : x.1 ∈ (flipAt R p.2).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [map_fst_flipAt] at hx'
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx'
    rw [← hyx]
    exact hv y hy
  · intro k hk
    obtain ⟨m, hm⟩ := ht k hk
    refine ⟨m, ?_⟩
    show ((strandPerm (flipAt R p.2)) ^ m) 0 = k
    rw [strandPerm_flipAt]
    exact hm

/-- Vanishing of all `k`-fold alternating sums over sets `S` kept away from `F`. -/
def VanishOrd (g : Finset ℕ → ℚ) (L k : ℕ) (F : Finset ℕ) : Prop :=
  ∀ R S : Finset ℕ, S.card = k → S ⊆ Finset.range L → Disjoint S F → Disjoint S R →
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * g (R ∪ T) = 0

theorem ord_of_ft (v : ℕ × BWord → ℚ) (m : ℕ) (hv : IsFiniteType v m) (p : ℕ × BWord)
    (hp : IsKnotWord p) :
    VanishOrd (fun R => v (p.1, flipAt R p.2)) p.2.length (m + 1) ∅ := by
  unfold VanishOrd
  intro R S hS hL _ hR
  have h := hv (p.1, flipAt R p.2) (knot_flip R p hp) S hS (fun j hj => by
    show j < (flipAt R p.2).length
    rw [length_flipAt]
    exact Finset.mem_range.mp (hL hj))
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro T hT
  have hd : Disjoint R T :=
    (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT) hR).symm
  show (-1 : ℚ) ^ T.card * v (p.1, flipAt (R ∪ T) p.2)
      = (-1 : ℚ) ^ T.card * v (p.1, flipAt T (flipAt R p.2))
  rw [flipAt_flipAt R T p.2 hd]

theorem ord_step (g : Finset ℕ → ℚ) (L k : ℕ) (F : Finset ℕ) (hg : VanishOrd g L (k + 1) F) :
    ∀ C : Finset ℕ, C ⊆ Finset.range L → Disjoint C F →
      VanishOrd (fun R => g R - g (R ∪ C)) L k (F ∪ C) := by
  intro C
  refine Finset.induction_on C ?_ ?_
  · intro _ _
    unfold VanishOrd
    intro R S _ _ _ _
    simp
  · intro c C hc ih hCL hCF
    unfold VanishOrd
    intro R S hS hSL hSF hSR
    have hcC : c ∈ insert c C := Finset.mem_insert_self c C
    have hcL : c ∈ Finset.range L := hCL hcC
    have hcF : c ∉ F := Finset.disjoint_left.mp hCF hcC
    have hSFC := Finset.disjoint_union_right.mp hSF
    have hSI := Finset.disjoint_insert_right.mp hSFC.2
    have h1 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * (g (R ∪ T) - g (R ∪ T ∪ C)) = 0 :=
      ih (fun x hx => hCL (Finset.mem_insert_of_mem hx))
        (Finset.disjoint_of_subset_left (fun x hx => Finset.mem_insert_of_mem hx) hCF)
        R S hS hSL (Finset.disjoint_union_right.mpr ⟨hSFC.1, hSI.2⟩) hSR
    have h2 : ∑ T ∈ S.powerset,
        (-1 : ℚ) ^ T.card * (g (R ∪ C ∪ T) - g (insert c (R ∪ C ∪ T))) = 0 := by
      by_cases hcR : c ∈ R
      · apply Finset.sum_eq_zero
        intro T _
        have hm : c ∈ R ∪ C ∪ T := by simp [hcR]
        rw [Finset.insert_eq_of_mem hm, sub_self, mul_zero]
      · have hcRC : c ∉ R ∪ C := by simp [hcR, hc]
        have key := hg (R ∪ C) (insert c S)
          (by rw [Finset.card_insert_eq_ite, if_neg hSI.1, hS])
          (Finset.insert_subset_iff.mpr ⟨hcL, hSL⟩)
          (Finset.disjoint_insert_left.mpr ⟨hcF, hSFC.1⟩)
          (Finset.disjoint_insert_left.mpr ⟨hcRC, Finset.disjoint_union_right.mpr ⟨hSR, hSI.2⟩⟩)
        simp only [Finset.sum_powerset_insert hSI.1] at key
        have e : ∀ T ∈ S.powerset, (-1 : ℚ) ^ (insert c T).card * g (R ∪ C ∪ insert c T)
            = -((-1 : ℚ) ^ T.card * g (insert c (R ∪ C ∪ T))) := by
          intro T hT
          have hcT : c ∉ T := fun h => hSI.1 (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_eq_ite, if_neg hcT, Finset.union_insert, pow_succ]
          ring
        rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib] at key
        have hsplit : ∑ T ∈ S.powerset,
            (-1 : ℚ) ^ T.card * (g (R ∪ C ∪ T) - g (insert c (R ∪ C ∪ T)))
            = ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * g (R ∪ C ∪ T)
              - ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * g (insert c (R ∪ C ∪ T)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro T _
          ring
        rw [hsplit]
        linarith [key]
    have e1 : ∀ T : Finset ℕ, R ∪ T ∪ insert c C = insert c (R ∪ C ∪ T) := by
      intro T
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have e2 : ∀ T : Finset ℕ, R ∪ T ∪ C = R ∪ C ∪ T := by
      intro T
      ext x
      simp only [Finset.mem_union]
      tauto
    calc ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * (fun R => g R - g (R ∪ insert c C)) (R ∪ T)
        = ∑ T ∈ S.powerset, ((-1 : ℚ) ^ T.card * (g (R ∪ T) - g (R ∪ T ∪ C))
            + (-1 : ℚ) ^ T.card * (g (R ∪ C ∪ T) - g (insert c (R ∪ C ∪ T)))) := by
          apply Finset.sum_congr rfl
          intro T _
          simp only [e1, e2]
          ring
      _ = 0 := by rw [Finset.sum_add_distrib, h1, h2, add_zero]

/-- Iterated group difference. -/
def GDiff (g : Finset ℕ → ℚ) : List (Finset ℕ) → Finset ℕ → ℚ
  | [], R => g R
  | C :: Cs, R => GDiff g Cs R - GDiff g Cs (R ∪ C)

theorem GDiff_sub (g : Finset ℕ → ℚ) (C : Finset ℕ) :
    ∀ (Cs : List (Finset ℕ)) (R : Finset ℕ),
      GDiff (fun R => g R - g (R ∪ C)) Cs R = GDiff g Cs R - GDiff g Cs (R ∪ C)
  | [], _ => rfl
  | C' :: Cs, R => by
      simp only [GDiff]
      rw [GDiff_sub g C Cs R, GDiff_sub g C Cs (R ∪ C'), Finset.union_right_comm R C' C]
      ring

theorem GDiff_vanish (L : ℕ) (Cs : List (Finset ℕ)) :
    ∀ (k : ℕ) (g : Finset ℕ → ℚ) (F : Finset ℕ), Cs.length = k →
      (∀ C ∈ Cs, C ⊆ Finset.range L ∧ Disjoint C F) → Cs.Pairwise Disjoint →
      VanishOrd g L k F → ∀ R, GDiff g Cs R = 0 := by
  induction Cs with
  | nil =>
    intro k g F hk _ _ hg R
    subst hk
    have h := hg R ∅ (by simp) (by simp) (by simp) (by simp)
    simpa [GDiff] using h
  | cons C Cs ih =>
    intro k g F hk hC hP hg R
    obtain ⟨hCL, hCF⟩ := hC C (by simp)
    have hk' : Cs.length = k - 1 := by simp at hk; omega
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    rw [hk1] at hg
    have hg' := ord_step g L (k - 1) F hg C hCL hCF
    show GDiff g Cs R - GDiff g Cs (R ∪ C) = 0
    rw [← GDiff_sub g C Cs R]
    refine ih (k - 1) _ (F ∪ C) hk' ?_ (List.pairwise_cons.mp hP).2 hg' R
    intro C' hC'
    refine ⟨(hC C' (by simp [hC'])).1, Finset.disjoint_union_right.mpr
      ⟨(hC C' (by simp [hC'])).2, ((List.pairwise_cons.mp hP).1 C' hC').symm⟩⟩

theorem GDiff_const (g : Finset ℕ → ℚ) (c : ℚ) :
    ∀ (Cs : List (Finset ℕ)) (R : Finset ℕ), Cs ≠ [] →
      (∀ J : List (Finset ℕ), J.Sublist Cs → g (R ∪ J.foldr (· ∪ ·) ∅) = c) →
      GDiff g Cs R = 0
  | [], _, h, _ => absurd rfl h
  | [C], R, _, hJ => by
      have h0 := hJ [] (List.nil_sublist _)
      have h1 := hJ [C] (List.Sublist.refl _)
      simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at h0 h1
      simp only [GDiff]
      rw [h0, h1, sub_self]
  | C :: C' :: Cs, R, _, hJ => by
      have hA := GDiff_const g c (C' :: Cs) R (List.cons_ne_nil _ _)
        (fun J hJs => hJ J (hJs.cons C))
      have hB := GDiff_const g c (C' :: Cs) (R ∪ C) (List.cons_ne_nil _ _)
        (fun J hJs => by
          have := hJ (C :: J) (hJs.cons₂ C)
          simpa only [List.foldr_cons, Finset.union_assoc] using this)
      have e : GDiff g (C :: C' :: Cs) R
          = GDiff g (C' :: Cs) R - GDiff g (C' :: Cs) (R ∪ C) := rfl
      rw [e, hA, hB, sub_self]

theorem GDiff_eval (g : Finset ℕ → ℚ) (c : ℚ) :
    ∀ Cs : List (Finset ℕ), Cs ≠ [] →
      (∀ J : List (Finset ℕ), J.Sublist Cs → J ≠ [] → g (J.foldr (· ∪ ·) ∅) = c) →
      GDiff g Cs ∅ = g ∅ - c
  | [], h, _ => absurd rfl h
  | [C], _, hJ => by
      have h1 := hJ [C] (List.Sublist.refl _) (List.cons_ne_nil _ _)
      simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at h1
      simp only [GDiff, Finset.empty_union, h1]
  | C :: C' :: Cs, _, hJ => by
      have e1 := GDiff_eval g c (C' :: Cs) (List.cons_ne_nil _ _)
        (fun J hJs hJn => hJ J (hJs.cons C) hJn)
      have e2 := GDiff_const g c (C' :: Cs) (∅ ∪ C) (List.cons_ne_nil _ _)
        (fun J hJs => by
          have := hJ (C :: J) (hJs.cons₂ C) (List.cons_ne_nil _ _)
          simpa only [List.foldr_cons, Finset.empty_union] using this)
      have e : GDiff g (C :: C' :: Cs) ∅
          = GDiff g (C' :: Cs) ∅ - GDiff g (C' :: Cs) (∅ ∪ C) := rfl
      rw [e, e1, e2, sub_zero]

theorem main : Hypothesis → Result := by
  intro hH p q hp hq hsim
  apply hH p q hp hq
  intro v hv m hm
  obtain ⟨p', hp', hpp', Cs, hlen, hpw, hC, hJ⟩ := hsim (m + 1)
  have hord : VanishOrd (fun R => v (p'.1, flipAt R p'.2)) p'.2.length (m + 1) ∅ :=
    ord_of_ft v m hm p' hp'
  have h0 := GDiff_vanish p'.2.length Cs (m + 1) _ ∅ hlen
    (fun C hC' => ⟨fun j hj => Finset.mem_range.mpr ((hC C hC').2 j hj), by simp⟩)
    hpw hord ∅
  have hne : Cs ≠ [] := by
    rintro rfl
    simp at hlen
  have e := GDiff_eval (fun R => v (p'.1, flipAt R p'.2)) (v q) Cs hne
    (fun J hJs hJn => hv _ _ (knot_flip _ p' hp') hq (hJ J hJs hJn))
  rw [h0] at e
  simp only [flipAt_empty, Prod.mk.eta] at e
  have hvp : v p = v p' := hv p p' hp hp' hpp'
  linarith
