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
/-- Union of a list of crossing sets. -/
def unionOf (L : List (Finset ℕ)) : Finset ℕ := L.foldr (· ∪ ·) ∅

/-- `p` is `m`-equivalent to `q` (Ohyama): some diagram `p'` of `p` has `m+1` pairwise
disjoint nonempty sets of crossings such that changing the crossings in any nonempty
union of them yields a knot isotopic to `q`. -/
def NEquivalent (m : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
    ∃ L : List (Finset ℕ), L.length = m + 1 ∧ L.Pairwise Disjoint ∧
      (∀ A ∈ L, A.Nonempty ∧ ∀ j ∈ A, j < p'.2.length) ∧
      ∀ L' : List (Finset ℕ), L'.Sublist L → L' ≠ [] →
        Isotopic (p'.1, flipAt (unionOf L') p'.2) q

/-- A knot that is `m`-equivalent to `q` for every `m` is isotopic to `q`. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q → (∀ m, NEquivalent m p q) → Isotopic p q

-- @@ Proof
lemma sd_empty (Y : Finset ℕ) : symmDiff (∅ : Finset ℕ) Y = Y := by
  ext x; simp [Finset.mem_symmDiff]

lemma sd_empty_right (Y : Finset ℕ) : symmDiff Y (∅ : Finset ℕ) = Y := by
  ext x; simp [Finset.mem_symmDiff]

lemma sd_lc (a b c : Finset ℕ) : symmDiff a (symmDiff b c) = symmDiff b (symmDiff a c) := by
  rw [← symmDiff_assoc, symmDiff_comm a b, symmDiff_assoc]

lemma insert_eq_sd (c : ℕ) (T : Finset ℕ) (h : c ∉ T) : insert c T = symmDiff {c} T := by
  ext x
  by_cases hx : x = c
  · subst hx; simp [Finset.mem_symmDiff, h]
  · simp [Finset.mem_symmDiff, hx]

lemma flipAt_length (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

lemma flipAt_flipAt (T U : Finset ℕ) (w : BWord) :
    flipAt T (flipAt U w) = flipAt (symmDiff T U) w := by
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  by_cases hT : j ∈ T <;> by_cases hU : j ∈ U <;> simp [flipAt, hT, hU, Finset.mem_symmDiff]

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  simp [flipAt]

lemma map_fst_flipAt (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  by_cases hj : j ∈ T <;> simp [flipAt, hj]

lemma strandPerm_flipAt (T : Finset ℕ) (w : BWord) : strandPerm (flipAt T w) = strandPerm w := by
  unfold strandPerm
  congr 1
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  by_cases hj : j ∈ T <;> simp [flipAt, hj]

lemma valid_flipAt {n : ℕ} {w : BWord} (h : Valid n w) (T : Finset ℕ) : Valid n (flipAt T w) := by
  intro x hx
  have hm : x.1 ∈ (flipAt T w).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [map_fst_flipAt] at hm
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
  rw [← hyx]
  exact h y hy

lemma knot_flipAt (p : ℕ × BWord) (hp : IsKnotWord p) (T : Finset ℕ) :
    IsKnotWord (p.1, flipAt T p.2) := by
  refine ⟨hp.1, valid_flipAt hp.2.1 T, ?_⟩
  intro k hk
  show ∃ m : ℕ, ((strandPerm (flipAt T p.2)) ^ m) 0 = k
  rw [strandPerm_flipAt]
  exact hp.2.2 k hk

def D (A : Finset ℕ) (g : Finset ℕ → ℚ) (Y : Finset ℕ) : ℚ := g Y - g (symmDiff A Y)

def Ds (L : List (Finset ℕ)) (g : Finset ℕ → ℚ) : Finset ℕ → ℚ := L.foldr D g

def flipVal (v : ℕ × BWord → ℚ) (p : ℕ × BWord) (Z : Finset ℕ) : ℚ := v (p.1, flipAt Z p.2)

lemma D_apply (A : Finset ℕ) (g : Finset ℕ → ℚ) (Y : Finset ℕ) :
    D A g Y = g Y - g (symmDiff A Y) := rfl

lemma Ds_nil (g : Finset ℕ → ℚ) : Ds [] g = g := rfl

lemma D_comm (A B : Finset ℕ) (g : Finset ℕ → ℚ) : D A (D B g) = D B (D A g) := by
  funext Y
  simp only [D_apply]
  rw [sd_lc A B Y]
  ring

lemma Ds_comm (A : Finset ℕ) (g : Finset ℕ → ℚ) :
    ∀ M : List (Finset ℕ), Ds M (D A g) = D A (Ds M g)
  | [] => rfl
  | B :: M => by
      show D B (Ds M (D A g)) = D A (D B (Ds M g))
      rw [Ds_comm A g M, D_comm]

lemma inv_of_single (h : Finset ℕ → ℚ) (A : Finset ℕ) :
    (∀ c ∈ A, ∀ Y, h Y = h (symmDiff {c} Y)) → ∀ Y, h Y = h (symmDiff A Y) := by
  refine Finset.induction_on A ?_ ?_
  · intro _ Y; rw [sd_empty]
  · intro c A' hc ih hA Y
    rw [insert_eq_sd c A' hc, symmDiff_assoc]
    exact (ih (fun d hd => hA d (Finset.mem_insert_of_mem hd)) Y).trans
      (hA c (Finset.mem_insert_self c A') _)

lemma Ds_single (g : Finset ℕ → ℚ) : ∀ M : List ℕ, M.Nodup → ∀ Y : Finset ℕ,
    Ds (M.map fun c => ({c} : Finset ℕ)) g Y =
      ∑ T ∈ M.toFinset.powerset, (-1 : ℚ) ^ T.card * g (symmDiff T Y)
  | [], _, Y => by simp [Ds_nil, sd_empty]
  | c :: M, hnd, Y => by
      rw [List.nodup_cons] at hnd
      have hc : c ∉ M.toFinset := by simpa using hnd.1
      have e : Ds ((c :: M).map fun c => ({c} : Finset ℕ)) g Y =
          Ds (M.map fun c => ({c} : Finset ℕ)) g Y
            - Ds (M.map fun c => ({c} : Finset ℕ)) g (symmDiff {c} Y) := rfl
      rw [e, Ds_single g M hnd.2 Y, Ds_single g M hnd.2 (symmDiff {c} Y), List.toFinset_cons,
        Finset.sum_powerset_insert hc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun T hT => ?_
      have hcT : c ∉ T := fun h => hc (Finset.mem_powerset.mp hT h)
      have hcard : (insert c T).card = T.card + 1 := by simp [hcT]
      rw [hcard, pow_succ, insert_eq_sd c T hcT, symmDiff_assoc, sd_lc T {c} Y]
      ring

lemma single_vanish (v : ℕ × BWord → ℚ) (m : ℕ) (hv : IsFiniteType v m)
    (p : ℕ × BWord) (hp : IsKnotWord p) :
    ∀ M : List ℕ, M.length = m + 1 → M.Nodup → (∀ c ∈ M, c ∈ Finset.range p.2.length) →
      ∀ Y, Ds (M.map fun c => ({c} : Finset ℕ)) (flipVal v p) Y = 0 := by
  intro M hM hnd hMP Y
  rw [Ds_single (flipVal v p) M hnd Y]
  have hk := hv (p.1, flipAt Y p.2) (knot_flipAt p hp Y) M.toFinset
    (by rw [List.toFinset_card_of_nodup hnd, hM]) (by
      intro j hj
      show j < (flipAt Y p.2).length
      rw [flipAt_length]
      exact Finset.mem_range.mp (hMP j (List.mem_toFinset.mp hj)))
  refine (Finset.sum_congr rfl fun T _ => ?_).trans hk
  congr 1
  show v (p.1, flipAt (symmDiff T Y) p.2) = v (p.1, flipAt T (flipAt Y p.2))
  rw [flipAt_flipAt]

lemma vanish : ∀ (k : ℕ) (P : Finset ℕ) (g : Finset ℕ → ℚ),
    (∀ M : List ℕ, M.length = k → M.Nodup → (∀ c ∈ M, c ∈ P) →
      ∀ Y, Ds (M.map fun c => ({c} : Finset ℕ)) g Y = 0) →
    ∀ L : List (Finset ℕ), L.length = k → L.Pairwise Disjoint → (∀ A ∈ L, A ⊆ P) →
      ∀ Y, Ds L g Y = 0
  | 0, P, g, hg, L, hL, _, _, Y => by
      have : L = [] := List.eq_nil_of_length_eq_zero hL
      subst this
      exact hg [] rfl List.nodup_nil (by simp) Y
  | k + 1, P, g, hg, L, hL, hpw, hsub, Y => by
      cases L with
      | nil => simp at hL
      | cons A L' =>
        rw [List.pairwise_cons] at hpw
        obtain ⟨hA, hL'⟩ := hpw
        have hAP : A ⊆ P := hsub A (by simp)
        have h1 : ∀ M : List ℕ, M.length = k → M.Nodup → (∀ c ∈ M, c ∈ P \ A) →
            ∀ Y, Ds (M.map fun c => ({c} : Finset ℕ)) (D A g) Y = 0 := by
          intro M hM hnd hMP Y
          rw [Ds_comm]
          have hinv : ∀ c ∈ A, ∀ Z, Ds (M.map fun c => ({c} : Finset ℕ)) g Z =
              Ds (M.map fun c => ({c} : Finset ℕ)) g (symmDiff {c} Z) := by
            intro c hc Z
            have hcM : c ∉ M := fun hm => (Finset.mem_sdiff.mp (hMP c hm)).2 hc
            have hz := hg (c :: M) (by simp [hM]) (List.nodup_cons.mpr ⟨hcM, hnd⟩) (by
              intro d hd
              rcases List.mem_cons.mp hd with rfl | hd
              · exact hAP hc
              · exact (Finset.mem_sdiff.mp (hMP d hd)).1) Z
            have e : Ds ((c :: M).map fun c => ({c} : Finset ℕ)) g Z =
                Ds (M.map fun c => ({c} : Finset ℕ)) g Z
                  - Ds (M.map fun c => ({c} : Finset ℕ)) g (symmDiff {c} Z) := rfl
            linarith
          have hh := inv_of_single _ A hinv Y
          rw [D_apply]
          linarith
        have h2 : ∀ B ∈ L', B ⊆ P \ A := by
          intro B hB x hx
          rw [Finset.mem_sdiff]
          exact ⟨hsub B (by simp [hB]) hx, fun hxA => Finset.disjoint_left.mp (hA B hB) hxA hx⟩
        have hz := vanish k (P \ A) (D A g) h1 L' (by simpa using hL) hL' h2 Y
        rw [Ds_comm] at hz
        exact hz

lemma disj_union (A : Finset ℕ) :
    ∀ L : List (Finset ℕ), (∀ B ∈ L, Disjoint A B) → Disjoint A (unionOf L)
  | [], _ => by
      show Disjoint A ∅
      exact Finset.disjoint_empty_right _
  | B :: L, h => by
      show Disjoint A (B ∪ unionOf L)
      rw [Finset.disjoint_union_right]
      exact ⟨h B (by simp), disj_union A L (fun C hC => h C (by simp [hC]))⟩

lemma cube (g : Finset ℕ → ℚ) (c : ℚ) : ∀ (L : List (Finset ℕ)) (Y : Finset ℕ), L ≠ [] →
    L.Pairwise Disjoint →
    (∀ L' : List (Finset ℕ), L'.Sublist L → L' ≠ [] → g (symmDiff (unionOf L') Y) = c) →
    Ds L g Y = g Y - c
  | [], _, h, _, _ => (h rfl).elim
  | A :: L, Y, _, hpw, hs => by
      rw [List.pairwise_cons] at hpw
      have hA : g (symmDiff A Y) = c := by
        have hz := hs [A] (List.Sublist.cons₂ A (List.nil_sublist L)) (by simp)
        rwa [show unionOf [A] = A from Finset.union_empty A] at hz
      have e : Ds (A :: L) g Y = Ds L g Y - Ds L g (symmDiff A Y) := rfl
      rw [e]
      by_cases hL : L = []
      · subst hL
        show g Y - g (symmDiff A Y) = g Y - c
        rw [hA]
      · have h1 := cube g c L Y hL hpw.2 (fun L' hs' hne => hs L' (List.Sublist.cons A hs') hne)
        have h2 := cube g c L (symmDiff A Y) hL hpw.2 (fun L' hs' hne => by
          have hd : Disjoint A (unionOf L') :=
            disj_union A L' (fun B hB => hpw.1 B (hs'.subset hB))
          have hz := hs (A :: L') (List.Sublist.cons₂ A hs') (by simp)
          have e2 : A ∪ unionOf L' = symmDiff A (unionOf L') := by
            ext x
            have hx : x ∈ A → x ∉ unionOf L' := fun h => Finset.disjoint_left.mp hd h
            rw [Finset.mem_union, Finset.mem_symmDiff]
            tauto
          have e3 : symmDiff (unionOf L') (symmDiff A Y) = symmDiff (unionOf (A :: L')) Y := by
            show _ = symmDiff (A ∪ unionOf L') Y
            rw [e2, symmDiff_assoc]
            exact sd_lc _ _ _
          rw [e3]
          exact hz)
        rw [h1, h2, hA]
        ring

theorem main : Hypothesis → Result := by
  intro H p q hp hq hall
  apply H p q hp hq
  intro v hv m hm
  obtain ⟨p', hp', hpp', L, hLlen, hLpw, hLA, hLiso⟩ := hall m
  have h1 : v p = v p' := hv p p' hp hp' hpp'
  have hvan : ∀ Y, Ds L (flipVal v p') Y = 0 :=
    vanish (m + 1) (Finset.range p'.2.length) (flipVal v p') (single_vanish v m hm p' hp')
      L hLlen hLpw (fun A hA j hj => Finset.mem_range.mpr ((hLA A hA).2 j hj))
  have hcube := cube (flipVal v p') (v q) L ∅
    (by intro h; rw [h] at hLlen; simp at hLlen) hLpw
    (fun L' hs hne => by
      rw [sd_empty_right]
      exact hv _ _ (knot_flipAt p' hp' _) hq (hLiso L' hs hne))
  have h0 : flipVal v p' ∅ = v p' := by simp [flipVal, flipAt_empty]
  linarith [hvan ∅]
