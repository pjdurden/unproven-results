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
/-- The unknot: the closure of the empty braid on one strand. -/
def unknot : ℕ × BWord := (1, [])

/-- Ohyama's n-triviality for a braid diagram: `n` pairwise disjoint nonempty groups of
crossings such that changing the crossings in any nonempty union of groups gives the unknot. -/
def NTrivial (n : ℕ) (p : ℕ × BWord) : Prop :=
  ∃ Gs : List (Finset ℕ), Gs.length = n ∧ Gs.Pairwise Disjoint ∧
    (∀ G ∈ Gs, G.Nonempty) ∧
    (∀ G ∈ Gs, ∀ j ∈ G, j < p.2.length) ∧
    ∀ Is : List (Finset ℕ), Is.Sublist Gs → Is ≠ [] →
      Isotopic (p.1, flipAt (Is.foldr (· ∪ ·) ∅) p.2) unknot

/-- A knot which, for every `n`, has an n-trivial diagram, is the unknot. -/
def Result : Prop :=
  ∀ p : ℕ × BWord, IsKnotWord p →
    (∀ n : ℕ, ∃ q : ℕ × BWord, IsKnotWord q ∧ Isotopic p q ∧ NTrivial n q) →
    Isotopic p unknot

-- @@ Proof
lemma flipAt_fst (T : Finset ℕ) (w : BWord) : (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro j h1 h2
    by_cases hj : j ∈ T <;> simp [flipAt, hj]

lemma length_flipAt (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  simp [flipAt]

lemma flipAt_flipAt (R T : Finset ℕ) (w : BWord) :
    flipAt T (flipAt R w) = flipAt (symmDiff R T) w := by
  apply List.ext_getElem (by simp [flipAt])
  intro j h1 h2
  by_cases hR : j ∈ R <;> by_cases hT : j ∈ T <;> simp [flipAt, hR, hT, Finset.mem_symmDiff]

lemma strandPerm_flip (T : Finset ℕ) (w : BWord) : strandPerm (flipAt T w) = strandPerm w := by
  have h : ∀ u : BWord,
      strandPerm u = ((u.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
    intro u
    unfold strandPerm
    rw [List.map_map]
    rfl
  rw [h, h, flipAt_fst]

lemma valid_flip {n : ℕ} {w : BWord} (T : Finset ℕ) (h : Valid n w) : Valid n (flipAt T w) := by
  intro x hx
  have hx' : x.1 ∈ (flipAt T w).map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [flipAt_fst] at hx'
  obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx'
  rw [← hxy]
  exact h y hy

lemma knot_flip {p : ℕ × BWord} (hp : IsKnotWord p) (T : Finset ℕ) :
    IsKnotWord (p.1, flipAt T p.2) := by
  refine ⟨hp.1, valid_flip T hp.2.1, fun k hk => ?_⟩
  obtain ⟨m, hm⟩ := hp.2.2 k hk
  refine ⟨m, ?_⟩
  show (strandPerm (flipAt T p.2) ^ m) 0 = k
  rw [strandPerm_flip]
  exact hm

lemma unknot_isKnot : IsKnotWord unknot := by
  refine ⟨le_refl 1, fun x hx => by simp [unknot] at hx, fun k hk => ⟨0, ?_⟩⟩
  have hk0 : k = 0 := by simp [unknot] at hk; exact hk
  subst hk0
  simp

lemma sd_empty (X : Finset ℕ) : symmDiff X ∅ = X := by
  ext x; simp [Finset.mem_symmDiff]

lemma empty_sd (X : Finset ℕ) : symmDiff ∅ X = X := by
  ext x; simp [Finset.mem_symmDiff]

lemma insert_eq_sd {a : ℕ} {T : Finset ℕ} (h : a ∉ T) : insert a T = symmDiff T {a} := by
  ext x
  by_cases hx : x = a
  · subst hx; simp [Finset.mem_symmDiff, h]
  · simp [Finset.mem_symmDiff, hx]

/-- Vanishing of all alternating sums over `k` crossings taken from `U`, at every base set. -/
def VanishOn (U : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℚ) : Prop :=
  ∀ R S : Finset ℕ, S ⊆ U → S.card = k →
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * f (symmDiff R T) = 0

lemma vanish_mono {U V : Finset ℕ} {k : ℕ} {f : Finset ℕ → ℚ} (h : U ⊆ V)
    (hf : VanishOn V k f) : VanishOn U k f :=
  fun R S hS hc => hf R S (hS.trans h) hc

lemma vanish_congr {U : Finset ℕ} {k : ℕ} {f g : Finset ℕ → ℚ} (h : ∀ X, f X = g X)
    (hf : VanishOn U k f) : VanishOn U k g := by
  have : f = g := funext h
  subst this
  exact hf

lemma vanish_add {U : Finset ℕ} {k : ℕ} {f g : Finset ℕ → ℚ} (hf : VanishOn U k f)
    (hg : VanishOn U k g) : VanishOn U k (fun X => f X + g X) := by
  intro R S hS hc
  simp only [mul_add, Finset.sum_add_distrib, hf R S hS hc, hg R S hS hc, add_zero]

lemma vanish_shift {U : Finset ℕ} {k : ℕ} {f : Finset ℕ → ℚ} (A : Finset ℕ)
    (hf : VanishOn U k f) : VanishOn U k (fun X => f (symmDiff X A)) := by
  intro R S hS hc
  have := hf (symmDiff R A) S hS hc
  rw [← this]
  apply Finset.sum_congr rfl
  intro T _
  show (-1 : ℚ) ^ T.card * f (symmDiff (symmDiff R T) A) =
    (-1 : ℚ) ^ T.card * f (symmDiff (symmDiff R A) T)
  rw [symmDiff_assoc, symmDiff_assoc, symmDiff_comm T A]

lemma vanish_single {U : Finset ℕ} {k : ℕ} {f : Finset ℕ → ℚ} {a : ℕ}
    (hf : VanishOn U (k + 1) f) (ha : a ∈ U) :
    VanishOn (U.erase a) k (fun X => f X - f (symmDiff X {a})) := by
  intro R S hS hc
  have haS : a ∉ S := fun h => by simpa using hS h
  have h1 := hf R (insert a S) (Finset.insert_subset ha (hS.trans (Finset.erase_subset a U)))
    (by simp [haS, hc])
  rw [Finset.sum_powerset_insert haS] at h1
  have h2 : ∀ T ∈ S.powerset, (-1 : ℚ) ^ (insert a T).card * f (symmDiff R (insert a T)) =
      -((-1 : ℚ) ^ T.card * f (symmDiff (symmDiff R T) {a})) := by
    intro T hT
    have haT : a ∉ T := fun h => haS (Finset.mem_powerset.1 hT h)
    have hc' : (insert a T).card = T.card + 1 := by simp [haT]
    rw [hc', insert_eq_sd haT, ← symmDiff_assoc, pow_succ]
    ring
  have h3 : ∑ T ∈ S.powerset, (-1 : ℚ) ^ (insert a T).card * f (symmDiff R (insert a T)) =
      -∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * f (symmDiff (symmDiff R T) {a}) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl h2
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [h1, h3]

lemma vanish_group {U : Finset ℕ} {k : ℕ} {f : Finset ℕ → ℚ} (hf : VanishOn U (k + 1) f) :
    ∀ G : Finset ℕ, G ⊆ U → VanishOn (U \ G) k (fun X => f X - f (symmDiff X G)) := by
  intro G
  refine Finset.induction_on G ?_ ?_
  · intro _ R S _ _
    simp [sd_empty]
  · intro a s has ih hsub
    have haU : a ∈ U := hsub (Finset.mem_insert_self a s)
    have hsU : s ⊆ U := (Finset.subset_insert a s).trans hsub
    have h1 : U \ insert a s ⊆ U.erase a := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or] at hx ⊢
      exact ⟨hx.2.1, hx.1⟩
    have h2 : U \ insert a s ⊆ U \ s := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    exact vanish_congr
      (fun X => by
        simp only [insert_eq_sd has]
        rw [symmDiff_comm s {a}, ← symmDiff_assoc]
        ring)
      (vanish_add (vanish_mono h1 (vanish_single hf haU))
        (vanish_mono h2 (vanish_shift {a} (ih hsU))))

/-- Iterated difference along a list of groups of crossings. -/
def altSum : (Finset ℕ → ℚ) → List (Finset ℕ) → Finset ℕ → ℚ
  | f, [] => f
  | f, G :: Gs => altSum (fun X => f X - f (symmDiff X G)) Gs

theorem alt_zero : ∀ (Gs : List (Finset ℕ)) (U : Finset ℕ) (f : Finset ℕ → ℚ),
    (∀ G ∈ Gs, G ⊆ U) → Gs.Pairwise Disjoint → VanishOn U Gs.length f →
    ∀ R, altSum f Gs R = 0
  | [], U, f, _, _, hV, R => by
    have := hV R ∅ (Finset.empty_subset _) (by simp)
    simpa [altSum, sd_empty] using this
  | G :: Gs, U, f, hsub, hdisj, hV, R => by
    rw [List.pairwise_cons] at hdisj
    show altSum (fun X => f X - f (symmDiff X G)) Gs R = 0
    exact alt_zero Gs (U \ G) _
      (fun H hH x hx => Finset.mem_sdiff.2
        ⟨hsub H (by simp [hH]) hx, fun hxG => Finset.disjoint_left.1 (hdisj.1 H hH) hxG hx⟩)
      hdisj.2 (vanish_group (k := Gs.length) hV G (hsub G (by simp))) R

theorem alt_eval : ∀ (Gs : List (Finset ℕ)) (g : Finset ℕ → ℚ) (R : Finset ℕ),
    (∀ Is : List (Finset ℕ), Is.Sublist Gs → Is ≠ [] →
      g (symmDiff R (Is.foldr symmDiff ∅)) = 0) →
    altSum g Gs R = g R
  | [], g, R, _ => rfl
  | G :: Gs, g, R, h => by
    show altSum (fun X => g X - g (symmDiff X G)) Gs R = g R
    rw [alt_eval Gs _ R]
    · have h1 := h [G] (List.Sublist.cons₂ G (List.nil_sublist Gs)) (List.cons_ne_nil _ _)
      simp only [List.foldr, sd_empty] at h1
      show g R - g (symmDiff R G) = g R
      rw [h1, sub_zero]
    · intro Is hIs hne
      have h2 := h Is (List.Sublist.cons G hIs) hne
      have h3 := h (G :: Is) (List.Sublist.cons₂ G hIs) (List.cons_ne_nil _ _)
      simp only [List.foldr] at h3
      rw [symmDiff_comm G, ← symmDiff_assoc] at h3
      show g _ - g _ = 0
      rw [h2, h3, sub_zero]

lemma alt_const_shift (f : Finset ℕ → ℚ) (c : ℚ) (G : Finset ℕ) (Gs : List (Finset ℕ))
    (R : Finset ℕ) : altSum f (G :: Gs) R = altSum (fun X => f X - c) (G :: Gs) R := by
  show altSum (fun X => f X - f (symmDiff X G)) Gs R =
    altSum (fun X => (f X - c) - (f (symmDiff X G) - c)) Gs R
  rw [show (fun X => (f X - c) - (f (symmDiff X G) - c)) =
    (fun X => f X - f (symmDiff X G)) from funext fun X => by ring]

lemma disj_foldr (G : Finset ℕ) : ∀ Is : List (Finset ℕ), (∀ H ∈ Is, Disjoint G H) →
    Disjoint G (Is.foldr (· ∪ ·) ∅)
  | [], _ => by simp
  | H :: Is, h => by
    simp only [List.foldr]
    exact Finset.disjoint_union_right.2
      ⟨h H (by simp), disj_foldr G Is (fun K hK => h K (by simp [hK]))⟩

lemma foldr_sd : ∀ Is : List (Finset ℕ), Is.Pairwise Disjoint →
    Is.foldr symmDiff ∅ = Is.foldr (· ∪ ·) ∅
  | [], _ => rfl
  | G :: Is, h => by
    rw [List.pairwise_cons] at h
    simp only [List.foldr]
    rw [foldr_sd Is h.2, (disj_foldr G Is h.1).symmDiff_eq_sup, Finset.sup_eq_union]

lemma key (f : Finset ℕ → ℚ) (c : ℚ) (U : Finset ℕ) (Gs : List (Finset ℕ)) (hne : Gs ≠ [])
    (hsub : ∀ G ∈ Gs, G ⊆ U) (hd : Gs.Pairwise Disjoint) (hV : VanishOn U Gs.length f)
    (hval : ∀ Is : List (Finset ℕ), Is.Sublist Gs → Is ≠ [] → f (Is.foldr symmDiff ∅) = c) :
    f ∅ = c := by
  cases Gs with
  | nil => exact absurd rfl hne
  | cons G Gs' =>
    have h0 := alt_zero (G :: Gs') U f hsub hd hV ∅
    rw [alt_const_shift f c, alt_eval] at h0
    · have h0' : f ∅ - c = 0 := h0
      linarith
    · intro Is hIs hne'
      show f (symmDiff ∅ (Is.foldr symmDiff ∅)) - c = 0
      rw [empty_sd, hval Is hIs hne', sub_self]

theorem main : Hypothesis → Result := by
  intro H p hp htriv
  apply H p unknot hp unknot_isKnot
  intro v hv m hfin
  obtain ⟨q, hq, hpq, Gs, hlen, hdisj, _hne, hrange, hiso⟩ := htriv (m + 1)
  rw [hv p q hp hq hpq]
  have hfl := key (fun X => v (q.1, flipAt X q.2)) (v unknot) (Finset.range q.2.length) Gs
    (by rintro rfl; simp at hlen)
    (fun G hG j hj => Finset.mem_range.2 (hrange G hG j hj)) hdisj
    (by
      rw [hlen]
      intro R S hS hc
      have := hfin (q.1, flipAt R q.2) (knot_flip hq R) S hc (fun j hj => by
        show j < (flipAt R q.2).length
        rw [length_flipAt]
        exact Finset.mem_range.1 (hS hj))
      rw [← this]
      apply Finset.sum_congr rfl
      intro T _
      simp only [flipAt_flipAt])
    (fun Is hIs hne => by
      show v (q.1, flipAt (Is.foldr symmDiff ∅) q.2) = v unknot
      rw [foldr_sd Is (List.Pairwise.sublist hIs hdisj)]
      exact hv _ _ (knot_flip hq _) unknot_isKnot (hiso Is hIs hne))
  have h' : v (q.1, flipAt ∅ q.2) = v unknot := hfl
  rw [flipAt_empty] at h'
  exact h'
