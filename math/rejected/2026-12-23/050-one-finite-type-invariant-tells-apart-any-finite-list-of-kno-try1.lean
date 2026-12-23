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
/-- For every finite list of knots there is a single finite type knot invariant whose
values agree on two knots of the list exactly when the knots are isotopic. -/
def Result : Prop :=
  ∀ F : Finset (ℕ × BWord), (∀ p ∈ F, IsKnotWord p) →
    ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
      ∀ p ∈ F, ∀ q ∈ F, (v p = v q ↔ Isotopic p q)

-- @@ Proof
lemma flipAt_length (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

lemma flipAt_fst (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    first
      | (simp only [List.getElem_map, flipAt, List.getElem_mapIdx]; split_ifs <;> rfl)
      | simp [flipAt]
      | (simp [flipAt]; split_ifs <;> simp)

lemma flipAt_insert (j : ℕ) (T : Finset ℕ) (hj : j ∉ T) (w : BWord) :
    flipAt (insert j T) w = flipAt T (flipAt {j} w) := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    by_cases hij : i = j
    · subst hij
      first
        | simp [flipAt, List.getElem_mapIdx, hj]
        | simp [flipAt, hj]
    · by_cases hiT : i ∈ T
      · first
          | simp [flipAt, List.getElem_mapIdx, hij, hiT]
          | simp [flipAt, hij, hiT]
      · first
          | simp [flipAt, List.getElem_mapIdx, hij, hiT]
          | simp [flipAt, hij, hiT]

lemma strandPerm_eq (w : BWord) :
    strandPerm w = ((w.map Prod.fst).map fun i => Equiv.swap i (i + 1)).prod := by
  first
    | simp [strandPerm, List.map_map, Function.comp_def]
    | (unfold strandPerm; rw [List.map_map]; rfl)

lemma isKnotWord_flip (p : ℕ × BWord) (hp : IsKnotWord p) (T : Finset ℕ) :
    IsKnotWord (p.1, flipAt T p.2) := by
  unfold IsKnotWord at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, ?_, ?_⟩
  · intro x hx
    have hm : x.1 ∈ (flipAt T p.2).map Prod.fst := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [flipAt_fst] at hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hm
    rw [← hyx]
    exact h2 y hy
  · intro k hk
    have e : strandPerm (flipAt T p.2) = strandPerm p.2 := by
      rw [strandPerm_eq, strandPerm_eq, flipAt_fst]
    show ∃ m : ℕ, ((strandPerm (flipAt T p.2)) ^ m) 0 = k
    rw [e]
    exact h3 k hk

lemma ft_succ (v : ℕ × BWord → ℚ) (m : ℕ) (h : IsFiniteType v m) :
    IsFiniteType v (m + 1) := by
  intro p hp S hS hlt
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hS]; omega
  obtain ⟨j, hj⟩ := hne
  have hS' : (S.erase j).card = m + 1 := by
    simp [Finset.card_erase_of_mem hj, hS]
  have hSeq : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
  have hnot : j ∉ S.erase j := by simp
  have h1 := h p hp (S.erase j) hS' (fun i hi => hlt i (Finset.mem_of_mem_erase hi))
  have h3 := h (p.1, flipAt {j} p.2) (isKnotWord_flip p hp {j}) (S.erase j) hS'
    (by
      intro i hi
      show i < (flipAt {j} p.2).length
      rw [flipAt_length]
      exact hlt i (Finset.mem_of_mem_erase hi))
  have key : ∀ t ∈ (S.erase j).powerset,
      (-1 : ℚ) ^ (insert j t).card * v (p.1, flipAt (insert j t) p.2)
        = -((-1 : ℚ) ^ t.card * v (p.1, flipAt t (flipAt {j} p.2))) := by
    intro t ht
    have hjt : j ∉ t := by
      intro hjt
      have := Finset.mem_powerset.1 ht hjt
      simp at this
    rw [Finset.card_insert_eq_ite, if_neg hjt, flipAt_insert j t hjt, pow_succ]
    ring
  rw [hSeq, Finset.sum_powerset_insert hnot, h1, zero_add,
    Finset.sum_congr rfl key, Finset.sum_neg_distrib, neg_eq_zero]
  exact h3

lemma ft_mono {v : ℕ × BWord → ℚ} {m m' : ℕ} (h : IsFiniteType v m) (hle : m ≤ m') :
    IsFiniteType v m' := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ft_succ v _ ih

lemma ft_add (v w : ℕ × BWord → ℚ) (t : ℚ) (m : ℕ)
    (hv : IsFiniteType v m) (hw : IsFiniteType w m) :
    IsFiniteType (fun x => v x + t * w x) m := by
  intro p hp S hS hl
  show ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      (v (p.1, flipAt T p.2) + t * w (p.1, flipAt T p.2)) = 0
  have e : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      (v (p.1, flipAt T p.2) + t * w (p.1, flipAt T p.2))
      = ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (p.1, flipAt T p.2)
        + t * ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * w (p.1, flipAt T p.2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [e, hv p hp S hS hl, hw p hp S hS hl]
  ring

lemma inv_add (v w : ℕ × BWord → ℚ) (t : ℚ)
    (hv : IsKnotInvariant v) (hw : IsKnotInvariant w) :
    IsKnotInvariant (fun x => v x + t * w x) := by
  intro p q hp hq h
  show v p + t * w p = v q + t * w q
  rw [hv p q hp hq h, hw p q hp hq h]

lemma sep (hH : Hypothesis) (D : Finset ((ℕ × BWord) × (ℕ × BWord)))
    (hD : ∀ d ∈ D, IsKnotWord d.1 ∧ IsKnotWord d.2 ∧ ¬ Isotopic d.1 d.2) :
    ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
      ∀ d ∈ D, v d.1 ≠ v d.2 := by
  classical
  revert hD
  refine Finset.induction_on D ?_ ?_
  · intro _
    refine ⟨fun _ => 0, fun _ _ _ _ _ => rfl, ⟨0, ?_⟩, by simp⟩
    intro p _ S _ _
    simp
  · intro a D ha ih hD
    obtain ⟨g, hgI, ⟨m1, hgF⟩, hgS⟩ := ih (fun d hd => hD d (Finset.mem_insert_of_mem hd))
    obtain ⟨ha1, ha2, ha3⟩ := hD a (Finset.mem_insert_self a D)
    have hex : ∃ f : ℕ × BWord → ℚ, IsKnotInvariant f ∧
        ∃ m : ℕ, IsFiniteType f m ∧ f a.1 ≠ f a.2 := by
      by_contra hc
      push_neg at hc
      exact ha3 (hH a.1 a.2 ha1 ha2 (fun v hv m hm => hc v hv m hm))
    obtain ⟨f, hfI, m2, hfF, hfa⟩ := hex
    let bad : Finset ℚ :=
      (insert a D).image (fun d => -(g d.1 - g d.2) / (f d.1 - f d.2))
    obtain ⟨t, ht⟩ : ∃ t : ℚ, t ∉ bad := by
      refine ⟨(∑ x ∈ bad, |x|) + 1, fun hm => ?_⟩
      have h1 : |(∑ x ∈ bad, |x|) + 1| ≤ ∑ x ∈ bad, |x| :=
        Finset.single_le_sum (f := fun x : ℚ => |x|) (fun x _ => abs_nonneg x) hm
      linarith [le_abs_self ((∑ x ∈ bad, |x|) + 1)]
    refine ⟨fun x => g x + t * f x, inv_add g f t hgI hfI,
      ⟨max m1 m2, ft_add g f t _ (ft_mono hgF (le_max_left _ _))
        (ft_mono hfF (le_max_right _ _))⟩, ?_⟩
    intro d hd
    show g d.1 + t * f d.1 ≠ g d.2 + t * f d.2
    intro heq
    have htd : t ≠ -(g d.1 - g d.2) / (f d.1 - f d.2) :=
      fun h => ht (Finset.mem_image.2 ⟨d, hd, h.symm⟩)
    by_cases hf : f d.1 = f d.2
    · have hg : g d.1 = g d.2 := by rw [hf] at heq; linarith
      rcases Finset.mem_insert.1 hd with rfl | hdD
      · exact hfa hf
      · exact hgS d hdD hg
    · apply htd
      have hne : f d.1 - f d.2 ≠ 0 := sub_ne_zero.2 hf
      rw [eq_div_iff hne]
      linear_combination heq

theorem main : Hypothesis → Result := by
  intro hH F hF
  classical
  obtain ⟨v, hvI, hvF, hvS⟩ := sep hH ((F ×ˢ F).filter (fun d => ¬ Isotopic d.1 d.2)) (by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_product] at hd
    exact ⟨hF _ hd.1.1, hF _ hd.1.2, hd.2⟩)
  refine ⟨v, hvI, hvF, fun p hp q hq => ⟨fun h => ?_, fun h => hvI p q (hF p hp) (hF q hq) h⟩⟩
  by_contra hc
  exact hvS (p, q) (by rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp, hq⟩, hc⟩) h

theorem reverse : Result → Hypothesis := by
  intro hR p q hp hq hall
  classical
  obtain ⟨v, hvI, ⟨m, hvF⟩, hv⟩ := hR {p, q} (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.1 hx]; exact hq)
  exact (hv p (by simp) q (by simp)).1 (hall v hvI m hvF)
