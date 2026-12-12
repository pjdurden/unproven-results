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
/-- A Vassiliev invariant: a rational knot invariant of finite type of some order. -/
def IsVassiliev (v : ℕ × BWord → ℚ) : Prop :=
  IsKnotInvariant v ∧ ∃ m : ℕ, IsFiniteType v m

/-- For any finite list of pairwise non-isotopic knots, a single Vassiliev invariant
takes pairwise distinct values on them. -/
def Result : Prop :=
  ∀ L : List (ℕ × BWord), (∀ p ∈ L, IsKnotWord p) →
    L.Pairwise (fun p q => ¬ Isotopic p q) →
    ∃ v : ℕ × BWord → ℚ, IsVassiliev v ∧ L.Pairwise (fun p q => v p ≠ v q)

-- @@ Proof
theorem flipAt_length (T : Finset ℕ) (w : BWord) : (flipAt T w).length = w.length := by
  simp [flipAt]

theorem flipAt_map_fst (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    first
      | (simp only [List.getElem_map, flipAt, List.getElem_mapIdx]; split_ifs <;> rfl)
      | (simp [flipAt]; split_ifs <;> simp)
      | simp [flipAt]

theorem valid_flipAt {n : ℕ} {w : BWord} (T : Finset ℕ) (h : Valid n w) :
    Valid n (flipAt T w) := by
  intro x hx
  have hm : x.1 ∈ (flipAt T w).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [flipAt_map_fst] at hm
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
  rw [← hyx]
  exact h y hy

theorem strandPerm_flipAt (T : Finset ℕ) (w : BWord) :
    strandPerm (flipAt T w) = strandPerm w := by
  have h : ∀ u : BWord, u.map (fun x => Equiv.swap x.1 (x.1 + 1))
      = (u.map Prod.fst).map (fun i => Equiv.swap i (i + 1)) := by
    intro u
    rw [List.map_map]
    rfl
  unfold strandPerm
  first
    | (rw [h, h, flipAt_map_fst])
    | (simp only [h, flipAt_map_fst])

theorem isKnotWord_flipAt {p : ℕ × BWord} (T : Finset ℕ) (hp : IsKnotWord p) :
    IsKnotWord (p.1, flipAt T p.2) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, valid_flipAt T h2, ?_⟩
  intro k hk
  show ∃ m : ℕ, (strandPerm (flipAt T p.2) ^ m) 0 = k
  rw [strandPerm_flipAt]
  exact h3 k hk

theorem flipAt_insert {j : ℕ} {T : Finset ℕ} (hj : j ∉ T) (w : BWord) :
    flipAt (insert j T) w = flipAt T (flipAt {j} w) := by
  apply List.ext_getElem
  · simp [flipAt]
  · intro i h1 h2
    simp only [flipAt, List.getElem_mapIdx, Finset.mem_insert, Finset.mem_singleton]
    by_cases hij : i = j
    · subst hij
      simp [hj]
    · by_cases hiT : i ∈ T <;> simp [hij, hiT]

theorem finiteType_succ {v : ℕ × BWord → ℚ} {m : ℕ} (hv : IsFiniteType v m) :
    IsFiniteType v (m + 1) := by
  intro p hp S hS hlt
  have hpos : 0 < S.card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hjS : j ∉ S.erase j := by simp
  have hcard : (S.erase j).card = m + 1 := by
    rw [Finset.card_erase_of_mem hj]; omega
  have hlt' : ∀ i ∈ S.erase j, i < p.2.length :=
    fun i hi => hlt i (Finset.mem_of_mem_erase hi)
  have e1 := hv p hp (S.erase j) hcard hlt'
  have e2 : ∑ T ∈ (S.erase j).powerset,
      (-1 : ℚ) ^ T.card * v (p.1, flipAt T (flipAt {j} p.2)) = 0 :=
    hv (p.1, flipAt {j} p.2) (isKnotWord_flipAt {j} hp) (S.erase j) hcard
      (by
        intro i hi
        show i < (flipAt {j} p.2).length
        rw [flipAt_length]
        exact hlt' i hi)
  have h3 : ∀ t ∈ (S.erase j).powerset,
      (-1 : ℚ) ^ (insert j t).card * v (p.1, flipAt (insert j t) p.2)
        = -((-1 : ℚ) ^ t.card * v (p.1, flipAt t (flipAt {j} p.2))) := by
    intro t ht
    have hjt : j ∉ t := fun h => hjS (Finset.mem_powerset.mp ht h)
    have hc : (insert j t).card = t.card + 1 := by
      first
        | exact Finset.card_insert_of_notMem hjt
        | exact Finset.card_insert_of_not_mem hjt
        | simp [hjt]
    rw [hc, flipAt_insert hjt]
    ring
  rw [← Finset.insert_erase hj, Finset.sum_powerset_insert hjS, e1, zero_add,
    Finset.sum_congr rfl h3, Finset.sum_neg_distrib, e2, neg_zero]

theorem finiteType_mono {v : ℕ × BWord → ℚ} {m m' : ℕ} (h : m ≤ m')
    (hv : IsFiniteType v m) : IsFiniteType v m' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact finiteType_succ ih

theorem finiteType_add_smul {u g : ℕ × BWord → ℚ} {m : ℕ} (hu : IsFiniteType u m)
    (hg : IsFiniteType g m) (c : ℚ) : IsFiniteType (fun x => u x + c * g x) m := by
  intro p hp S hS hlt
  have e1 := hu p hp S hS hlt
  have e2 := hg p hp S hS hlt
  have hsplit : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
        (u (p.1, flipAt T p.2) + c * g (p.1, flipAt T p.2))
      = ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * u (p.1, flipAt T p.2)
        + c * ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * g (p.1, flipAt T p.2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun T _ => by ring)
  show ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
      (u (p.1, flipAt T p.2) + c * g (p.1, flipAt T p.2)) = 0
  rw [hsplit, e1, e2]
  ring

theorem invariant_add_smul {u g : ℕ × BWord → ℚ} (hu : IsKnotInvariant u)
    (hg : IsKnotInvariant g) (c : ℚ) : IsKnotInvariant (fun x => u x + c * g x) := by
  intro p q hp hq hpq
  show u p + c * g p = u q + c * g q
  rw [hu p q hp hq hpq, hg p q hp hq hpq]

theorem isVassiliev_zero : IsVassiliev (fun _ => 0) := by
  refine ⟨fun _ _ _ _ _ => rfl, 0, ?_⟩
  intro p _ S _ _
  simp

theorem exists_not_mem_rat (s : Finset ℚ) : ∃ c : ℚ, c ∉ s := by
  refine ⟨s.sum (fun q => |q|) + 1, fun hmem => ?_⟩
  have h1 : |s.sum (fun q => |q|) + 1| ≤ s.sum (fun q => |q|) :=
    Finset.single_le_sum (f := fun q => |q|) (fun q _ => abs_nonneg q) hmem
  have h2 := le_abs_self (s.sum (fun q => |q|) + 1)
  linarith

theorem sep_pairs (R : (ℕ × BWord) × (ℕ × BWord) → Prop) :
    ∀ P : List ((ℕ × BWord) × (ℕ × BWord)),
      (∀ x ∈ P, R x → ∃ g, IsVassiliev g ∧ g x.1 ≠ g x.2) →
      ∃ v, IsVassiliev v ∧ ∀ x ∈ P, R x → v x.1 ≠ v x.2 := by
  intro P
  induction P with
  | nil => intro _; exact ⟨fun _ => 0, isVassiliev_zero, by simp⟩
  | cons a P ih =>
    intro hP
    obtain ⟨u, ⟨hu1, m1, hu2⟩, hu⟩ :=
      ih (fun x hx => hP x (List.mem_cons.mpr (Or.inr hx)))
    by_cases hRa : R a
    · obtain ⟨g, ⟨hg1, m2, hg2⟩, hg⟩ := hP a (List.mem_cons.mpr (Or.inl rfl)) hRa
      obtain ⟨c, hc⟩ := exists_not_mem_rat
        ((a :: P).map (fun x => -(u x.1 - u x.2) / (g x.1 - g x.2))).toFinset
      refine ⟨fun x => u x + c * g x, ⟨invariant_add_smul hu1 hg1 c, max m1 m2,
        finiteType_add_smul (finiteType_mono (le_max_left m1 m2) hu2)
          (finiteType_mono (le_max_right m1 m2) hg2) c⟩, ?_⟩
      intro x hx hRx
      show u x.1 + c * g x.1 ≠ u x.2 + c * g x.2
      by_cases hgx : g x.1 = g x.2
      · have hux : u x.1 ≠ u x.2 := by
          rcases List.mem_cons.mp hx with h | h
          · subst h; exact absurd hgx hg
          · exact hu x h hRx
        rw [hgx]
        intro h
        exact hux (by linear_combination h)
      · intro h
        apply hc
        have hne : g x.1 - g x.2 ≠ 0 := sub_ne_zero.mpr hgx
        have hval : -(u x.1 - u x.2) / (g x.1 - g x.2) = c := by
          rw [div_eq_iff hne]
          linear_combination (-1 : ℚ) * h
        rw [← hval]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · refine ⟨u, ⟨hu1, m1, hu2⟩, fun x hx hRx => ?_⟩
      rcases List.mem_cons.mp hx with h | h
      · subst h; exact absurd hRx hRa
      · exact hu x h hRx

theorem main : Hypothesis → Result := by
  intro hH L hL hP
  have hsep : ∀ x ∈ (L.toFinset ×ˢ L.toFinset).toList, ¬ Isotopic x.1 x.2 →
      ∃ g, IsVassiliev g ∧ g x.1 ≠ g x.2 := by
    intro x hx hxi
    have hx' := Finset.mem_product.mp (Finset.mem_toList.mp hx)
    have h1 := hL x.1 (List.mem_toFinset.mp hx'.1)
    have h2 := hL x.2 (List.mem_toFinset.mp hx'.2)
    by_contra hcon
    exact hxi (hH x.1 x.2 h1 h2 (fun v hv m hm =>
      Classical.byContradiction fun hne => hcon ⟨v, ⟨hv, m, hm⟩, hne⟩))
  obtain ⟨v, hv, hvsep⟩ := sep_pairs (fun x => ¬ Isotopic x.1 x.2) _ hsep
  refine ⟨v, hv, ?_⟩
  refine hP.imp_of_mem ?_
  intro a b ha hb hab
  exact hvsep (a, b) (Finset.mem_toList.mpr (Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb⟩)) hab

theorem reverse : Result → Hypothesis := by
  intro hR p q hp hq hall
  by_contra hpq
  have hL : ∀ x ∈ [p, q], IsKnotWord x := by
    intro x hx
    rcases List.mem_cons.mp hx with h | hx'
    · rw [h]; exact hp
    · rcases List.mem_cons.mp hx' with h | hx''
      · rw [h]; exact hq
      · exact absurd hx'' (by simp)
  have hP2 : [p, q].Pairwise (fun a b => ¬ Isotopic a b) := by simp [hpq]
  obtain ⟨v, ⟨hv1, m, hm⟩, hsep⟩ := hR [p, q] hL hP2
  have hne : v p ≠ v q := by simpa using hsep
  exact hne (hall v hv1 m hm)
