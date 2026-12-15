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
/-- The word `β` repeated `t` times. -/
def twist (β : BWord) : ℕ → BWord
  | 0 => []
  | t + 1 => twist β t ++ β

/-- Two twist families of knots, the closures of `α β^t` and of `α' β'^t` with `β`, `β'`
pure braids, that are isotopic for infinitely many `t` are isotopic for every `t`. -/
def Result : Prop :=
  ∀ (n n' : ℕ) (α β α' β' : BWord),
    IsKnotWord (n, α) → IsKnotWord (n', α') →
    Valid n β → Valid n' β' →
    strandPerm β = 1 → strandPerm β' = 1 →
    {t : ℕ | Isotopic (n, α ++ twist β t) (n', α' ++ twist β' t)}.Infinite →
    ∀ t : ℕ, Isotopic (n, α ++ twist β t) (n', α' ++ twist β' t)

-- @@ Proof
/-! ### Permutations of words in the generators -/

def sp (l : List ℕ) : Equiv.Perm ℕ := (l.map fun i => Equiv.swap i (i + 1)).prod

lemma sp_append (a b : List ℕ) : sp (a ++ b) = sp a * sp b := by
  unfold sp
  rw [List.map_append, List.prod_append]

lemma sp_cons (i : ℕ) (l : List ℕ) : sp (i :: l) = Equiv.swap i (i + 1) * sp l := by
  unfold sp
  rw [List.map_cons, List.prod_cons]

lemma sp_sq (i : ℕ) : sp [i, i] = 1 := by
  simp [sp]

lemma sp_comm {i j : ℕ} (h : i + 1 < j) : sp [i, j] = sp [j, i] := by
  apply Equiv.ext
  intro x
  simp only [sp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma sp_braid (i : ℕ) : sp [i, i + 1, i] = sp [i + 1, i, i + 1] := by
  apply Equiv.ext
  intro x
  simp only [sp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma sp_fix (x : ℕ) : ∀ l : List ℕ, (∀ i ∈ l, i + 1 < x) → sp l x = x := by
  intro l
  induction l with
  | nil => intro _; simp [sp]
  | cons i l ih =>
    intro h
    have hi : i + 1 < x := h i (by simp)
    have hl : sp l x = x := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [sp_cons, Equiv.Perm.mul_apply, hl]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-! ### The Coxeter relations on words -/

inductive Cox (n : ℕ) : List ℕ → List ℕ → Prop
  | refl (l : List ℕ) : Cox n l l
  | symm {l l' : List ℕ} : Cox n l l' → Cox n l' l
  | trans {a b c : List ℕ} : Cox n a b → Cox n b c → Cox n a c
  | sq (x y : List ℕ) (i : ℕ) (h : i + 1 < n) : Cox n (x ++ [i, i] ++ y) (x ++ y)
  | comm (x y : List ℕ) (i j : ℕ) (h : i + 1 < j) :
      Cox n (x ++ [i, j] ++ y) (x ++ [j, i] ++ y)
  | braid (x y : List ℕ) (i : ℕ) (h : i + 2 < n) :
      Cox n (x ++ [i, i + 1, i] ++ y) (x ++ [i + 1, i, i + 1] ++ y)

lemma cox_ctx {n : ℕ} {l l' : List ℕ} (h : Cox n l l') :
    ∀ p q : List ℕ, Cox n (p ++ l ++ q) (p ++ l' ++ q) := by
  induction h with
  | refl l => intro p q; exact Cox.refl _
  | symm _ ih => intro p q; exact Cox.symm (ih p q)
  | trans _ _ ih1 ih2 => intro p q; exact Cox.trans (ih1 p q) (ih2 p q)
  | sq x y i h =>
    intro p q
    have := Cox.sq (n := n) (p ++ x) (y ++ q) i h
    simpa only [List.append_assoc] using this
  | comm x y i j h =>
    intro p q
    have := Cox.comm (n := n) (p ++ x) (y ++ q) i j h
    simpa only [List.append_assoc] using this
  | braid x y i h =>
    intro p q
    have := Cox.braid (n := n) (p ++ x) (y ++ q) i h
    simpa only [List.append_assoc] using this

lemma sp_cox {n : ℕ} {l l' : List ℕ} (h : Cox n l l') : sp l = sp l' := by
  induction h with
  | refl l => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | sq x y i h => simp only [sp_append, sp_sq, mul_one]
  | comm x y i j h =>
    simp only [sp_append]
    rw [sp_comm h]
  | braid x y i h =>
    simp only [sp_append]
    rw [sp_braid i]

/-- The descending word `[k+d-1, ..., k+1, k]`. -/
def Dn : ℕ → ℕ → List ℕ
  | _, 0 => []
  | k, d + 1 => Dn (k + 1) d ++ [k]

lemma Dn_zero (k : ℕ) : Dn k 0 = [] := rfl

lemma Dn_succ (k d : ℕ) : Dn k (d + 1) = Dn (k + 1) d ++ [k] := rfl

lemma sp_Dn : ∀ d k : ℕ, sp (Dn k d) k = k + d := by
  intro d
  induction d with
  | zero => intro k; rw [Dn_zero]; simp [sp]
  | succ d ih =>
    intro k
    have h1 : sp [k] k = k + 1 := by simp [sp]
    rw [Dn_succ, sp_append, Equiv.Perm.mul_apply, h1, ih]
    omega

lemma Dn_comm (n : ℕ) : ∀ d k i : ℕ, i + 1 < k →
    Cox n (Dn k d ++ [i]) ([i] ++ Dn k d) := by
  intro d
  induction d with
  | zero =>
    intro k i _
    rw [Dn_zero]
    exact Cox.refl [i]
  | succ d ih =>
    intro k i h
    rw [Dn_succ]
    have h1 : Cox n (Dn (k + 1) d ++ [k] ++ [i]) (Dn (k + 1) d ++ [i] ++ [k]) := by
      have := (Cox.comm (n := n) (Dn (k + 1) d) [] i k h).symm
      simpa only [List.append_assoc, List.append_nil, List.cons_append,
        List.nil_append] using this
    have h2 := cox_ctx (ih (k + 1) i (by omega)) [] [k]
    refine h1.trans ?_
    simpa only [List.append_assoc, List.append_nil, List.cons_append,
      List.nil_append] using h2

lemma Dn_shift (n : ℕ) : ∀ d k j : ℕ, k ≤ j → j + 1 < k + d → k + d < n →
    Cox n (Dn k d ++ [j + 1]) ([j] ++ Dn k d) := by
  intro d
  induction d with
  | zero => intro k j h1 h2 _; omega
  | succ d ih =>
    intro k j h1 h2 h3
    by_cases hj : j = k
    · cases d with
      | zero => omega
      | succ d =>
        rw [hj, Dn_succ, Dn_succ]
        have b1 : Cox n (Dn (k + 1 + 1) d ++ [k + 1] ++ [k] ++ [k + 1])
            (Dn (k + 1 + 1) d ++ [k] ++ [k + 1] ++ [k]) := by
          have := (Cox.braid (n := n) (Dn (k + 1 + 1) d) [] k (by omega)).symm
          simpa only [List.append_assoc, List.append_nil, List.cons_append,
            List.nil_append] using this
        have b2 := cox_ctx (Dn_comm n d (k + 1 + 1) k (by omega)) [] [k + 1, k]
        refine b1.trans ?_
        simpa only [List.append_assoc, List.append_nil, List.cons_append,
          List.nil_append] using b2
    · rw [Dn_succ]
      have c1 : Cox n (Dn (k + 1) d ++ [k] ++ [j + 1])
          (Dn (k + 1) d ++ [j + 1] ++ [k]) := by
        have := Cox.comm (n := n) (Dn (k + 1) d) [] k (j + 1) (by omega)
        simpa only [List.append_assoc, List.append_nil, List.cons_append,
          List.nil_append] using this
      have c2 := cox_ctx (ih (k + 1) j (by omega) (by omega) (by omega)) [] [k]
      refine c1.trans ?_
      simpa only [List.append_assoc, List.append_nil, List.cons_append,
        List.nil_append] using c2

lemma normal_rev (n m : ℕ) (hm : m + 1 < n) : ∀ r : List ℕ, (∀ i ∈ r, i < m + 1) →
    ∃ (l' : List ℕ) (k d : ℕ), (∀ i ∈ l', i < m) ∧ k + d = m + 1 ∧
      Cox n r.reverse (l' ++ Dn k d) := by
  intro r
  induction r with
  | nil =>
    intro _
    exact ⟨[], m + 1, 0, by simp, rfl, Cox.refl []⟩
  | cons i r ih =>
    intro hr
    obtain ⟨l', k, d, h1, h2, h3⟩ := ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))
    have hi : i < m + 1 := hr i (by simp)
    rw [List.reverse_cons]
    have h4 : Cox n (r.reverse ++ [i]) (l' ++ (Dn k d ++ [i])) := by
      have := cox_ctx h3 [] [i]
      simpa only [List.nil_append, List.append_assoc] using this
    by_cases c1 : i + 1 < k
    · refine ⟨l' ++ [i], k, d, ?_, h2, h4.trans ?_⟩
      · intro j hj
        rw [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | hj
        · exact h1 j hj
        · omega
      · have := cox_ctx (Dn_comm n d k i c1) l' []
        simpa only [List.append_assoc, List.append_nil] using this
    · by_cases c2 : i + 1 = k
      · refine ⟨l', i, d + 1, h1, by omega, ?_⟩
        rw [Dn_succ, c2]
        exact h4
      · by_cases c3 : i = k
        · obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
          subst he
          refine ⟨l', k + 1, e, h1, by omega, h4.trans ?_⟩
          rw [Dn_succ, c3]
          have := Cox.sq (n := n) (l' ++ Dn (k + 1) e) [] k (by omega)
          simpa only [List.append_assoc, List.append_nil, List.cons_append,
            List.nil_append] using this
        · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          subst hj
          refine ⟨l' ++ [j], k, d, ?_, h2, h4.trans ?_⟩
          · intro a ha
            rw [List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | ha
            · exact h1 a ha
            · omega
          · have := cox_ctx (Dn_shift n d k j (by omega) (by omega) (by omega)) l' []
            simpa only [List.append_assoc, List.append_nil] using this

lemma normal (n m : ℕ) (hm : m + 1 < n) (l : List ℕ) (hl : ∀ i ∈ l, i < m + 1) :
    ∃ (l' : List ℕ) (k d : ℕ), (∀ i ∈ l', i < m) ∧ k + d = m + 1 ∧
      Cox n l (l' ++ Dn k d) := by
  have := normal_rev n m hm l.reverse (fun i hi => hl i (List.mem_reverse.1 hi))
  rw [List.reverse_reverse] at this
  exact this

lemma cox_pure (n : ℕ) : ∀ (m : ℕ) (l : List ℕ), (∀ i ∈ l, i < m) → m < n → sp l = 1 →
    Cox n l [] := by
  intro m
  induction m with
  | zero =>
    intro l hl _ _
    cases l with
    | nil => exact Cox.refl []
    | cons a t => exact absurd (hl a (by simp)) (Nat.not_lt_zero _)
  | succ m ih =>
    intro l hl hm hs
    obtain ⟨l', k, d, h1, h2, h3⟩ := normal n m hm l hl
    have e := sp_cox h3
    rw [hs, sp_append] at e
    have e2 : k = sp l' (sp (Dn k d) k) :=
      congrArg (fun p : Equiv.Perm ℕ => p k) e
    have hfix : sp l' (m + 1) = m + 1 :=
      sp_fix (m + 1) l' (fun i hi => by have := h1 i hi; omega)
    have e3 : k = m + 1 := by
      have h5 : sp (Dn k d) k = m + 1 := (sp_Dn d k).trans h2
      rw [h5, hfix] at e2
      exact e2
    have hd : d = 0 := by omega
    subst hd
    have h3' : Cox n l l' := by
      have h6 := h3
      rw [Dn_zero, List.append_nil] at h6
      exact h6
    refine h3'.trans (ih l' h1 (by omega) ?_)
    rw [← sp_cox h3', hs]

/-! ### Crossing changes on words -/

lemma mapIdx_same : ∀ (u : BWord) (g : ℕ → ℕ × Bool → ℕ × Bool),
    (∀ j x, g j x = x) → u.mapIdx g = u := by
  intro u
  induction u with
  | nil => intro g _; simp
  | cons a u ih =>
    intro g H
    rw [List.mapIdx_cons, H 0 a, ih (fun i => g (i + 1)) (fun j x => H (j + 1) x)]

lemma mapIdx_congr' : ∀ (u : BWord) (g h : ℕ → ℕ × Bool → ℕ × Bool),
    (∀ j x, j < u.length → g j x = h j x) → u.mapIdx g = u.mapIdx h := by
  intro u
  induction u with
  | nil => intro g h _; simp
  | cons a u ih =>
    intro g h H
    have h0 : g 0 a = h 0 a := H 0 a (by simp)
    have h1 := ih (fun i => g (i + 1)) (fun i => h (i + 1))
      (fun j x hj => H (j + 1) x (by rw [List.length_cons]; omega))
    rw [List.mapIdx_cons, List.mapIdx_cons, h0, h1]

lemma mapIdx_fst : ∀ (u : BWord) (g : ℕ → ℕ × Bool → ℕ × Bool),
    (∀ j x, (g j x).1 = x.1) → (u.mapIdx g).map Prod.fst = u.map Prod.fst := by
  intro u
  induction u with
  | nil => intro g _; simp
  | cons a u ih =>
    intro g H
    rw [List.mapIdx_cons, List.map_cons, List.map_cons, H 0 a,
      ih (fun i => g (i + 1)) (fun j x => H (j + 1) x)]

lemma flipAt_empty (w : BWord) : flipAt ∅ w = w := by
  unfold flipAt
  apply mapIdx_same
  intro j x
  simp

lemma flip_fst (T : Finset ℕ) (w : BWord) :
    (flipAt T w).map Prod.fst = w.map Prod.fst := by
  unfold flipAt
  apply mapIdx_fst
  intro j x
  by_cases h : j ∈ T <;> simp [h]

lemma flipAt_append (T : Finset ℕ) (w u : BWord) (hT : ∀ j ∈ T, j < w.length) :
    flipAt T (w ++ u) = flipAt T w ++ u := by
  unfold flipAt
  rw [List.mapIdx_append]
  congr 1
  apply mapIdx_same
  intro j x
  have hj : ¬ (j + w.length ∈ T) := fun h => by
    have := hT _ h
    omega
  simp [hj]

lemma flip_last (T : Finset ℕ) (w : BWord) (i : ℕ) (b : Bool) :
    flipAt (insert w.length T) (w ++ [(i, b)]) = flipAt T w ++ [(i, !b)] := by
  unfold flipAt
  rw [List.mapIdx_append]
  have h1 : (w.mapIdx fun j x => if j ∈ insert w.length T then (x.1, !x.2) else x)
      = w.mapIdx fun j x => if j ∈ T then (x.1, !x.2) else x := by
    apply mapIdx_congr'
    intro j x hj
    have hne : j ≠ w.length := by omega
    by_cases hjT : j ∈ T <;> simp [hjT, hne]
  rw [h1]
  simp

/-! ### Functions on words: braid relations and vanishing alternating sums -/

structure BRel (n : ℕ) (f : BWord → ℚ) : Prop where
  cancel : ∀ (a c : BWord) (i : ℕ) (b : Bool), i + 1 < n →
    f (a ++ [(i, b), (i, !b)] ++ c) = f (a ++ c)
  comm : ∀ (a d : BWord) (i j : ℕ) (b e : Bool), i + 1 < j →
    f (a ++ [(i, b), (j, e)] ++ d) = f (a ++ [(j, e), (i, b)] ++ d)
  braid : ∀ (a d : BWord) (i : ℕ), i + 2 < n →
    f (a ++ [(i, true), (i + 1, true), (i, true)] ++ d)
      = f (a ++ [(i + 1, true), (i, true), (i + 1, true)] ++ d)

def VF (k : ℕ) (f : BWord → ℚ) : Prop :=
  ∀ (w : BWord) (S : Finset ℕ), S.card = k → (∀ j ∈ S, j < w.length) →
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * f (flipAt T w) = 0

lemma BRel_tr {n : ℕ} {f : BWord → ℚ} (h : BRel n f) (u : BWord) :
    BRel n (fun w => f (w ++ u)) where
  cancel := by
    intro a c i b hi
    have e := h.cancel a (c ++ u) i b hi
    show f (_ ++ u) = f (_ ++ u)
    simpa only [List.append_assoc] using e
  comm := by
    intro a d i j b e hij
    have e := h.comm a (d ++ u) i j b e hij
    show f (_ ++ u) = f (_ ++ u)
    simpa only [List.append_assoc] using e
  braid := by
    intro a d i hi
    have e := h.braid a (d ++ u) i hi
    show f (_ ++ u) = f (_ ++ u)
    simpa only [List.append_assoc] using e

lemma BRel_sub {n : ℕ} {f g : BWord → ℚ} (hf : BRel n f) (hg : BRel n g) :
    BRel n (fun w => f w - g w) where
  cancel := by
    intro a c i b hi
    have e1 := hf.cancel a c i b hi
    have e2 := hg.cancel a c i b hi
    show f _ - g _ = f _ - g _
    rw [e1, e2]
  comm := by
    intro a d i j b e hij
    have e1 := hf.comm a d i j b e hij
    have e2 := hg.comm a d i j b e hij
    show f _ - g _ = f _ - g _
    rw [e1, e2]
  braid := by
    intro a d i hi
    have e1 := hf.braid a d i hi
    have e2 := hg.braid a d i hi
    show f _ - g _ = f _ - g _
    rw [e1, e2]

lemma VF_congr {k : ℕ} {r g : BWord → ℚ} (d : VF k g) (e : ∀ w, r w = g w) : VF k r := by
  have h : r = g := funext e
  rw [h]
  exact d

lemma VF_zero {k : ℕ} {r : BWord → ℚ} (e : ∀ w, r w = 0) : VF k r := by
  intro w S _ _
  exact Finset.sum_eq_zero (fun T _ => by rw [e, mul_zero])

lemma VF_lin {k : ℕ} {f g r : BWord → ℚ} (hf : VF k f) (hg : VF k g) (a b : ℚ)
    (h : ∀ w, r w = a * f w + b * g w) : VF k r := by
  intro w S hc hS
  have e1 := hf w S hc hS
  have e2 := hg w S hc hS
  have e : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * r (flipAt T w)
      = a * ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * f (flipAt T w)
        + b * ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * g (flipAt T w) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun T _ => by rw [h]; ring)
  rw [e1, e2] at e
  exact e.trans (by ring)

lemma VF_tr {k : ℕ} {f : BWord → ℚ} (h : VF k f) (u : BWord) :
    VF k (fun w => f (w ++ u)) := by
  intro w S hc hS
  have e := h (w ++ u) S hc (fun j hj => by
    rw [List.length_append]
    have := hS j hj
    omega)
  have key : ∀ T ∈ S.powerset, (-1 : ℚ) ^ T.card * f (flipAt T w ++ u)
      = (-1 : ℚ) ^ T.card * f (flipAt T (w ++ u)) := by
    intro T hT
    rw [flipAt_append T w u (fun j hj => hS j (Finset.mem_powerset.1 hT hj))]
  exact (Finset.sum_congr rfl key).trans e

lemma VF_diff {k : ℕ} {f : BWord → ℚ} (h : VF (k + 1) f) (i : ℕ) (b : Bool) :
    VF k (fun w => f (w ++ [(i, b)]) - f (w ++ [(i, !b)])) := by
  intro w S hc hS
  have hn : w.length ∉ S := fun h' => lt_irrefl _ (hS _ h')
  have e := h (w ++ [(i, b)]) (insert w.length S)
    (by rw [Finset.card_insert_of_notMem hn, hc])
    (fun j hj => by
      rw [Finset.mem_insert] at hj
      rw [List.length_append, List.length_singleton]
      rcases hj with hj | hj
      · omega
      · have := hS j hj
        omega)
  rw [Finset.sum_powerset_insert hn, ← Finset.sum_add_distrib] at e
  have key : ∀ T ∈ S.powerset,
      (-1 : ℚ) ^ T.card * (f (flipAt T w ++ [(i, b)]) - f (flipAt T w ++ [(i, !b)]))
      = (-1 : ℚ) ^ T.card * f (flipAt T (w ++ [(i, b)]))
        + (-1 : ℚ) ^ (insert w.length T).card
          * f (flipAt (insert w.length T) (w ++ [(i, b)])) := by
    intro T hT
    have hTS := Finset.mem_powerset.1 hT
    have hT' : ∀ j ∈ T, j < w.length := fun j hj => hS j (hTS hj)
    have hnT : w.length ∉ T := fun h' => hn (hTS h')
    have hcard : (insert w.length T).card = T.card + 1 :=
      Finset.card_insert_of_notMem hnT
    rw [flipAt_append T w _ hT', flip_last T w i b, hcard, pow_succ]
    ring
  exact (Finset.sum_congr rfl key).trans e

/-! ### Appending a pure braid lowers the order -/

def posW (l : List ℕ) : BWord := l.map fun i => (i, true)

lemma cox_sim {n : ℕ} (k : ℕ) {l l' : List ℕ} (hc : Cox n l l') :
    ∀ f : BWord → ℚ, BRel n f → VF (k + 1) f →
      VF k (fun w => f (w ++ posW l) - f (w ++ posW l')) := by
  induction hc with
  | refl l =>
    intro f _ _
    exact VF_zero (fun w => sub_self _)
  | @symm l l' _ ih =>
    intro f hr h
    have d := ih f hr h
    refine VF_lin d d (-1) 0 (fun w => ?_)
    show f (w ++ posW l') - f (w ++ posW l)
      = (-1) * (f (w ++ posW l) - f (w ++ posW l'))
        + 0 * (f (w ++ posW l) - f (w ++ posW l'))
    ring
  | @trans a b c _ _ ih1 ih2 =>
    intro f hr h
    refine VF_lin (ih1 f hr h) (ih2 f hr h) 1 1 (fun w => ?_)
    show f (w ++ posW a) - f (w ++ posW c)
      = 1 * (f (w ++ posW a) - f (w ++ posW b))
        + 1 * (f (w ++ posW b) - f (w ++ posW c))
    ring
  | sq x y i hi =>
    intro f hr h
    have d := VF_tr (VF_diff (VF_tr h (posW y)) i true) (posW x ++ [(i, true)])
    refine VF_congr d (fun w => ?_)
    have c := hr.cancel (w ++ posW x) (posW y) i true hi
    have a1 : w ++ posW (x ++ [i, i] ++ y)
        = w ++ (posW x ++ [(i, true)]) ++ [(i, true)] ++ posW y := by
      simp [posW]
    have a2 : w ++ posW (x ++ y) = w ++ posW x ++ posW y := by
      simp [posW]
    have a3 : w ++ (posW x ++ [(i, true)]) ++ [(i, !true)] ++ posW y
        = w ++ posW x ++ [(i, true), (i, !true)] ++ posW y := by
      simp
    show f (w ++ posW (x ++ [i, i] ++ y)) - f (w ++ posW (x ++ y))
      = f (w ++ (posW x ++ [(i, true)]) ++ [(i, true)] ++ posW y)
        - f (w ++ (posW x ++ [(i, true)]) ++ [(i, !true)] ++ posW y)
    rw [a1, a2, a3, c]
  | comm x y i j hij =>
    intro f hr _
    refine VF_zero (fun w => ?_)
    have c := hr.comm (w ++ posW x) (posW y) i j true true hij
    have a1 : w ++ posW (x ++ [i, j] ++ y)
        = w ++ posW x ++ [(i, true), (j, true)] ++ posW y := by
      simp [posW]
    have a2 : w ++ posW (x ++ [j, i] ++ y)
        = w ++ posW x ++ [(j, true), (i, true)] ++ posW y := by
      simp [posW]
    show f (w ++ posW (x ++ [i, j] ++ y)) - f (w ++ posW (x ++ [j, i] ++ y)) = 0
    rw [a1, a2, c, sub_self]
  | braid x y i hi =>
    intro f hr _
    refine VF_zero (fun w => ?_)
    have c := hr.braid (w ++ posW x) (posW y) i hi
    have a1 : w ++ posW (x ++ [i, i + 1, i] ++ y)
        = w ++ posW x ++ [(i, true), (i + 1, true), (i, true)] ++ posW y := by
      simp [posW]
    have a2 : w ++ posW (x ++ [i + 1, i, i + 1] ++ y)
        = w ++ posW x ++ [(i + 1, true), (i, true), (i + 1, true)] ++ posW y := by
      simp [posW]
    show f (w ++ posW (x ++ [i, i + 1, i] ++ y))
      - f (w ++ posW (x ++ [i + 1, i, i + 1] ++ y)) = 0
    rw [a1, a2, c, sub_self]

lemma sim_pos (k : ℕ) : ∀ (u : BWord) (f : BWord → ℚ), VF (k + 1) f →
    VF k (fun w => f (w ++ u) - f (w ++ posW (u.map Prod.fst))) := by
  intro u
  induction u with
  | nil =>
    intro f _
    refine VF_zero (fun w => ?_)
    have a : w ++ posW (([] : BWord).map Prod.fst) = w ++ [] := by simp [posW]
    show f (w ++ []) - f (w ++ posW (([] : BWord).map Prod.fst)) = 0
    rw [a, sub_self]
  | cons x u ih =>
    obtain ⟨i, b⟩ := x
    intro f h
    have d2 : VF k (fun w => f (w ++ [(i, b)] ++ posW (u.map Prod.fst))
        - f (w ++ [(i, true)] ++ posW (u.map Prod.fst))) := by
      cases b with
      | true => exact VF_zero (fun w => sub_self _)
      | false => exact VF_diff (VF_tr h (posW (u.map Prod.fst))) i false
    have d1 := VF_tr (ih f h) [(i, b)]
    refine VF_lin d1 d2 1 1 (fun w => ?_)
    have a1 : w ++ (i, b) :: u = w ++ [(i, b)] ++ u := by simp
    have a2 : w ++ posW (((i, b) :: u).map Prod.fst)
        = w ++ [(i, true)] ++ posW (u.map Prod.fst) := by
      simp [posW]
    show f (w ++ (i, b) :: u) - f (w ++ posW (((i, b) :: u).map Prod.fst))
      = 1 * (f (w ++ [(i, b)] ++ u) - f (w ++ [(i, b)] ++ posW (u.map Prod.fst)))
        + 1 * (f (w ++ [(i, b)] ++ posW (u.map Prod.fst))
          - f (w ++ [(i, true)] ++ posW (u.map Prod.fst)))
    rw [a1, a2]
    ring

lemma strand_eq (w : BWord) : strandPerm w = sp (w.map Prod.fst) := by
  unfold strandPerm sp
  rw [List.map_map]
  rfl

lemma valid_iff (n : ℕ) (w : BWord) :
    Valid n w ↔ ∀ i ∈ w.map Prod.fst, i + 1 < n := by
  unfold Valid
  constructor
  · intro h i hi
    obtain ⟨x, hx, hxi⟩ := List.mem_map.1 hi
    rw [← hxi]
    exact h x hx
  · intro h x hx
    exact h x.1 (List.mem_map.2 ⟨x, hx, rfl⟩)

lemma pure_VF {n k : ℕ} {f : BWord → ℚ} {β : BWord} (hn : 1 ≤ n) (hv : Valid n β)
    (hp : strandPerm β = 1) (hr : BRel n f) (h : VF (k + 1) f) :
    VF k (fun w => f (w ++ β) - f w) := by
  have c : Cox n (β.map Prod.fst) [] :=
    cox_pure n (n - 1) _
      (by
        intro i hi
        have := (valid_iff n β).1 hv i hi
        omega)
      (by omega)
      (by rw [← strand_eq]; exact hp)
  have d1 := sim_pos k β f h
  have d2 := cox_sim k c f hr h
  refine VF_lin d1 d2 1 1 (fun w => ?_)
  have a : w ++ posW [] = w := by simp [posW]
  show f (w ++ β) - f w
    = 1 * (f (w ++ β) - f (w ++ posW (β.map Prod.fst)))
      + 1 * (f (w ++ posW (β.map Prod.fst)) - f (w ++ posW []))
  rw [a]
  ring

/-! ### Sequences with vanishing iterated differences are polynomial -/

def PN : ℕ → (ℕ → ℚ) → Prop
  | 0, g => ∀ t, g t = 0
  | k + 1, g => PN k (fun t => g (t + 1) - g t)

def shiftc (a : ℚ) (c : ℕ → ℚ) : ℕ → ℚ
  | 0 => a
  | j + 1 => c j

lemma PN_binom : ∀ (k : ℕ) (g : ℕ → ℚ), PN k g →
    ∃ c : ℕ → ℚ, ∀ t : ℕ, g t = ∑ j ∈ Finset.range k, c j * (t.choose j : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro g h
    have h' : ∀ t, g t = 0 := h
    exact ⟨fun _ => 0, fun t => by rw [Finset.sum_range_zero]; exact h' t⟩
  | succ k ih =>
    intro g h
    have h' : PN k (fun t => g (t + 1) - g t) := h
    obtain ⟨c, hc⟩ := ih _ h'
    have hc' : ∀ t : ℕ, g (t + 1) - g t
        = ∑ j ∈ Finset.range k, c j * (t.choose j : ℚ) := hc
    have key : ∀ t : ℕ, g t
        = g 0 + ∑ j ∈ Finset.range k, c j * (t.choose (j + 1) : ℚ) := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        have h1 := hc' t
        have h2 : ∑ j ∈ Finset.range k, c j * ((t + 1).choose (j + 1) : ℚ)
            = ∑ j ∈ Finset.range k, c j * (t.choose j : ℚ)
              + ∑ j ∈ Finset.range k, c j * (t.choose (j + 1) : ℚ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Nat.choose_succ_succ']
          push_cast
          ring
        rw [h2]
        linarith
    refine ⟨shiftc (g 0) c, fun t => ?_⟩
    rw [Finset.sum_range_succ', key t]
    show g 0 + ∑ j ∈ Finset.range k, c j * (t.choose (j + 1) : ℚ)
      = ∑ j ∈ Finset.range k, c j * (t.choose (j + 1) : ℚ) + g 0 * (t.choose 0 : ℚ)
    rw [Nat.choose_zero_right, Nat.cast_one]
    ring

lemma choosePoly : ∀ k : ℕ, ∃ P : Polynomial ℚ, ∀ t : ℕ,
    P.eval (t : ℚ) = (t.choose k : ℚ) := by
  intro k
  induction k with
  | zero => exact ⟨1, fun t => by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * (Polynomial.X - Polynomial.C (k : ℚ))
      * Polynomial.C (1 / ((k : ℚ) + 1)), fun t => ?_⟩
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    have key : (t.choose (k + 1) : ℚ) * ((k : ℚ) + 1)
        = (t.choose k : ℚ) * ((t : ℚ) - (k : ℚ)) := by
      by_cases h : k ≤ t
      · have e := Nat.choose_succ_right_eq t k
        have e' : ((t.choose (k + 1) * (k + 1) : ℕ) : ℚ)
            = ((t.choose k * (t - k) : ℕ) : ℚ) := by rw [e]
        push_cast [Nat.cast_sub h] at e'
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : t < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : t < k)]
        simp
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, hP, ← key,
      mul_assoc, mul_one_div_cancel hk, mul_one]

lemma eval_range_sum (F : ℕ → Polynomial ℚ) (x : ℚ) : ∀ k : ℕ,
    Polynomial.eval x (∑ j ∈ Finset.range k, F j)
      = ∑ j ∈ Finset.range k, Polynomial.eval x (F j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]

lemma PN_poly {k : ℕ} {g : ℕ → ℚ} (h : PN k g) :
    ∃ P : Polynomial ℚ, ∀ t : ℕ, g t = P.eval (t : ℚ) := by
  obtain ⟨c, hc⟩ := PN_binom k g h
  choose P hP using choosePoly
  refine ⟨∑ j ∈ Finset.range k, Polynomial.C (c j) * P j, fun t => ?_⟩
  refine (hc t).trans (Eq.trans ?_
    (eval_range_sum (fun j => Polynomial.C (c j) * P j) (t : ℚ) k).symm)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show c j * (t.choose j : ℚ) = Polynomial.eval (t : ℚ) (Polynomial.C (c j) * P j)
  rw [Polynomial.eval_mul, Polynomial.eval_C, hP]

lemma twist_succ (β : BWord) (t : ℕ) : twist β (t + 1) = twist β t ++ β := rfl

lemma PN_twist {n : ℕ} {β : BWord} (hn : 1 ≤ n) (hv : Valid n β)
    (hp : strandPerm β = 1) (α : BWord) : ∀ (k : ℕ) (f : BWord → ℚ),
    BRel n f → VF k f → PN k (fun t => f (α ++ twist β t)) := by
  intro k
  induction k with
  | zero =>
    intro f _ h
    have h0 : ∀ w : BWord, f w = 0 := by
      intro w
      have := h w ∅ rfl (by simp)
      simpa [flipAt_empty] using this
    show ∀ t, f (α ++ twist β t) = 0
    intro t
    exact h0 _
  | succ k ih =>
    intro f hr h
    have d := ih (fun w => f (w ++ β) - f w) (BRel_sub (BRel_tr hr β) hr)
      (pure_VF hn hv hp hr h)
    have e : (fun t => f (α ++ twist β (t + 1)) - f (α ++ twist β t))
        = fun t => f (α ++ twist β t ++ β) - f (α ++ twist β t) := by
      funext t
      have a : α ++ twist β (t + 1) = α ++ twist β t ++ β := by
        rw [twist_succ, List.append_assoc]
      rw [a]
    show PN k (fun t => f (α ++ twist β (t + 1)) - f (α ++ twist β t))
    rw [e]
    exact d

/-! ### Knot words -/

lemma valid_append (n : ℕ) (a b : BWord) :
    Valid n (a ++ b) ↔ Valid n a ∧ Valid n b := by
  unfold Valid
  exact List.forall_mem_append

lemma valid_cons (n : ℕ) (x : ℕ × Bool) (w : BWord) :
    Valid n (x :: w) ↔ x.1 + 1 < n ∧ Valid n w := by
  unfold Valid
  exact List.forall_mem_cons

lemma valid_nil (n : ℕ) : Valid n [] := by
  intro x hx
  simp at hx

lemma knot_imp {n : ℕ} {w w' : BWord} (hv : Valid n w → Valid n w')
    (hp : strandPerm w = strandPerm w') (h : IsKnotWord (n, w)) : IsKnotWord (n, w') := by
  obtain ⟨h1, h2, h3⟩ := h
  have h3' : ∀ k < n, ∃ m : ℕ, ((strandPerm w) ^ m) 0 = k := h3
  rw [hp] at h3'
  exact ⟨h1, hv h2, h3'⟩

lemma knot_flip {n : ℕ} (T : Finset ℕ) (w : BWord) :
    IsKnotWord (n, flipAt T w) ↔ IsKnotWord (n, w) := by
  have hv : Valid n (flipAt T w) ↔ Valid n w := by
    rw [valid_iff, valid_iff, flip_fst]
  have hp : strandPerm (flipAt T w) = strandPerm w := by
    rw [strand_eq, strand_eq, flip_fst]
  exact ⟨knot_imp hv.1 hp, knot_imp hv.2 hp.symm⟩

open Classical in
/-- The invariant extended by zero to words whose closure is not a knot. -/
def kv (n : ℕ) (v : ℕ × BWord → ℚ) (w : BWord) : ℚ :=
  if IsKnotWord (n, w) then v (n, w) else 0

lemma kv_pos {n : ℕ} (v : ℕ × BWord → ℚ) {w : BWord} (h : IsKnotWord (n, w)) :
    kv n v w = v (n, w) := by
  unfold kv
  exact if_pos h

lemma kv_neg {n : ℕ} (v : ℕ × BWord → ℚ) {w : BWord} (h : ¬ IsKnotWord (n, w)) :
    kv n v w = 0 := by
  unfold kv
  exact if_neg h

lemma kv_eq {n : ℕ} {v : ℕ × BWord → ℚ} (hinv : IsKnotInvariant v) {w w' : BWord}
    (hv : Valid n w ↔ Valid n w') (hp : strandPerm w = strandPerm w')
    (hs : Valid n w → Step (n, w) (n, w')) : kv n v w = kv n v w' := by
  by_cases h : IsKnotWord (n, w)
  · have h' : IsKnotWord (n, w') := knot_imp hv.1 hp h
    have hval : Valid n w := h.2.1
    rw [kv_pos v h, kv_pos v h']
    exact hinv _ _ h h' (Relation.EqvGen.rel _ _ (hs hval))
  · have h' : ¬ IsKnotWord (n, w') := fun h' => h (knot_imp hv.2 hp.symm h')
    rw [kv_neg v h, kv_neg v h']

lemma kv_rel (n : ℕ) {v : ℕ × BWord → ℚ} (hinv : IsKnotInvariant v) :
    BRel n (kv n v) where
  cancel := by
    intro a c i b hi
    have hnil := valid_nil n
    have hv : Valid n (a ++ [(i, b), (i, !b)] ++ c) ↔ Valid n (a ++ c) := by
      simp only [valid_append, valid_cons]
      tauto
    refine kv_eq hinv hv ?_ (fun h => Step.cancel n i b a c (hv.1 h) hi)
    rw [strand_eq, strand_eq]
    simp only [List.map_append, List.map_cons, List.map_nil, sp_append, sp_sq, mul_one]
  comm := by
    intro a d i j b e hij
    have hv : Valid n (a ++ [(i, b), (j, e)] ++ d)
        ↔ Valid n (a ++ [(j, e), (i, b)] ++ d) := by
      simp only [valid_append, valid_cons]
      tauto
    refine kv_eq hinv hv ?_ (fun h => Step.comm n i j b e a d h (Or.inl hij))
    rw [strand_eq, strand_eq]
    simp only [List.map_append, List.map_cons, List.map_nil, sp_append]
    rw [sp_comm hij]
  braid := by
    intro a d i hi
    have hv : Valid n (a ++ [(i, true), (i + 1, true), (i, true)] ++ d)
        ↔ Valid n (a ++ [(i + 1, true), (i, true), (i + 1, true)] ++ d) := by
      simp only [valid_append, valid_cons]
      tauto
    have hv2 : Valid n (a ++ [(i, true), (i + 1, true), (i, true)] ++ d)
        → Valid n (a ++ d) := by
      simp only [valid_append, valid_cons]
      tauto
    refine kv_eq hinv hv ?_ (fun h => Step.braid n i a d (hv2 h) hi)
    rw [strand_eq, strand_eq]
    simp only [List.map_append, List.map_cons, List.map_nil, sp_append]
    rw [sp_braid i]

lemma kv_VF (n : ℕ) {v : ℕ × BWord → ℚ} {m : ℕ} (hft : IsFiniteType v m) :
    VF (m + 1) (kv n v) := by
  intro w S hc hS
  by_cases hk : IsKnotWord (n, w)
  · have e : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * v (n, flipAt T w) = 0 :=
      hft (n, w) hk S hc hS
    have key : ∀ T ∈ S.powerset, (-1 : ℚ) ^ T.card * kv n v (flipAt T w)
        = (-1 : ℚ) ^ T.card * v (n, flipAt T w) := by
      intro T _
      rw [kv_pos v ((knot_flip T w).2 hk)]
    exact (Finset.sum_congr rfl key).trans e
  · refine Finset.sum_eq_zero (fun T _ => ?_)
    rw [kv_neg v (fun h => hk ((knot_flip T w).1 h)), mul_zero]

lemma strand_append (a b : BWord) :
    strandPerm (a ++ b) = strandPerm a * strandPerm b := by
  rw [strand_eq, strand_eq a, strand_eq b, List.map_append, sp_append]

lemma twist_valid {n : ℕ} {β : BWord} (hv : Valid n β) : ∀ t, Valid n (twist β t) := by
  intro t
  induction t with
  | zero => exact valid_nil n
  | succ t ih =>
    rw [twist_succ, valid_append]
    exact ⟨ih, hv⟩

lemma twist_perm {β : BWord} (hp : strandPerm β = 1) :
    ∀ t, strandPerm (twist β t) = 1 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [twist_succ, strand_append, ih, hp, mul_one]

lemma knot_twist {n : ℕ} {α β : BWord} (hα : IsKnotWord (n, α)) (hv : Valid n β)
    (hp : strandPerm β = 1) (t : ℕ) : IsKnotWord (n, α ++ twist β t) := by
  refine knot_imp (fun h => (valid_append n _ _).2 ⟨h, twist_valid hv t⟩) ?_ hα
  rw [strand_append, twist_perm hp t, mul_one]

theorem main : Hypothesis → Result := by
  intro H n n' α β α' β' hα hα' hβ hβ' pβ pβ' hinf t0
  have k1 : ∀ t, IsKnotWord (n, α ++ twist β t) := knot_twist hα hβ pβ
  have k2 : ∀ t, IsKnotWord (n', α' ++ twist β' t) := knot_twist hα' hβ' pβ'
  refine H _ _ (k1 t0) (k2 t0) (fun v hv m hm => ?_)
  obtain ⟨P, hP⟩ := PN_poly
    (PN_twist hα.1 hβ pβ α (m + 1) (kv n v) (kv_rel n hv) (kv_VF n hm))
  obtain ⟨Q, hQ⟩ := PN_poly
    (PN_twist hα'.1 hβ' pβ' α' (m + 1) (kv n' v) (kv_rel n' hv) (kv_VF n' hm))
  have hP' : ∀ t : ℕ, kv n v (α ++ twist β t) = P.eval (t : ℚ) := hP
  have hQ' : ∀ t : ℕ, kv n' v (α' ++ twist β' t) = Q.eval (t : ℚ) := hQ
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq P Q
    have hinj : Function.Injective (fun t : ℕ => (t : ℚ)) := by
      intro a b hab
      have hab' : (a : ℚ) = (b : ℚ) := hab
      exact Nat.cast_injective hab'
    have hi := hinf.image (f := fun t : ℕ => (t : ℚ)) hinj.injOn
    refine hi.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    show P.eval (t : ℚ) = Q.eval (t : ℚ)
    rw [← hP' t, ← hQ' t, kv_pos v (k1 t), kv_pos v (k2 t)]
    exact hv _ _ (k1 t) (k2 t) ht
  have e : kv n v (α ++ twist β t0) = kv n' v (α' ++ twist β' t0) := by
    rw [hP' t0, hQ' t0, hPQ]
  rw [kv_pos v (k1 t0), kv_pos v (k2 t0)] at e
  exact e
