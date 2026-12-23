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
/-- The `k`-th member of a twist family: `k` full twists `σ_i²` are inserted between the
adjacent strands `i` and `i+1` of the braid word `a ++ c`, at the junction of `a` and `c`. -/
def twist (n i : ℕ) (a c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, a ++ List.replicate (2 * k) (i, true) ++ c)

/-- If one member of a twist family of knots is isotopic to infinitely many members,
then it is isotopic to every member. -/
def Result : Prop :=
  ∀ (n i : ℕ) (a c : BWord), IsKnotWord (n, a ++ c) → i + 1 < n →
    ∀ j : ℕ, {k : ℕ | Isotopic (twist n i a c j) (twist n i a c k)}.Infinite →
      ∀ k : ℕ, Isotopic (twist n i a c j) (twist n i a c k)

-- @@ Proof
theorem iso_refl (p : ℕ × BWord) : Isotopic p p := Relation.EqvGen.refl p

theorem iso_trans {p q r : ℕ × BWord} (h1 : Isotopic p q) (h2 : Isotopic q r) : Isotopic p r :=
  Relation.EqvGen.trans _ _ _ h1 h2

theorem iso_step {p q : ℕ × BWord} (h : Step p q) : Isotopic p q := Relation.EqvGen.rel _ _ h

theorem valid_mid {n : ℕ} {a l c : BWord} (h : Valid n (a ++ c)) (hl : ∀ x ∈ l, x.1 + 1 < n) :
    Valid n (a ++ l ++ c) := by
  unfold Valid at h ⊢
  intro x hx
  rw [List.mem_append, List.mem_append] at hx
  rcases hx with (h1 | h2) | h3
  · exact h x (List.mem_append.mpr (Or.inl h1))
  · exact hl x h2
  · exact h x (List.mem_append.mpr (Or.inr h3))

theorem rep_ok {n i : ℕ} (hi : i + 1 < n) (e : ℕ) (b : Bool) :
    ∀ x ∈ List.replicate e (i, b), x.1 + 1 < n := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact hi

theorem sp_append (u w : BWord) : strandPerm (u ++ w) = strandPerm u * strandPerm w := by
  unfold strandPerm
  rw [List.map_append, List.prod_append]

theorem sp_rep (e i : ℕ) (b : Bool) :
    strandPerm (List.replicate e (i, b)) = (Equiv.swap i (i + 1)) ^ e := by
  unfold strandPerm
  rw [List.map_replicate, List.prod_replicate]

theorem sp_even (i k : ℕ) : (Equiv.swap i (i + 1)) ^ (2 * k) = 1 := by
  rw [pow_mul, sq, Equiv.swap_mul_self, one_pow]

theorem knot_tw {n i : ℕ} {a c : BWord} (hp : IsKnotWord (n, a ++ c)) (hi : i + 1 < n) (k : ℕ) :
    IsKnotWord (twist n i a c k) := by
  unfold twist
  unfold IsKnotWord at hp ⊢
  dsimp only at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, valid_mid h2 (rep_ok hi (2 * k) true), ?_⟩
  intro j hj
  have hperm : strandPerm (a ++ List.replicate (2 * k) (i, true) ++ c) = strandPerm (a ++ c) := by
    simp only [sp_append, sp_rep, sp_even, mul_one]
  rw [hperm]
  exact h3 j hj

theorem knot_W {n i : ℕ} {a c : BWord} (hp : IsKnotWord (n, a ++ c)) (hi : i + 1 < n)
    (R N k : ℕ) (hRN : R + N = 2 * k) :
    IsKnotWord (n, a ++ List.replicate R (i, true) ++ List.replicate N (i, false) ++ c) := by
  unfold IsKnotWord at hp ⊢
  dsimp only at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, valid_mid (valid_mid h2 (rep_ok hi R true)) (rep_ok hi N false), ?_⟩
  have hperm : strandPerm (a ++ List.replicate R (i, true) ++ List.replicate N (i, false) ++ c)
      = strandPerm (a ++ c) := by
    have e : strandPerm (a ++ List.replicate R (i, true) ++ List.replicate N (i, false) ++ c)
        = strandPerm a * ((Equiv.swap i (i + 1)) ^ R * (Equiv.swap i (i + 1)) ^ N)
          * strandPerm c := by
      simp only [sp_append, sp_rep, mul_assoc]
    rw [e, ← pow_add, hRN, sp_even, mul_one, sp_append]
  intro j hj
  rw [hperm]
  exact h3 j hj

theorem fst_flip (T : Finset ℕ) (w : BWord) : (flipAt T w).map Prod.fst = w.map Prod.fst := by
  unfold flipAt
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx]
  split_ifs <;> rfl

theorem perm_flip (T : Finset ℕ) (w : BWord) : strandPerm (flipAt T w) = strandPerm w := by
  have h : ∀ u : BWord,
      strandPerm u = ((u.map Prod.fst).map (fun i => Equiv.swap i (i + 1))).prod := by
    intro u
    unfold strandPerm
    rw [List.map_map]
    try rfl
  rw [h, h w, fst_flip]

theorem valid_flip {n : ℕ} (T : Finset ℕ) (w : BWord) (hv : Valid n w) :
    Valid n (flipAt T w) := by
  unfold Valid at hv ⊢
  intro x hx
  have hx' : x.1 ∈ (flipAt T w).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [fst_flip] at hx'
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx'
  rw [← hyx]
  exact hv y hy

theorem knot_flip {n : ℕ} {w : BWord} (T : Finset ℕ) (hp : IsKnotWord (n, w)) :
    IsKnotWord (n, flipAt T w) := by
  unfold IsKnotWord at hp ⊢
  dsimp only at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, valid_flip T w h2, ?_⟩
  intro j hj
  rw [perm_flip]
  exact h3 j hj

def cnt (L : ℕ) (T : Finset ℕ) (N : ℕ) : ℕ :=
  ∑ t ∈ Finset.range N, if t + L ∈ T then 1 else 0

theorem cnt_succ (L : ℕ) (T : Finset ℕ) (N : ℕ) :
    cnt L T (N + 1) = cnt L T N + if N + L ∈ T then 1 else 0 := by
  unfold cnt
  rw [Finset.sum_range_succ]

theorem cnt_le (L : ℕ) (T : Finset ℕ) : ∀ N, cnt L T N ≤ N
  | 0 => by simp [cnt]
  | N + 1 => by
    have h := cnt_le L T N
    rw [cnt_succ]
    split_ifs <;> omega

theorem cnt_eq (L N : ℕ) (T : Finset ℕ)
    (hT : T ⊆ (Finset.range N).map ⟨fun t => t + L, add_left_injective L⟩) :
    cnt L T N = T.card := by
  have h1 : cnt L T N = ∑ x ∈ (Finset.range N).map ⟨fun t => t + L, add_left_injective L⟩,
      (if x ∈ T then 1 else 0) := by
    rw [Finset.sum_map]
    rfl
  rw [h1, ← Finset.sum_subset (f := fun x => if x ∈ T then 1 else 0) hT
    (fun x _ hx => if_neg hx)]
  have h2 : ∑ x ∈ T, (if x ∈ T then 1 else 0) = ∑ x ∈ T, (1 : ℕ) :=
    Finset.sum_congr rfl (fun x hx => if_pos hx)
  rw [h2, Finset.sum_const, smul_eq_mul, mul_one]

theorem red (n i : ℕ) (hi : i + 1 < n) (a : BWord) (L : ℕ) (T : Finset ℕ) :
    ∀ (N : ℕ) (c : BWord) (r : ℕ), Valid n (a ++ c) → N ≤ r →
      Isotopic (n, a ++ List.replicate r (i, true) ++
          (List.range N).map (fun t => (i, decide (t + L ∈ T))) ++ c)
        (n, a ++ List.replicate (r + 2 * cnt L T N - N) (i, true) ++ c) := by
  intro N
  induction N with
  | zero =>
    intro c r _ _
    have h0 : cnt L T 0 = 0 := by simp [cnt]
    have e : r + 2 * cnt L T 0 - 0 = r := by simp [h0]
    rw [e, List.range_zero, List.map_nil, List.append_nil]
    exact iso_refl _
  | succ N ih =>
    intro c r hv hN
    have hle := cnt_le L T N
    have e1 : (List.range (N + 1)).map (fun t => (i, decide (t + L ∈ T)))
        = (List.range N).map (fun t => (i, decide (t + L ∈ T))) ++
          [(i, decide (N + L ∈ T))] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hv' : Valid n (a ++ ([(i, decide (N + L ∈ T))] ++ c)) := by
      have h2 := valid_mid (l := [(i, decide (N + L ∈ T))]) hv
        (by
          intro x hx
          rw [List.mem_singleton] at hx
          rw [hx]
          exact hi)
      rw [List.append_assoc] at h2
      exact h2
    have step1 := ih ([(i, decide (N + L ∈ T))] ++ c) r hv' (by omega)
    have e2 : a ++ List.replicate r (i, true) ++
        ((List.range N).map (fun t => (i, decide (t + L ∈ T))) ++
          [(i, decide (N + L ∈ T))]) ++ c
        = a ++ List.replicate r (i, true) ++
          (List.range N).map (fun t => (i, decide (t + L ∈ T))) ++
          ([(i, decide (N + L ∈ T))] ++ c) := by
      simp only [List.append_assoc]
    rw [e1, e2]
    refine iso_trans step1 ?_
    rw [cnt_succ]
    by_cases hT : N + L ∈ T
    · have hd : decide (N + L ∈ T) = true := decide_eq_true hT
      rw [hd, if_pos hT]
      have he2 : r + 2 * (cnt L T N + 1) - (N + 1) = r + 2 * cnt L T N - N + 1 := by omega
      rw [he2, List.replicate_succ']
      have e3 : a ++ List.replicate (r + 2 * cnt L T N - N) (i, true) ++ ([(i, true)] ++ c)
          = a ++ (List.replicate (r + 2 * cnt L T N - N) (i, true) ++ [(i, true)]) ++ c := by
        simp only [List.append_assoc]
      rw [e3]
      exact iso_refl _
    · have hd : decide (N + L ∈ T) = false := decide_eq_false hT
      rw [hd, if_neg hT]
      obtain ⟨e, he⟩ : ∃ e, r + 2 * cnt L T N - N = e + 1 :=
        ⟨r + 2 * cnt L T N - N - 1, by omega⟩
      have he2 : r + 2 * (cnt L T N + 0) - (N + 1) = e := by omega
      rw [he, he2, List.replicate_succ']
      have hstep := Step.cancel n i true (a ++ List.replicate e (i, true)) c
        (valid_mid hv (rep_ok hi e true)) hi
      have e3 : a ++ (List.replicate e (i, true) ++ [(i, true)]) ++ ([(i, false)] ++ c)
          = a ++ List.replicate e (i, true) ++ [(i, true), (i, !true)] ++ c := by
        simp
      rw [e3]
      exact iso_step hstep

theorem mapIdx_append' {α β : Type*} (f : ℕ → α → β) (K L : List α) :
    (K ++ L).mapIdx f = K.mapIdx f ++ L.mapIdx (fun j => f (j + K.length)) := by
  first
  | exact List.mapIdx_append
  | (rw [List.mapIdx_append]; simp only [Nat.add_comm])
  | simp [List.mapIdx_append, Nat.add_comm]

theorem mapIdx_eq_self' {α : Type*} (l : List α) (f : ℕ → α → α)
    (h : ∀ (j : ℕ) (hj : j < l.length), f j l[j] = l[j]) : l.mapIdx f = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_mapIdx]
  exact h j h2

theorem flipD (i N L : ℕ) (T : Finset ℕ) :
    (List.replicate N ((i, false) : ℕ × Bool)).mapIdx
        (fun j x => if j + L ∈ T then (x.1, !x.2) else x)
      = (List.range N).map (fun t => (i, decide (t + L ∈ T))) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  by_cases h : j + L ∈ T <;> simp [h]

theorem flipW (i N R : ℕ) (a c : BWord) (T : Finset ℕ)
    (hT : ∀ x ∈ T, a.length + R ≤ x ∧ x < a.length + R + N) :
    flipAt T (a ++ List.replicate R (i, true) ++ List.replicate N (i, false) ++ c)
      = a ++ List.replicate R (i, true) ++
        (List.range N).map (fun t => (i, decide (t + (a.length + R) ∈ T))) ++ c := by
  unfold flipAt
  simp only [mapIdx_append', List.length_append, List.length_replicate]
  rw [mapIdx_eq_self' a, mapIdx_eq_self' (List.replicate R (i, true)), mapIdx_eq_self' c, flipD]
  all_goals
    intro j hj
    try dsimp only
    split_ifs with hm
    · exfalso
      have := hT _ hm
      try simp at hj
      omega
    all_goals rfl

theorem fd_sum (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (m : ℕ) (hf : IsFiniteType v m)
    (n i : ℕ) (a c : BWord) (hp : IsKnotWord (n, a ++ c)) (hi : i + 1 < n) (k : ℕ) :
    ∑ j ∈ Finset.range (m + 1 + 1),
      (m + 1).choose j • ((-1 : ℚ) ^ j * v (twist n i a c (k + j))) = 0 := by
  unfold IsKnotInvariant at hv
  unfold IsFiniteType at hf
  have hvac : Valid n (a ++ c) := by
    unfold IsKnotWord at hp
    exact hp.2.1
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * k + (m + 1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = a.length + R := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ,
      S = (Finset.range (m + 1)).map ⟨fun t => t + L, add_left_injective L⟩ := ⟨_, rfl⟩
  have hW : IsKnotWord (n, a ++ List.replicate R (i, true) ++
      List.replicate (m + 1) (i, false) ++ c) :=
    knot_W hp hi R (m + 1) (k + (m + 1)) (by omega)
  have hS : S.card = m + 1 := by
    rw [hSdef, Finset.card_map, Finset.card_range]
  have hSl : ∀ j ∈ S, j < (a ++ List.replicate R (i, true) ++
      List.replicate (m + 1) (i, false) ++ c).length := by
    intro j hj
    rw [hSdef, Finset.mem_map] at hj
    obtain ⟨t, ht, htj⟩ := hj
    rw [Finset.mem_range] at ht
    have e : t + L = j := htj
    simp only [List.length_append, List.length_replicate]
    omega
  have key := hf _ hW S hS hSl
  have hval : ∀ T ∈ S.powerset,
      (-1 : ℚ) ^ T.card * v (n, flipAt T (a ++ List.replicate R (i, true) ++
        List.replicate (m + 1) (i, false) ++ c))
        = (-1 : ℚ) ^ T.card * v (twist n i a c (k + T.card)) := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hTb : ∀ x ∈ T, a.length + R ≤ x ∧ x < a.length + R + (m + 1) := by
      intro x hx
      have hx2 := hTS hx
      rw [hSdef, Finset.mem_map] at hx2
      obtain ⟨t, ht, htx⟩ := hx2
      rw [Finset.mem_range] at ht
      have e : t + L = x := htx
      omega
    have hflip := flipW i (m + 1) R a c T hTb
    have hred := red n i hi a (a.length + R) T (m + 1) c R hvac (by omega)
    have hcnt : cnt (a.length + R) T (m + 1) = T.card := by
      have h1 := hTS
      rw [hSdef, hL] at h1
      exact cnt_eq _ _ _ h1
    have hexp : R + 2 * cnt (a.length + R) T (m + 1) - (m + 1) = 2 * (k + T.card) := by
      rw [hcnt]
      omega
    rw [hexp] at hred
    have hiso : Isotopic (n, flipAt T (a ++ List.replicate R (i, true) ++
        List.replicate (m + 1) (i, false) ++ c)) (twist n i a c (k + T.card)) := by
      rw [hflip]
      exact hred
    rw [hv _ _ (knot_flip T hW) (knot_tw hp hi _) hiso]
  have key2 := (Finset.sum_congr rfl hval).symm.trans key
  have key3 := (Finset.sum_powerset_apply_card
    (fun j => (-1 : ℚ) ^ j * v (twist n i a c (k + j))) (x := S)).symm.trans key2
  rw [hS] at key3
  exact key3

theorem fd_zero (v : ℕ × BWord → ℚ) (hv : IsKnotInvariant v) (m : ℕ) (hf : IsFiniteType v m)
    (n i : ℕ) (a c : BWord) (hp : IsKnotWord (n, a ++ c)) (hi : i + 1 < n) (k : ℕ) :
    (fwdDiff (1 : ℕ))^[m + 1] (fun t => v (twist n i a c t)) k = 0 := by
  have hs := fd_sum v hv m hf n i a c hp hi k
  have he : (fwdDiff (1 : ℕ))^[m + 1] (fun t => v (twist n i a c t)) k
      = ∑ j ∈ Finset.range (m + 1 + 1), ((-1 : ℤ) ^ (m + 1 - j) * ((m + 1).choose j : ℤ)) •
          (fun t => v (twist n i a c t)) (k + j • (1 : ℕ)) := by
    first
    | exact fwdDiff_iter_eq_sum_shift (h := (1 : ℕ)) (fun t => v (twist n i a c t)) (m + 1) k
    | exact fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun t => v (twist n i a c t)) (m + 1) k
  have hne : ((-1 : ℚ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul : (-1 : ℚ) ^ (m + 1) *
      (fwdDiff (1 : ℕ))^[m + 1] (fun t => v (twist n i a c t)) k = 0 := by
    rw [he, Finset.mul_sum]
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨d, hd⟩ : ∃ d, m + 1 = j + d := ⟨m + 1 - j, by omega⟩
    have hd' : m + 1 - j = d := by omega
    rw [hd', hd]
    simp only [smul_eq_mul, mul_one, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [pow_add]
    have hsq : ((-1 : ℚ) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    linear_combination
      ((-1 : ℚ) ^ j * ((j + d).choose j : ℚ) * v (twist n i a c (k + j))) * hsq
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd h hne
  · exact h

theorem iter_zero (t : ℕ) : (fwdDiff (1 : ℕ))^[t] (0 : ℕ → ℚ) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext y
    simp [fwdDiff]

theorem iter_high (F : ℕ → ℚ) (M : ℕ) (h : ∀ k, (fwdDiff (1 : ℕ))^[M] F k = 0) (j : ℕ)
    (hj : M ≤ j) : (fwdDiff (1 : ℕ))^[j] F = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + M := ⟨j - M, by omega⟩
  rw [Function.iterate_add_apply]
  have : (fwdDiff (1 : ℕ))^[M] F = 0 := funext h
  rw [this, iter_zero]

theorem choose_rep (F : ℕ → ℚ) (M : ℕ) (h : ∀ k, (fwdDiff (1 : ℕ))^[M] F k = 0) (n : ℕ) :
    F n = ∑ j ∈ Finset.range M, (n.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] F 0 := by
  have hs : F (0 + n • (1 : ℕ)) =
      ∑ j ∈ Finset.range (n + 1), n.choose j • (fwdDiff (1 : ℕ))^[j] F 0 := by
    first
    | exact shift_eq_sum_fwdDiff_iter (h := (1 : ℕ)) F n 0
    | exact shift_eq_sum_fwdDiff_iter (1 : ℕ) F n 0
  have h0 : 0 + n • (1 : ℕ) = n := by simp
  rw [h0] at hs
  have hz : ∀ j, M ≤ j → (fwdDiff (1 : ℕ))^[j] F 0 = 0 := fun j hj => by
    simp [iter_high F M h j hj]
  have hA : ∑ j ∈ Finset.range (n + 1), n.choose j • (fwdDiff (1 : ℕ))^[j] F 0
      = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] F 0 :=
    Finset.sum_congr rfl (fun j _ => nsmul_eq_mul _ _)
  have hB : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] F 0
      = ∑ j ∈ Finset.range (n + 1 + M), (n.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] F 0 := by
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hC : ∑ j ∈ Finset.range M, (n.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] F 0
      = ∑ j ∈ Finset.range (n + 1 + M), (n.choose j : ℚ) * (fwdDiff (1 : ℕ))^[j] F 0 := by
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      rw [hz j hj, mul_zero]
  rw [hs, hA, hB, hC]

theorem eval_sum' (s : Finset ℕ) (g : ℕ → Polynomial ℚ) (x : ℚ) :
    (∑ j ∈ s, g j).eval x = ∑ j ∈ s, (g j).eval x := by
  have h := map_sum (Polynomial.evalRingHom x) g s
  simpa only [Polynomial.coe_evalRingHom] using h

theorem poly_of (F : ℕ → ℚ) (M : ℕ) (h : ∀ k, (fwdDiff (1 : ℕ))^[M] F k = 0) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = F n := by
  refine ⟨∑ j ∈ Finset.range M,
    Polynomial.C ((fwdDiff (1 : ℕ))^[j] F 0 / (j.factorial : ℚ)) * descPochhammer ℚ j, ?_⟩
  intro n
  rw [choose_rep F M h n, eval_sum']
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hf]
  ring

theorem const_of (F : ℕ → ℚ) (M : ℕ) (h : ∀ k, (fwdDiff (1 : ℕ))^[M] F k = 0) (c : ℚ)
    (hinf : {k : ℕ | F k = c}.Infinite) (n : ℕ) : F n = c := by
  obtain ⟨P, hP⟩ := poly_of F M h
  have hi : Set.InjOn (fun k : ℕ => (k : ℚ)) {k : ℕ | F k = c} :=
    fun x _ y _ hxy => Nat.cast_injective hxy
  have h1 : ((fun k : ℕ => (k : ℚ)) '' {k : ℕ | F k = c}).Infinite := by
    first
    | exact (Set.infinite_image_iff hi).mpr hinf
    | exact hinf.image hi
    | exact Set.Infinite.image hi hinf
  have h2 : {x : ℚ | P.eval x = (Polynomial.C c).eval x}.Infinite := by
    apply h1.mono
    rintro _ ⟨k, hk, rfl⟩
    show P.eval (k : ℚ) = (Polynomial.C c).eval (k : ℚ)
    rw [hP k, Polynomial.eval_C]
    exact hk
  have h3 := Polynomial.eq_of_infinite_eval_eq P (Polynomial.C c) h2
  rw [← hP n, h3, Polynomial.eval_C]

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro n i a c hp hi j hinf k
  apply H _ _ (knot_tw hp hi j) (knot_tw hp hi k)
  intro v hv m hf
  have hfd := fd_zero v hv m hf n i a c hp hi
  have hinf' : {t : ℕ | (fun t => v (twist n i a c t)) t = v (twist n i a c j)}.Infinite := by
    apply hinf.mono
    intro t ht
    have ht' : Isotopic (twist n i a c j) (twist n i a c t) := ht
    show v (twist n i a c t) = v (twist n i a c j)
    unfold IsKnotInvariant at hv
    exact (hv _ _ (knot_tw hp hi j) (knot_tw hp hi t) ht').symm
  exact (const_of _ (m + 1) hfd _ hinf' k).symm
