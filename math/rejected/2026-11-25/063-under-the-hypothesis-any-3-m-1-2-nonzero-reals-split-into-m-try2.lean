-- @@ Hyp
/-- Position on the circle of circumference one, at time `t`, of a runner with constant
speed `s` that starts at the origin at time zero. -/
def runnerPos (s t : ℝ) : UnitAddCircle := ((t * s : ℝ) : UnitAddCircle)

/-- Lonely runner conjecture: for any number `k` of runners with pairwise distinct constant
real speeds, starting together on the unit circle, each runner is at some time at (arc)
distance at least `1 / k` from all the others. -/
def Hypothesis : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℝ), Function.Injective v →
    ∀ i : Fin k, ∃ t : ℝ, 0 ≤ t ∧
      ∀ j : Fin k, j ≠ i →
        (1 : ℝ) / (k : ℝ) ≤ dist (runnerPos (v i) t) (runnerPos (v j) t)

-- @@ Stmt
/-- `S` can be coloured with `m` colours with no monochromatic solution of `x + y = z`
inside `S` (the case `x = y` is included). -/
def SchurColorable (m : ℕ) (S : Set ℝ) : Prop :=
  ∃ c : ℝ → ℕ, (∀ x ∈ S, c x < m) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y = z → ¬ (c x = c y ∧ c y = c z)

/-- Transfer: a sum-free `m`-colouring of the real interval `[1, X)` yields a sum-free
`(m+1)`-colouring of every set of fewer than `3 X - 1` nonzero reals. In particular any
`(3 ^ m - 1) / 2` nonzero reals split into `m` sum-free classes. -/
def Result : Prop :=
  (∀ (m : ℕ) (X : ℝ), SchurColorable m (Set.Ico 1 X) →
    ∀ A : Finset ℝ, (0 : ℝ) ∉ A → (A.card : ℝ) + 1 < 3 * X →
      SchurColorable (m + 1) (A : Set ℝ)) ∧
  (∀ (m : ℕ) (A : Finset ℝ), (0 : ℝ) ∉ A → 2 * A.card + 1 ≤ 3 ^ m →
    SchurColorable m (A : Set ℝ))

-- @@ Proof
lemma lonely (H : Hypothesis) (A : Finset ℝ) (h0 : (0 : ℝ) ∉ A) :
    ∃ t : ℝ, ∀ a ∈ A, 1 / ((A.card : ℝ) + 1) ≤ |t * a - round (t * a)| := by
  have hc : (insert (0 : ℝ) A).card = A.card + 1 := Finset.card_insert_of_notMem h0
  have e : {x // x ∈ insert (0 : ℝ) A} ≃ Fin (A.card + 1) := Finset.equivFinOfCardEq hc
  obtain ⟨t, -, ht⟩ := H (A.card + 1)
    (fun i => ((e.symm i : {x // x ∈ insert (0 : ℝ) A}) : ℝ))
    (fun i j hij => e.symm.injective (Subtype.ext hij))
    (e ⟨0, Finset.mem_insert_self 0 A⟩)
  refine ⟨t, fun a ha => ?_⟩
  have hne : e ⟨a, Finset.mem_insert_of_mem ha⟩ ≠ e ⟨0, Finset.mem_insert_self 0 A⟩ := by
    intro h
    have h2 : a = 0 := congrArg Subtype.val (e.injective h)
    rw [h2] at ha
    exact h0 ha
  have h := ht _ hne
  have h4 : (1 : ℝ) / ((A.card + 1 : ℕ) : ℝ) ≤ dist (runnerPos 0 t) (runnerPos a t) := by
    simpa only [Equiv.symm_apply_apply] using h
  have h3 : dist (runnerPos 0 t) (runnerPos a t) = |t * a - round (t * a)| := by
    rw [dist_comm, dist_eq_norm]
    unfold runnerPos
    rw [← AddCircle.coe_sub, mul_zero, sub_zero, UnitAddCircle.norm_eq]
  rw [h3] at h4
  push_cast at h4
  exact h4

lemma int_cases (n : ℤ) : (n : ℝ) ≤ -2 ∨ (n : ℝ) = -1 ∨ (n : ℝ) = 0 ∨ (n : ℝ) = 1 ∨
    (2 : ℝ) ≤ (n : ℝ) := by
  have h : n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  rcases h with h | h | h | h | h
  · left
    exact_mod_cast h
  · right; left
    rw [h]; norm_num
  · right; right; left
    rw [h]; norm_num
  · right; right; right; left
    rw [h]; norm_num
  · right; right; right; right
    exact_mod_cast h

lemma out_cases (a : ℝ) (h : ¬ (-1 / 3 ≤ a ∧ a < 1 / 3)) : a < -1 / 3 ∨ 1 / 3 ≤ a := by
  by_cases h1 : a < -1 / 3
  · exact Or.inl h1
  · right
    by_contra h2
    exact h ⟨not_lt.mp h1, not_le.mp h2⟩

lemma mid (a b c : ℝ) (n : ℤ) (h : a + b - c = (n : ℝ))
    (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hc : |c| ≤ 1 / 2)
    (ha' : ¬ (-1 / 3 ≤ a ∧ a < 1 / 3)) (hb' : ¬ (-1 / 3 ≤ b ∧ b < 1 / 3))
    (hc' : ¬ (-1 / 3 ≤ c ∧ c < 1 / 3)) : False := by
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  rcases out_cases a ha' with pa | pa <;> rcases out_cases b hb' with pb | pb <;>
    rcases out_cases c hc' with pc | pc <;>
    rcases int_cases n with hn | hn | hn | hn | hn <;> linarith

lemma abs_tri (a b c : ℝ) (h : a + b = c) :
    |c| = |a| + |b| ∨ |a| = |c| + |b| ∨ |b| = |c| + |a| := by
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rcases abs_cases c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
    rw [ha, hb, hc] <;>
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)

lemma transfer (H : Hypothesis) (m : ℕ) (X : ℝ) (hX : SchurColorable m (Set.Ico 1 X))
    (A : Finset ℝ) (h0 : (0 : ℝ) ∉ A) (hA : (A.card : ℝ) + 1 < 3 * X) :
    SchurColorable (m + 1) (A : Set ℝ) := by
  obtain ⟨t, ht⟩ := lonely H A h0
  obtain ⟨c, hcm, hc⟩ := hX
  have hK0 : (0 : ℝ) < (A.card : ℝ) + 1 := by positivity
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = (A.card : ℝ) + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKd]; exact hK0
  have hKX : K < 3 * X := by rw [hKd]; exact hA
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, ∀ a, s a = t * a - round (t * a) := ⟨_, fun _ => rfl⟩
  have hs1 : ∀ a, |s a| ≤ 1 / 2 := by
    intro a
    rw [hs a]
    exact abs_sub_round _
  have hs2 : ∀ a ∈ A, 1 ≤ |s a| * K := by
    intro a ha
    have h := ht a ha
    rw [← hs a, ← hKd, div_le_iff₀ hK] at h
    exact h
  have outer : ∀ a ∈ A, (-1 / 3 ≤ s a ∧ s a < 1 / 3) → |s a| * K ∈ Set.Ico 1 X := by
    intro a ha hh
    obtain ⟨p1, p2⟩ := hh
    have h1 : |s a| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := mul_le_mul_of_nonneg_right h1 hK.le
    exact ⟨hs2 a ha, by linarith⟩
  have hadd : ∀ x y z : ℝ, x + y = z → ∃ n : ℤ, s x + s y - s z = (n : ℝ) := by
    intro x y z h
    refine ⟨round (t * z) - round (t * x) - round (t * y), ?_⟩
    have h1 : t * z = t * x + t * y := by rw [← h]; ring
    have hx := hs x
    have hy := hs y
    have hz := hs z
    rw [Int.cast_sub, Int.cast_sub]
    linarith
  refine ⟨fun a => if -1 / 3 ≤ s a ∧ s a < 1 / 3 then c (|s a| * K) else m, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ A := Finset.mem_coe.mp ha
    by_cases h : -1 / 3 ≤ s a ∧ s a < 1 / 3
    · have h1 := hcm _ (outer a ha' h)
      show (if -1 / 3 ≤ s a ∧ s a < 1 / 3 then c (|s a| * K) else m) < m + 1
      rw [if_pos h]
      omega
    · show (if -1 / 3 ≤ s a ∧ s a < 1 / 3 then c (|s a| * K) else m) < m + 1
      rw [if_neg h]
      omega
  · intro x hx y hy z hz hxyz hcol
    obtain ⟨h1, h2⟩ := hcol
    have hx' : x ∈ A := Finset.mem_coe.mp hx
    have hy' : y ∈ A := Finset.mem_coe.mp hy
    have hz' : z ∈ A := Finset.mem_coe.mp hz
    obtain ⟨n, hn⟩ := hadd x y z hxyz
    dsimp only at h1 h2
    by_cases px : -1 / 3 ≤ s x ∧ s x < 1 / 3
    · have cx := hcm _ (outer x hx' px)
      have py : -1 / 3 ≤ s y ∧ s y < 1 / 3 := by
        by_contra py
        rw [if_pos px, if_neg py] at h1
        omega
      have cy := hcm _ (outer y hy' py)
      have pz : -1 / 3 ≤ s z ∧ s z < 1 / 3 := by
        by_contra pz
        rw [if_pos py, if_neg pz] at h2
        omega
      rw [if_pos px, if_pos py] at h1
      rw [if_pos py, if_pos pz] at h2
      have ox := outer x hx' px
      have oy := outer y hy' py
      have oz := outer z hz' pz
      obtain ⟨x1, x2⟩ := px
      obtain ⟨y1, y2⟩ := py
      obtain ⟨z1, z2⟩ := pz
      have e : s x + s y = s z := by
        rcases int_cases n with q | q | q | q | q <;> linarith
      rcases abs_tri _ _ _ e with q | q | q
      · exact hc _ ox _ oy _ oz (by rw [q]; ring) ⟨h1, h2⟩
      · exact hc _ oz _ oy _ ox (by rw [q]; ring) ⟨h2.symm, h1.symm⟩
      · exact hc _ oz _ ox _ oy (by rw [q]; ring) ⟨(h1.trans h2).symm, h1⟩
    · have py : ¬ (-1 / 3 ≤ s y ∧ s y < 1 / 3) := by
        intro py
        have cy := hcm _ (outer y hy' py)
        rw [if_neg px, if_pos py] at h1
        omega
      have pz : ¬ (-1 / 3 ≤ s z ∧ s z < 1 / 3) := by
        intro pz
        have cz := hcm _ (outer z hz' pz)
        rw [if_neg py, if_pos pz] at h2
        omega
      exact mid _ _ _ n hn (hs1 x) (hs1 y) (hs1 z) px py pz

lemma triple (m : ℕ) (X : ℝ) (hX1 : 1 ≤ X) (hX : SchurColorable m (Set.Ico 1 X)) :
    SchurColorable (m + 1) (Set.Ico 1 (3 * X - 1)) := by
  obtain ⟨c, hcm, hc⟩ := hX
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℕ, ∀ w, d w =
      if w < X then c w else if w < 2 * X then m else c (w - (2 * X - 1)) :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ w : ℝ, 1 ≤ w → w < 3 * X - 1 →
      (w < X ∧ d w = c w ∧ d w < m) ∨ (X ≤ w ∧ w < 2 * X ∧ d w = m) ∨
      (2 * X ≤ w ∧ d w = c (w - (2 * X - 1)) ∧ d w < m) := by
    intro w w1 w2
    have hw := hd w
    by_cases p : w < X
    · rw [if_pos p] at hw
      have h := hcm w ⟨w1, p⟩
      exact Or.inl ⟨p, hw, by omega⟩
    · rw [if_neg p] at hw
      by_cases q : w < 2 * X
      · rw [if_pos q] at hw
        exact Or.inr (Or.inl ⟨not_lt.mp p, q, hw⟩)
      · rw [if_neg q] at hw
        have q' : 2 * X ≤ w := not_lt.mp q
        have h := hcm (w - (2 * X - 1)) ⟨by linarith, by linarith⟩
        exact Or.inr (Or.inr ⟨q', hw, by omega⟩)
  refine ⟨d, ?_, ?_⟩
  · intro w hw
    rcases key w hw.1 hw.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  · intro x hx y hy z hz hxyz hcol
    obtain ⟨h1, h2⟩ := hcol
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    rcases key x hx1 hx2 with ⟨ax, ex, lx⟩ | ⟨ax, bx, ex⟩ | ⟨ax, ex, lx⟩ <;>
      rcases key y hy1 hy2 with ⟨ay, ey, ly⟩ | ⟨ay, by', ey⟩ | ⟨ay, ey, ly⟩ <;>
      rcases key z hz1 hz2 with ⟨az, ez, lz⟩ | ⟨az, bz, ez⟩ | ⟨az, ez, lz⟩ <;>
      first
        | (exfalso; omega)
        | (exfalso; linarith)
        | exact hc x ⟨hx1, ax⟩ y ⟨hy1, ay⟩ z ⟨hz1, az⟩ hxyz ⟨by omega, by omega⟩
        | exact hc x ⟨hx1, ax⟩ (y - (2 * X - 1)) ⟨by linarith, by linarith⟩
            (z - (2 * X - 1)) ⟨by linarith, by linarith⟩ (by linarith)
            ⟨by omega, by omega⟩
        | exact hc (x - (2 * X - 1)) ⟨by linarith, by linarith⟩ y ⟨hy1, ay⟩
            (z - (2 * X - 1)) ⟨by linarith, by linarith⟩ (by linarith)
            ⟨by omega, by omega⟩

lemma interval (m : ℕ) : SchurColorable m (Set.Ico 1 (((3 : ℝ) ^ m + 1) / 2)) := by
  induction m with
  | zero =>
    have hempty : ∀ x : ℝ, x ∈ Set.Ico (1 : ℝ) (((3 : ℝ) ^ 0 + 1) / 2) → False := by
      intro x hx
      obtain ⟨h1, h2⟩ := hx
      rw [pow_zero] at h2
      linarith
    exact ⟨fun _ => 0, fun x hx => (hempty x hx).elim,
      fun x hx => (hempty x hx).elim⟩
  | succ m ih =>
    have hp : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h := triple m _ (by linarith) ih
    have e : 3 * (((3 : ℝ) ^ m + 1) / 2) - 1 = ((3 : ℝ) ^ (m + 1) + 1) / 2 := by
      rw [pow_succ]; ring
    rw [e] at h
    exact h

theorem main : Hypothesis → Result := by
  intro H
  refine ⟨fun m X hX A h0 hA => transfer H m X hX A h0 hA, ?_⟩
  intro m A h0 hA
  cases m with
  | zero =>
    rw [pow_zero] at hA
    have h : A.card = 0 := by omega
    have hE : A = ∅ := Finset.card_eq_zero.mp h
    subst hE
    exact ⟨fun _ => 0, fun x hx => by simp at hx, fun x hx => by simp at hx⟩
  | succ m =>
    refine transfer H m _ (interval m) A h0 ?_
    have h : 2 * (A.card : ℝ) + 1 ≤ (3 : ℝ) ^ (m + 1) := by exact_mod_cast hA
    rw [pow_succ] at h
    linarith
