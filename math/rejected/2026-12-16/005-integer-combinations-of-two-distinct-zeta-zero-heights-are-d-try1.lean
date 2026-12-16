-- @@ Hyp
/-- The set of positive ordinates `γ > 0` of the nontrivial zeros of the Riemann zeta
function, meaning zeros `s` in the critical strip `0 < Re s < 1`. Each ordinate is
counted once, as an element of a set. -/
def zetaZeroOrdinates : Set ℝ :=
  {γ : ℝ | 0 < γ ∧ ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ s.im = γ ∧ riemannZeta s = 0}

/-- Linear independence conjecture: the positive ordinates of the nontrivial zeros
of the Riemann zeta function are linearly independent over `ℚ`. -/
def Hypothesis : Prop :=
  LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))

-- @@ Stmt
/-- The additive subgroup of `ℝ` consisting of all integer combinations of two reals. -/
def pairGroup (a b : ℝ) : AddSubgroup ℝ where
  carrier := {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) * a + (n : ℝ) * b}
  zero_mem' := ⟨0, 0, by push_cast; ring⟩
  add_mem' := by
    rintro x y ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

/-- For any two distinct positive ordinates of nontrivial zeros of the Riemann zeta
function, the integer combinations of the two ordinates form a dense subset of `ℝ`. -/
def Result : Prop :=
  ∀ γ₁ ∈ zetaZeroOrdinates, ∀ γ₂ ∈ zetaZeroOrdinates, γ₁ ≠ γ₂ →
    Dense {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) * γ₁ + (n : ℝ) * γ₂}

-- @@ Proof
lemma coe_pairGroup (a b : ℝ) :
    ((pairGroup a b : AddSubgroup ℝ) : Set ℝ)
      = {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) * a + (n : ℝ) * b} := rfl

lemma mem_pairGroup_left (a b : ℝ) : a ∈ pairGroup a b := by
  show ∃ m n : ℤ, a = (m : ℝ) * a + (n : ℝ) * b
  exact ⟨1, 0, by push_cast; ring⟩

lemma mem_pairGroup_right (a b : ℝ) : b ∈ pairGroup a b := by
  show ∃ m n : ℤ, b = (m : ℝ) * a + (n : ℝ) * b
  exact ⟨0, 1, by push_cast; ring⟩

/-- Step 2: two distinct ordinates satisfy no nontrivial integer relation. -/
lemma indep_pair (h : Hypothesis) {γ₁ γ₂ : ℝ} (h₁ : γ₁ ∈ zetaZeroOrdinates)
    (h₂ : γ₂ ∈ zetaZeroOrdinates) (hne : γ₁ ≠ γ₂) {m n : ℤ}
    (hmn : (m : ℝ) * γ₁ + (n : ℝ) * γ₂ = 0) : m = 0 ∧ n = 0 := by
  classical
  obtain ⟨a, b, hab, hav, hbv⟩ :
      ∃ a b : zetaZeroOrdinates, a ≠ b ∧ (a : ℝ) = γ₁ ∧ (b : ℝ) = γ₂ :=
    ⟨⟨γ₁, h₁⟩, ⟨γ₂, h₂⟩, by simp [Subtype.ext_iff, hne], rfl, rfl⟩
  have e1 : (if a = a then (m : ℚ) else (n : ℚ)) = (m : ℚ) := if_pos rfl
  have e2 : (if b = a then (m : ℚ) else (n : ℚ)) = (n : ℚ) := if_neg (Ne.symm hab)
  have hsum : ∑ x ∈ ({a, b} : Finset zetaZeroOrdinates),
      (if x = a then (m : ℚ) else (n : ℚ)) • (x : ℝ) = 0 := by
    rw [Finset.sum_pair hab, e1, e2, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      zsmul_eq_mul, zsmul_eq_mul, hav, hbv]
    exact hmn
  have key := linearIndependent_iff'.1 h {a, b}
    (fun x => if x = a then (m : ℚ) else (n : ℚ)) hsum
  have hm : (if a = a then (m : ℚ) else (n : ℚ)) = 0 := key a (by simp)
  have hn : (if b = a then (m : ℚ) else (n : ℚ)) = 0 := key b (by simp)
  rw [e1] at hm
  rw [e2] at hn
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩

/-- Step 4: a subgroup of `ℝ` with a positive element either has arbitrarily small
positive elements or consists of integer multiples of a single real. -/
lemma small_or_multiples (G : AddSubgroup ℝ) (hne : ∃ g ∈ G, 0 < g) :
    (∀ ε : ℝ, 0 < ε → ∃ g ∈ G, 0 < g ∧ g < ε) ∨
      ∃ a : ℝ, ∀ x ∈ G, ∃ k : ℤ, x = (k : ℝ) * a := by
  by_cases h : ∀ ε : ℝ, 0 < ε → ∃ g ∈ G, 0 < g ∧ g < ε
  · exact Or.inl h
  right
  obtain ⟨ε, hε, hno⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ G, 0 < g → ε ≤ g := by
    by_contra hc
    apply h
    intro ε hε
    by_contra hc2
    exact hc ⟨ε, hε, fun g hg hpos =>
      not_lt.mp (fun hlt => hc2 ⟨g, hg, hpos, hlt⟩)⟩
  have hSne : ({g : ℝ | g ∈ G ∧ 0 < g}).Nonempty := by
    obtain ⟨g, hg, hp⟩ := hne
    exact ⟨g, hg, hp⟩
  have hSb : BddBelow {g : ℝ | g ∈ G ∧ 0 < g} :=
    ⟨ε, fun g hg => hno g hg.1 hg.2⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, IsGLB {g : ℝ | g ∈ G ∧ 0 < g} s :=
    ⟨_, isGLB_csInf hSne hSb⟩
  have hεs : ε ≤ s := hs.2 (fun g hg => hno g hg.1 hg.2)
  have hs0 : 0 < s := lt_of_lt_of_le hε hεs
  have hlow : ∀ g ∈ G, 0 < g → s ≤ g := fun g hg hp => hs.1 ⟨hg, hp⟩
  have happ : ∀ t : ℝ, s < t → ∃ g ∈ G, 0 < g ∧ g < t := by
    intro t ht
    by_contra hc
    have hts : t ≤ s := hs.2 (fun g hg =>
      not_lt.mp (fun hlt => hc ⟨g, hg.1, hg.2, hlt⟩))
    linarith
  have hsG : s ∈ G := by
    by_contra hsn
    obtain ⟨g, hg, hgp, hgl⟩ := happ (2 * s) (by linarith)
    have h1 : s ≤ g := hlow g hg hgp
    have h2 : s < g := lt_of_le_of_ne h1 (fun e => hsn (by rw [e]; exact hg))
    obtain ⟨g', hg', hgp', hgl'⟩ := happ g h2
    have h3 : s ≤ g' := hlow g' hg' hgp'
    have h4 : s ≤ g - g' := hlow (g - g') (G.sub_mem hg hg') (by linarith)
    linarith
  refine ⟨s, fun x hx => ⟨⌊x / s⌋, ?_⟩⟩
  have hm : x - ((⌊x / s⌋ : ℤ) : ℝ) * s ∈ G := by
    have h5 := G.zsmul_mem hsG ⌊x / s⌋
    rw [zsmul_eq_mul] at h5
    exact G.sub_mem hx h5
  have h6 : ((⌊x / s⌋ : ℤ) : ℝ) * s ≤ x := (le_div_iff₀ hs0).mp (Int.floor_le _)
  have h7 : x < (((⌊x / s⌋ : ℤ) : ℝ) + 1) * s :=
    (div_lt_iff₀ hs0).mp (Int.lt_floor_add_one _)
  rw [add_mul, one_mul] at h7
  rcases eq_or_lt_of_le h6 with e | hlt
  · exact e.symm
  · exfalso
    have h8 := hlow _ hm (by linarith)
    linarith

/-- Step 5: arbitrarily small positive elements make a subgroup of `ℝ` dense. -/
lemma dense_of_small (G : AddSubgroup ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g ∈ G, 0 < g ∧ g < ε) : Dense (G : Set ℝ) := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨g, hg, hp, hl⟩ := h r hr
  have h5 := G.zsmul_mem hg ⌊x / g⌋
  rw [zsmul_eq_mul] at h5
  have h6 : ((⌊x / g⌋ : ℤ) : ℝ) * g ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
  have h7 : x < (((⌊x / g⌋ : ℤ) : ℝ) + 1) * g :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  rw [add_mul, one_mul] at h7
  refine ⟨((⌊x / g⌋ : ℤ) : ℝ) * g, ?_, h5⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem main : Hypothesis → Result := by
  intro h γ₁ h₁ γ₂ h₂ hne
  have h2pos : (0 : ℝ) < γ₂ := h₂.1
  have hg₁ : γ₁ ∈ pairGroup γ₁ γ₂ := mem_pairGroup_left γ₁ γ₂
  have hg₂ : γ₂ ∈ pairGroup γ₁ γ₂ := mem_pairGroup_right γ₁ γ₂
  rw [← coe_pairGroup γ₁ γ₂]
  rcases small_or_multiples (pairGroup γ₁ γ₂) ⟨γ₂, hg₂, h2pos⟩ with hd | ⟨a, ha⟩
  · exact dense_of_small _ hd
  · exfalso
    obtain ⟨k, hk⟩ := ha γ₁ hg₁
    obtain ⟨l, hl⟩ := ha γ₂ hg₂
    have hrel : (l : ℝ) * γ₁ + ((-k : ℤ) : ℝ) * γ₂ = 0 := by
      push_cast
      linear_combination (l : ℝ) * hk - (k : ℝ) * hl
    obtain ⟨hl0, -⟩ := indep_pair h h₁ h₂ hne hrel
    have hz : γ₂ = 0 := by
      rw [hl0] at hl
      simpa using hl
    linarith
