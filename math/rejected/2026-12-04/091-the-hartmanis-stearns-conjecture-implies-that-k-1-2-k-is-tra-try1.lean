-- @@ Hyp
/-- A digit sequence `d : ℕ → Fin b` can be computed in real time: a multi-stack
machine (Mathlib's `Turing.TM2`, with finitely many stacks, finite stack alphabets,
finitely many labels and a finite internal state) runs from the start configuration,
where every stack is empty. It never halts, and right after step `n + 1` its
internal state shows the `n`-th digit. So it prints exactly one digit per step. -/
def RealTimeComputableSeq (b : ℕ) (d : ℕ → Fin b) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (Γ : K → Type) (_ : ∀ k, Fintype (Γ k))
    (Λ : Type) (_ : Fintype Λ) (σ : Type) (_ : Fintype σ)
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (q₀ : Λ) (v₀ : σ) (out : σ → Fin b)
    (c : ℕ → Turing.TM2.Cfg Γ Λ σ),
      c 0 = ⟨some q₀, v₀, fun _ => []⟩ ∧
      ∀ n, Turing.TM2.step M (c n) = some (c (n + 1)) ∧ out (c (n + 1)).var = d n

/-- A real number `x` can be computed in real time in base `b` if some base-`b`
expansion of its fractional part has a digit sequence that can be computed in
real time. -/
def RealTimeComputableReal (b : ℕ) (x : ℝ) : Prop :=
  ∃ d : ℕ → Fin b, RealTimeComputableSeq b d ∧
    HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x)

/-- Hartmanis–Stearns conjecture: every real number that can be computed in real
time in some base `b ≥ 2` is either rational or transcendental. -/
def Hypothesis : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x →
    (∃ q : ℚ, x = (q : ℝ)) ∨ Transcendental ℚ x

-- @@ Stmt
/-- The real number `∑_{k ≥ 1} 2^(-k^2)`, written as a sum over `k ≥ 0` of `2^(-(k+1)^2)`.
Its binary expansion has a `1` exactly at the perfect-square positions. -/
def xi : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ ((k + 1) ^ 2)

/-- `∑_{k ≥ 1} 2^(-k^2)` is transcendental over `ℚ`. -/
def Result : Prop := Transcendental ℚ xi

-- @@ Proof
abbrev Gm : Bool → Type := fun _ => Unit

def hsBody (s : Bool) : Turing.TM2.Stmt Gm Unit (Bool × Bool) :=
  Turing.TM2.Stmt.pop s (fun v o => (v.1, o.isNone))
    (Turing.TM2.Stmt.branch (fun v => v.2)
      (Turing.TM2.Stmt.push (!s) (fun _ => ())
        (Turing.TM2.Stmt.push (!s) (fun _ => ())
          (Turing.TM2.Stmt.load (fun v => (!v.1, v.2))
            (Turing.TM2.Stmt.goto (fun _ => ())))))
      (Turing.TM2.Stmt.push (!s) (fun _ => ())
        (Turing.TM2.Stmt.goto (fun _ => ()))))

def hsMach : Unit → Turing.TM2.Stmt Gm Unit (Bool × Bool) :=
  fun _ => Turing.TM2.Stmt.branch (fun v => v.1) (hsBody true) (hsBody false)

def hsAbs : ℕ × ℕ × Bool × Bool → ℕ × ℕ × Bool × Bool
  | (0, b, d, _) => (b + 2, 0, !d, true)
  | (a + 1, b, d, _) => (a, b + 1, d, false)

def hsSt : ℕ → ℕ × ℕ × Bool × Bool
  | 0 => (0, 0, true, false)
  | n + 1 => hsAbs (hsSt n)

def hsCfg (s : ℕ × ℕ × Bool × Bool) : Turing.TM2.Cfg Gm Unit (Bool × Bool) :=
  ⟨some (), (s.2.2.1, s.2.2.2),
    fun k => if k = s.2.2.1 then List.replicate s.1 () else List.replicate s.2.1 ()⟩

theorem hs_cfg_ext {c₁ c₂ : Turing.TM2.Cfg Gm Unit (Bool × Bool)} (h1 : c₁.l = c₂.l)
    (h2 : c₁.var = c₂.var) (h3 : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  obtain ⟨l₁, v₁, s₁⟩ := c₁
  obtain ⟨l₂, v₂, s₂⟩ := c₂
  have e : s₁ = s₂ := funext h3
  dsimp only at h1 h2
  subst h1 h2 e
  rfl

theorem hs_step (s : ℕ × ℕ × Bool × Bool) :
    Turing.TM2.step hsMach (hsCfg s) = some (hsCfg (hsAbs s)) := by
  obtain ⟨a, b, d, o⟩ := s
  cases d <;> cases a
  all_goals
    apply congrArg some
    apply hs_cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> rfl

theorem hs_c0 : hsCfg (hsSt 0) = ⟨some (), (true, false), fun _ => []⟩ := by
  apply hs_cfg_ext
  · rfl
  · rfl
  · intro k
    cases k <;> rfl

theorem hs_st_succ (n : ℕ) : hsSt (n + 1) = hsAbs (hsSt n) := rfl

theorem hs_abs_pos (a b : ℕ) (d o : Bool) (h : 0 < a) :
    hsAbs (a, b, d, o) = (a - 1, b + 1, d, false) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  show (a, b + 1, d, false) = (a + 1 - 1, b + 1, d, false)
  rw [Nat.add_sub_cancel]

theorem hs_phase (j : ℕ) (d₀ o₀ : Bool) (h0 : hsSt (j ^ 2) = (2 * j, 0, d₀, o₀)) :
    ∀ i, 0 < i → i ≤ 2 * j → hsSt (j ^ 2 + i) = (2 * j - i, i, d₀, false) := by
  intro i
  induction i with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ i ih =>
    intro _ h2
    rw [← Nat.add_assoc, hs_st_succ]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [Nat.add_zero, h0, hs_abs_pos (2 * j) 0 d₀ o₀ (by omega)]
      all_goals simp
    · rw [ih hi (by omega), hs_abs_pos (2 * j - i) i d₀ false (by omega), Nat.sub_sub]

theorem hs_start (j : ℕ) :
    ∃ d₀ o₀, hsSt (j ^ 2) = (2 * j, 0, d₀, o₀) ∧ (o₀ = true ↔ j ≠ 0) := by
  induction j with
  | zero => exact ⟨true, false, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨d₀, o₀, h, -⟩ := ih
    have h2 : ∃ o, hsSt (j ^ 2 + 2 * j) = (0, 2 * j, d₀, o) := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        exact ⟨o₀, by simpa using h⟩
      · refine ⟨false, ?_⟩
        rw [hs_phase j d₀ o₀ h (2 * j) (by omega) le_rfl, Nat.sub_self]
    obtain ⟨o, ho⟩ := h2
    refine ⟨!d₀, true, ?_, by simp⟩
    rw [show (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 by ring, hs_st_succ, ho]
    show (2 * j + 2, 0, !d₀, true) = (2 * (j + 1), 0, !d₀, true)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]

theorem hs_decomp (m : ℕ) : ∃ j i, m = j ^ 2 + i ∧ i ≤ 2 * j := by
  induction m with
  | zero => exact ⟨0, 0, by norm_num, le_rfl⟩
  | succ m ih =>
    obtain ⟨j, i, hm, hi⟩ := ih
    rcases Nat.lt_or_ge i (2 * j) with h | h
    · exact ⟨j, i + 1, by omega, by omega⟩
    · refine ⟨j + 1, 0, ?_, by omega⟩
      have : i = 2 * j := by omega
      subst this
      rw [hm]
      ring

def hsDig (n : ℕ) : Fin 2 := if (hsSt (n + 1)).2.2.2 then 1 else 0

def hsOut (v : Bool × Bool) : Fin 2 := if v.2 then 1 else 0

theorem hs_dig_one (k : ℕ) : hsDig (k ^ 2 + 2 * k) = 1 := by
  obtain ⟨d₀, o₀, h, ho⟩ := hs_start (k + 1)
  have ho' : o₀ = true := ho.2 (Nat.succ_ne_zero k)
  subst ho'
  have e : k ^ 2 + 2 * k + 1 = (k + 1) ^ 2 := by ring
  unfold hsDig
  rw [e, h]
  all_goals rfl

theorem hs_dig_zero (n : ℕ) (hn : ∀ k, n ≠ k ^ 2 + 2 * k) : hsDig n = 0 := by
  obtain ⟨j, i, hm, hi⟩ := hs_decomp (n + 1)
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · exfalso
    subst h0
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp at hm
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      apply hn j'
      have e : (j' + 1) ^ 2 = j' ^ 2 + 2 * j' + 1 := by ring
      omega
  · obtain ⟨d₀, o₀, hs, -⟩ := hs_start j
    unfold hsDig
    rw [hm, hs_phase j d₀ o₀ hs i hpos hi]
    all_goals rfl

theorem hs_dig_rt : RealTimeComputableSeq 2 hsDig :=
  ⟨Bool, inferInstance, inferInstance, Gm, fun _ => inferInstance, Unit, inferInstance,
    Bool × Bool, inferInstance, hsMach, (), (true, false), hsOut, fun n => hsCfg (hsSt n),
    hs_c0, fun n => ⟨hs_step (hsSt n), rfl⟩⟩

def hsTerm (n : ℕ) : ℝ := ((hsDig n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1)

theorem hs_term_g (k : ℕ) : hsTerm (k ^ 2 + 2 * k) = (1 : ℝ) / 2 ^ ((k + 1) ^ 2) := by
  rw [hsTerm, hs_dig_one, show k ^ 2 + 2 * k + 1 = (k + 1) ^ 2 by ring]
  simp

theorem hs_term_zero (n : ℕ) (hn : ∀ k, n ≠ k ^ 2 + 2 * k) : hsTerm n = 0 := by
  rw [hsTerm, hs_dig_zero n hn]
  simp

theorem hs_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem hs_one_div_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 2 > 0) h)

theorem hs_xi_hasSum : HasSum (fun k : ℕ => (1 : ℝ) / 2 ^ ((k + 1) ^ 2)) xi := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) / 2 ^ ((k + 1) ^ 2)) :=
    summable_one_div_pow_of_le (by norm_num) (fun k => by
      show k ≤ (k + 1) ^ 2
      have : (k + 1) ^ 2 = k + (k * k + k + 1) := by ring
      omega)
  exact hs.hasSum

theorem hs_term_hasSum : HasSum hsTerm xi := by
  have hmono : StrictMono (fun k : ℕ => k ^ 2 + 2 * k) := by
    intro a b hab
    have : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab.le 2
    show a ^ 2 + 2 * a < b ^ 2 + 2 * b
    omega
  have hf : ∀ x ∉ Set.range (fun k : ℕ => k ^ 2 + 2 * k), hsTerm x = 0 := by
    intro n hn
    apply hs_term_zero
    intro k hk
    exact hn (Set.mem_range.mpr ⟨k, hk.symm⟩)
  have e : (hsTerm ∘ fun k : ℕ => k ^ 2 + 2 * k) = fun k : ℕ => (1 : ℝ) / 2 ^ ((k + 1) ^ 2) :=
    funext hs_term_g
  have h' : HasSum (hsTerm ∘ fun k : ℕ => k ^ 2 + 2 * k) xi := by
    rw [e]
    exact hs_xi_hasSum
  exact (hmono.injective.hasSum_iff hf).mp h'

theorem hs_xi_nonneg : 0 ≤ xi := by
  unfold xi
  exact tsum_nonneg (fun k => by positivity)

def hsX (k : ℕ) : ℝ := 1 / 2 ^ ((k + 1) ^ 2)

def hsGeo (n : ℕ) : ℝ := 1 / 2 / 2 ^ n

theorem hs_xi_lt_one : xi < 1 := by
  have hf : HasSum hsX xi := hs_xi_hasSum
  have hg : HasSum hsGeo 1 := hasSum_geometric_two' 1
  have hi : hsX 1 < hsGeo 1 := by
    show (1 : ℝ) / 2 ^ ((1 + 1) ^ 2) < 1 / 2 / 2 ^ 1
    norm_num
  refine hasSum_lt ?_ hi hf hg
  intro k
  show (1 : ℝ) / 2 ^ ((k + 1) ^ 2) ≤ 1 / 2 / 2 ^ k
  have e : (1 : ℝ) / 2 / 2 ^ k = 1 / 2 ^ (k + 1) := by
    first
      | ring
      | rw [div_div, ← pow_succ']
  rw [e]
  apply hs_one_div_le
  have : (k + 1) ^ 2 = (k + 1) + (k * k + k) := by ring
  omega

def hsPart (D : ℕ) : ℝ := ∑ i ∈ Finset.range D, (1 : ℝ) / 2 ^ ((i + 1) ^ 2)

theorem hs_xi_irrational (r : ℚ) : xi ≠ (r : ℝ) := by
  intro hr
  have hdpos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hden : (0 : ℝ) < r.den := by exact_mod_cast hdpos
  have hne : (r.den : ℝ) ≠ 0 := hden.ne'
  have hxi : (r.den : ℝ) * xi = r.num := by
    rw [hr, Rat.cast_def]
    field_simp
  have htail0 := (hasSum_nat_add_iff' r.den).mpr hs_xi_hasSum
  have htail : HasSum (fun n : ℕ => (1 : ℝ) / 2 ^ ((n + r.den + 1) ^ 2))
      (xi - hsPart r.den) := htail0
  have hτpos : 0 < xi - hsPart r.den := by
    have hle0 : ∀ n : ℕ, (fun _ : ℕ => (0 : ℝ)) n
        ≤ (fun n : ℕ => (1 : ℝ) / 2 ^ ((n + r.den + 1) ^ 2)) n := fun n => by
      dsimp only
      positivity
    have hlt0 : (fun _ : ℕ => (0 : ℝ)) 0
        < (fun n : ℕ => (1 : ℝ) / 2 ^ ((n + r.den + 1) ^ 2)) 0 := by
      dsimp only
      positivity
    exact hasSum_lt hle0 hlt0 hasSum_zero htail
  have hτle : xi - hsPart r.den ≤ 1 / 2 ^ (r.den ^ 2 + r.den) := by
    refine hasSum_le ?_ htail (hasSum_geometric_two' (1 / 2 ^ (r.den ^ 2 + r.den)))
    intro n
    show (1 : ℝ) / 2 ^ ((n + r.den + 1) ^ 2) ≤ 1 / 2 ^ (r.den ^ 2 + r.den) / 2 / 2 ^ n
    have e : (1 : ℝ) / 2 ^ (r.den ^ 2 + r.den) / 2 / 2 ^ n
        = 1 / 2 ^ (r.den ^ 2 + r.den + (n + 1)) := by
      first
        | ring
        | rw [div_div, div_div, ← pow_succ', ← pow_add]
    rw [e]
    apply hs_one_div_le
    have : (n + r.den + 1) ^ 2
        = r.den ^ 2 + r.den + (n + 1) + (n * n + 2 * n * r.den + n + r.den) := by ring
    omega
  have hA : ((∑ i ∈ Finset.range r.den, 2 ^ (r.den ^ 2 - (i + 1) ^ 2) : ℕ) : ℝ)
      = 2 ^ (r.den ^ 2) * hsPart r.den := by
    push_cast
    rw [hsPart, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : (i + 1) ^ 2 ≤ r.den ^ 2 := Nat.pow_le_pow_left (Finset.mem_range.mp hi) 2
    have hne' : (2 : ℝ) ^ ((i + 1) ^ 2) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (r.den ^ 2) = 2 ^ (r.den ^ 2 - (i + 1) ^ 2) * 2 ^ ((i + 1) ^ 2) := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [h2, mul_assoc, mul_one_div_cancel hne', mul_one]
  obtain ⟨A, hA'⟩ : ∃ A : ℕ, (A : ℝ) = 2 ^ (r.den ^ 2) * hsPart r.den := ⟨_, hA⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℤ, Z = 2 ^ (r.den ^ 2) * r.num - (r.den : ℤ) * (A : ℤ) :=
    ⟨_, rfl⟩
  have hZ : (Z : ℝ) = (r.den : ℝ) * (2 ^ (r.den ^ 2) * (xi - hsPart r.den)) := by
    rw [hZdef]
    push_cast
    linear_combination (-(2 : ℝ) ^ (r.den ^ 2)) * hxi - (r.den : ℝ) * hA'
  have hne2 : (2 : ℝ) ^ (r.den ^ 2) ≠ 0 := by positivity
  have h1 : (2 : ℝ) ^ (r.den ^ 2) * (xi - hsPart r.den) ≤ 1 / 2 ^ r.den := by
    calc (2 : ℝ) ^ (r.den ^ 2) * (xi - hsPart r.den)
        ≤ 2 ^ (r.den ^ 2) * (1 / 2 ^ (r.den ^ 2 + r.den)) :=
          mul_le_mul_of_nonneg_left hτle (by positivity)
      _ = 1 / 2 ^ r.den := by
          first
            | rw [pow_add (2 : ℝ) (r.den ^ 2) r.den, mul_one_div, div_mul_eq_div_div,
                div_self hne2]
            | (rw [pow_add (2 : ℝ) (r.den ^ 2) r.den]; field_simp)
  have h2D : (0 : ℝ) < 2 ^ r.den := by positivity
  have hZpos : (0 : ℝ) < Z := by
    rw [hZ]
    exact mul_pos hden (mul_pos (by positivity) hτpos)
  have hZlt : (Z : ℝ) < 1 := by
    rw [hZ]
    calc (r.den : ℝ) * (2 ^ (r.den ^ 2) * (xi - hsPart r.den))
        ≤ (r.den : ℝ) * (1 / 2 ^ r.den) := mul_le_mul_of_nonneg_left h1 hden.le
      _ < 1 := by
          rw [mul_one_div, div_lt_one h2D]
          exact_mod_cast hs_lt_two_pow r.den
  have a1 : (0 : ℤ) < Z := by exact_mod_cast hZpos
  have a2 : Z < 1 := by exact_mod_cast hZlt
  omega

theorem main : Hypothesis → Result := by
  intro h
  have hsum : HasSum (fun n => ((hsDig n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1))
      (Int.fract xi) := by
    rw [Int.fract_eq_self.mpr ⟨hs_xi_nonneg, hs_xi_lt_one⟩]
    exact hs_term_hasSum
  rcases h 2 le_rfl xi ⟨hsDig, hs_dig_rt, hsum⟩ with ⟨q, hq⟩ | ht
  · exact absurd hq (hs_xi_irrational q)
  · exact ht
