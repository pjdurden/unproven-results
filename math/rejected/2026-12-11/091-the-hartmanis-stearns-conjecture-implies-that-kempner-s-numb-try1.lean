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
def Result : Prop := Transcendental ℚ (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k))

-- @@ Proof
abbrev KΓ : Bool → Type := fun _ => Unit

def kStep : Bool × ℕ × ℕ → Bool × ℕ × ℕ
  | (x, 0, b) => (!x, b + 1, 0)
  | (x, a + 1, b) => (x, a, b + 2)

def kPop : Bool × ℕ × ℕ → Bool
  | (_, 0, _) => false
  | (_, _ + 1, _) => true

def kStk (x : Bool) (a b : ℕ) : ∀ k : Bool, List (KΓ k) :=
  fun k => if k = x then List.replicate a () else List.replicate b ()

def kM : Option Bool → Turing.TM2.Stmt KΓ (Option Bool) Bool
  | none => Turing.TM2.Stmt.load (fun _ => false) (Turing.TM2.Stmt.goto fun _ => some true)
  | some x => Turing.TM2.Stmt.pop x (fun _ o => o.isSome)
      (Turing.TM2.Stmt.branch id
        (Turing.TM2.Stmt.push (!x) (fun _ => ())
          (Turing.TM2.Stmt.push (!x) (fun _ => ()) (Turing.TM2.Stmt.goto fun _ => some x)))
        (Turing.TM2.Stmt.push (!x) (fun _ => ()) (Turing.TM2.Stmt.goto fun _ => some (!x))))

def kCfg (s : Bool × ℕ × ℕ) (v : Bool) : Turing.TM2.Cfg KΓ (Option Bool) Bool :=
  ⟨some (some s.1), v, kStk s.1 s.2.1 s.2.2⟩

theorem kcfg_ext {l : Option (Option Bool)} {v : Bool} {S1 S2 : ∀ k : Bool, List (KΓ k)}
    (h : ∀ k, S1 k = S2 k) :
    (⟨l, v, S1⟩ : Turing.TM2.Cfg KΓ (Option Bool) Bool) = ⟨l, v, S2⟩ := by
  rw [funext h]

theorem kStep_spec (s : Bool × ℕ × ℕ) (v : Bool) :
    Turing.TM2.step kM (kCfg s v) = some (kCfg (kStep s) (kPop s)) := by
  obtain ⟨x, a, b⟩ := s
  cases x <;> cases a <;> exact congrArg some (kcfg_ext (fun k => by cases k <;> rfl))

def kSt (n : ℕ) : Bool × ℕ × ℕ := kStep^[n] (true, 0, 0)

def kDig : ℕ → Bool
  | 0 => false
  | n + 1 => kPop (kSt n)

def kRun : ℕ → Turing.TM2.Cfg KΓ (Option Bool) Bool
  | 0 => ⟨some none, false, fun _ => []⟩
  | n + 1 => kCfg (kSt n) (kDig n)

def kOut : Bool → Fin 2 := fun v => if v then 0 else 1

def kD (n : ℕ) : Fin 2 := kOut (kDig n)

theorem kRun_step (n : ℕ) : Turing.TM2.step kM (kRun n) = some (kRun (n + 1)) := by
  cases n with
  | zero => exact congrArg some (kcfg_ext (fun k => by cases k <;> rfl))
  | succ m =>
    have h1 : kSt (m + 1) = kStep (kSt m) := by
      show kStep^[m + 1] (true, 0, 0) = kStep (kStep^[m] (true, 0, 0))
      rw [Function.iterate_succ_apply']
    show Turing.TM2.step kM (kCfg (kSt m) (kDig m)) = some (kCfg (kSt (m + 1)) (kPop (kSt m)))
    rw [kStep_spec, h1]

theorem kD_rt : RealTimeComputableSeq 2 kD :=
  ⟨Bool, inferInstance, inferInstance, KΓ, fun _ => inferInstance, Option Bool, inferInstance,
    Bool, inferInstance, kM, none, false, kOut, kRun, rfl, fun n => ⟨kRun_step n, rfl⟩⟩

theorem kStep_iter (x : Bool) (a : ℕ) :
    ∀ t, t ≤ a → kStep^[t] (x, a, 0) = (x, a - t, 2 * t) := by
  intro t
  induction t with
  | zero => intro _; first | rfl | simp
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨r, hr⟩ : ∃ r, a - t = r + 1 := ⟨a - t - 1, by omega⟩
    rw [hr]
    show (x, r, 2 * t + 2) = (x, a - (t + 1), 2 * (t + 1))
    rw [show a - (t + 1) = r by omega, show 2 * (t + 1) = 2 * t + 2 by ring]

theorem kStep_phase (x : Bool) (a : ℕ) : kStep^[a + 1] (x, a, 0) = (!x, 2 * a + 1, 0) := by
  rw [Function.iterate_succ_apply', kStep_iter x a a le_rfl, Nat.sub_self]
  all_goals rfl

theorem kpow_arith (j : ℕ) : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 ∧
    2 ^ (j + 1) - 1 = (2 ^ j - 1 + 1) + (2 ^ j - 1) ∧
    2 ^ (j + 1) - 1 = (2 ^ j - 1 + (2 ^ j - 1)) + 1 := by
  have hp : 0 < 2 ^ j := by positivity
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [h2]
  omega

theorem kSt_pow (j : ℕ) : ∃ x, kSt (2 ^ j - 1) = (x, 2 ^ j - 1, 0) := by
  induction j with
  | zero => exact ⟨true, by first | rfl | simp [kSt]⟩
  | succ j ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨!x, ?_⟩
    obtain ⟨e2, e1, _⟩ := kpow_arith j
    have key : kStep^[2 ^ (j + 1) - 1] (true, 0, 0) = (!x, 2 * (2 ^ j - 1) + 1, 0) := by
      rw [e1, Function.iterate_add_apply]
      have this : kStep^[2 ^ j - 1] (true, 0, 0) = (x, 2 ^ j - 1, 0) := hx
      rw [this, kStep_phase]
    show kStep^[2 ^ (j + 1) - 1] (true, 0, 0) = (!x, 2 ^ (j + 1) - 1, 0)
    rw [key, e2]

theorem kDig_pow (j : ℕ) : kDig (2 ^ j - 1) = false := by
  cases j with
  | zero => first | rfl | simp [kDig]
  | succ j =>
    obtain ⟨x, hx⟩ := kSt_pow j
    obtain ⟨_, _, e⟩ := kpow_arith j
    rw [e]
    show kPop (kSt ((2 ^ j - 1) + (2 ^ j - 1))) = false
    have this : kSt ((2 ^ j - 1) + (2 ^ j - 1)) = (x, 0, 2 * (2 ^ j - 1)) := by
      show kStep^[(2 ^ j - 1) + (2 ^ j - 1)] (true, 0, 0) = _
      rw [Function.iterate_add_apply]
      have hx' : kStep^[2 ^ j - 1] (true, 0, 0) = (x, 2 ^ j - 1, 0) := hx
      rw [hx', kStep_iter x _ _ le_rfl, Nat.sub_self]
    exact (congrArg kPop this).trans rfl

theorem exists_phase (m : ℕ) : ∃ j, 2 ^ j ≤ m + 1 ∧ m + 1 < 2 ^ (j + 1) := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
    obtain ⟨j, h1, h2⟩ := ih
    have hp : 0 < 2 ^ j := by positivity
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have e' : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
    by_cases h : m + 1 + 1 < 2 ^ (j + 1)
    · exact ⟨j, by omega, h⟩
    · exact ⟨j + 1, by omega, by omega⟩

theorem kDig_false (n : ℕ) (h : kDig n = false) : ∃ j, n = 2 ^ j - 1 := by
  cases n with
  | zero => exact ⟨0, by norm_num⟩
  | succ m =>
    obtain ⟨j, hj1, hj2⟩ := exists_phase m
    obtain ⟨x, hx⟩ := kSt_pow j
    have hp : 0 < 2 ^ j := by positivity
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    obtain ⟨t, hm⟩ : ∃ t, m = t + (2 ^ j - 1) := ⟨m - (2 ^ j - 1), by omega⟩
    have htle : t ≤ 2 ^ j - 1 := by omega
    have hst : kSt m = (x, 2 ^ j - 1 - t, 2 * t) := by
      rw [hm]
      show kStep^[t + (2 ^ j - 1)] (true, 0, 0) = _
      rw [Function.iterate_add_apply]
      have hx' : kStep^[2 ^ j - 1] (true, 0, 0) = (x, 2 ^ j - 1, 0) := hx
      rw [hx', kStep_iter x _ _ htle]
    have h' : kPop (kSt m) = false := h
    rw [hst] at h'
    have h0 : 2 ^ j - 1 - t = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ : ∃ r, 2 ^ j - 1 - t = r + 1 := ⟨2 ^ j - 1 - t - 1, by omega⟩
      rw [hr] at h'
      exact absurd h' (by simp [kPop])
    exact ⟨j + 1, by omega⟩

theorem two_pow_gt (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem add_le_two_pow_mul (M n : ℕ) (hM : 0 < M) : M + n ≤ 2 ^ n * M := by
  have h1 := two_pow_gt n
  have h2 : (n + 1) * M ≤ 2 ^ n * M := Nat.mul_le_mul h1 (le_refl M)
  have h3 : n * 1 ≤ n * M := Nat.mul_le_mul (le_refl n) (by omega)
  nlinarith

theorem half_pow_anti {m n : ℕ} (h : m ≤ n) : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; nlinarith
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  nlinarith [h1 k, h2]

theorem kSummable : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (2 ^ k)) :=
  Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => half_pow_anti (by have := two_pow_gt k; omega)) summable_geometric_two

theorem kD_hasSum : HasSum (fun n => ((kD n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1))
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k)) := by
  have hinj : Function.Injective (fun j : ℕ => 2 ^ j - 1) := by
    intro i j hij
    have hij' : 2 ^ i - 1 = 2 ^ j - 1 := hij
    have hi : 0 < 2 ^ i := by positivity
    have hj : 0 < 2 ^ j := by positivity
    have this : 2 ^ i = 2 ^ j := by omega
    exact Nat.pow_right_injective (le_refl 2) this
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    cases hd : kDig n with
    | true =>
      show ((kOut (kDig n) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1) = 0
      rw [hd]
      simp [kOut]
    | false =>
      obtain ⟨j, hj⟩ := kDig_false n hd
      exact (hn (Set.mem_range.mpr ⟨j, hj.symm⟩)).elim
  · have hfun : ((fun n => ((kD n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1)) ∘ fun j : ℕ => 2 ^ j - 1)
        = fun k : ℕ => (1 / 2 : ℝ) ^ (2 ^ k) := by
      funext j
      have hp : 0 < 2 ^ j := by positivity
      have e : 2 ^ j - 1 + 1 = 2 ^ j := by omega
      show ((kOut (kDig (2 ^ j - 1)) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (2 ^ j - 1 + 1)
        = (1 / 2 : ℝ) ^ (2 ^ j)
      rw [kDig_pow, e, one_div_pow]
      simp [kOut]
    exact (congrArg (fun f : ℕ → ℝ => HasSum f (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k))) hfun).mpr
      kSummable.hasSum

theorem k_lt_one : (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k)) < 1 := by
  have hg : HasSum (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ((1 / 2) * 2) :=
    hasSum_geometric_two.mul_left (1 / 2)
  have hle : ∀ k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k) ≤ (1 / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [← pow_succ']
    exact half_pow_anti (two_pow_gt k)
  have hi : (1 / 2 : ℝ) ^ (2 ^ 2) < (1 / 2) * (1 / 2 : ℝ) ^ 2 := by norm_num
  have hlt := hasSum_lt (Pi.le_def.mpr hle) hi kSummable.hasSum hg
  linarith

theorem k_rtc : RealTimeComputableReal 2 (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k)) := by
  refine ⟨kD, kD_rt, ?_⟩
  rw [Int.fract_eq_self.mpr ⟨tsum_nonneg (fun k => by positivity), k_lt_one⟩]
  exact kD_hasSum

theorem irr_core (κ : ℝ) (hκ : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (2 ^ k)) κ) (P : ℤ) (D : ℕ)
    (hD : 0 < D) (h : κ * (D : ℝ) = (P : ℝ)) : False := by
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 * D := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ J := ⟨_, rfl⟩
  have hNat : 2 * D < 2 ^ E := by
    have t1 := two_pow_gt J
    have t2 := two_pow_gt E
    rw [← hE] at t1
    omega
  obtain ⟨A, hAeq⟩ : ∃ A, A = ∑ i ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (2 ^ i) := ⟨_, rfl⟩
  have hR : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (2 ^ (n + (J + 1)))) (κ - A) := by
    rw [hAeq]
    exact (hasSum_nat_add_iff' (J + 1)).mpr hκ
  have hA : (2 : ℝ) ^ E * A = ((∑ i ∈ Finset.range (J + 1), 2 ^ (E - 2 ^ i) : ℕ) : ℝ) := by
    rw [hAeq, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ J := by have := Finset.mem_range.mp hi; omega
    have hle : 2 ^ i ≤ E := by rw [hE]; exact Nat.pow_le_pow_right (by norm_num) hi'
    rw [show (2 : ℝ) ^ E = 2 ^ (E - 2 ^ i) * 2 ^ (2 ^ i) by
        rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc, ← mul_pow]
    norm_num
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ) ^ E * A = (N : ℝ) := ⟨_, hA⟩
  have hR0 : 0 < κ - A :=
    lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _)
      (le_hasSum hR 0 (fun j _ => pow_nonneg (by norm_num) _))
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (2 ^ (J + 1)) * (1 / 2 : ℝ) ^ n)
      ((1 / 2 : ℝ) ^ (2 ^ (J + 1)) * 2) := hasSum_geometric_two.mul_left _
  have hterm : ∀ n : ℕ, (1 / 2 : ℝ) ^ (2 ^ (n + (J + 1)))
      ≤ (1 / 2 : ℝ) ^ (2 ^ (J + 1)) * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [← pow_add]
    exact half_pow_anti (by
      rw [pow_add 2 n (J + 1)]
      exact add_le_two_pow_mul _ n (by positivity))
  have hRle : κ - A ≤ (1 / 2 : ℝ) ^ (2 ^ (J + 1)) * 2 := hasSum_le hterm hR hg
  have hpow : (1 / 2 : ℝ) ^ (2 ^ (J + 1)) = 1 / ((2 : ℝ) ^ E * 2 ^ E) := by
    have e : 2 ^ (J + 1) = E + E := by rw [pow_succ, hE]; ring
    rw [e, one_div_pow, pow_add]
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hcast : (2 : ℝ) * D < (2 : ℝ) ^ E := by exact_mod_cast hNat
  have hZpos : 0 < (D : ℝ) * 2 ^ E * (κ - A) := mul_pos (mul_pos hDr (by positivity)) hR0
  have hZlt : (D : ℝ) * 2 ^ E * (κ - A) < 1 := by
    have h1 : (D : ℝ) * 2 ^ E * (κ - A) ≤ (D : ℝ) * 2 ^ E * ((1 / 2 : ℝ) ^ (2 ^ (J + 1)) * 2) :=
      mul_le_mul_of_nonneg_left hRle (by positivity)
    have h2 : (D : ℝ) * 2 ^ E * ((1 / 2 : ℝ) ^ (2 ^ (J + 1)) * 2) = 2 * D / 2 ^ E := by
      rw [hpow]
      have hy : (2 : ℝ) ^ E ≠ 0 := by positivity
      first | (field_simp; ring) | field_simp
    have h3 : 2 * (D : ℝ) / 2 ^ E < 1 := by
      rw [div_lt_one (by positivity)]
      exact hcast
    linarith
  have hZ : (D : ℝ) * 2 ^ E * (κ - A) = (((2 : ℤ) ^ E * P - (D : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
    push_cast
    linear_combination (2 : ℝ) ^ E * h - (D : ℝ) * hN
  have hm1 : (0 : ℝ) < (((2 : ℤ) ^ E * P - (D : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
    rw [← hZ]; exact hZpos
  have hm2 : (((2 : ℤ) ^ E * P - (D : ℤ) * (N : ℤ) : ℤ) : ℝ) < 1 := by
    rw [← hZ]; exact hZlt
  generalize ((2 : ℤ) ^ E * P - (D : ℤ) * (N : ℤ) : ℤ) = m at hm1 hm2
  have i1 : (0 : ℤ) < m := by exact_mod_cast hm1
  have i2 : m < (1 : ℤ) := by exact_mod_cast hm2
  omega

theorem k_irrational : ¬ ∃ q : ℚ, (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k)) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  refine irr_core _ kSummable.hasSum q.num q.den (Nat.pos_of_ne_zero q.den_nz) ?_
  rw [hq]
  first
    | exact_mod_cast Rat.mul_den_eq_num q
    | (rw [Rat.cast_def]; field_simp)

theorem main : Hypothesis → Result := by
  intro hyp
  have H := hyp 2 le_rfl _ k_rtc
  rcases H with h | h
  · exact absurd h k_irrational
  · exact h
