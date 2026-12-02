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
/-- `triExp k = (k+1)(k+2)/2`, the `(k+1)`-st triangular number `1, 3, 6, 10, ...`. -/
def triExp (k : ℕ) : ℕ := (k + 1) * (k + 2) / 2

/-- The base-`b` number `0.1010010001000010...`: its digit `1`s sit exactly at the
triangular positions, i.e. `∑_{k ≥ 0} b^{-(k+1)(k+2)/2}`. -/
def triangularSum (b : ℕ) : ℝ := ∑' k : ℕ, (1 / (b : ℝ)) ^ triExp k

/-- For every base `b ≥ 2`, the triangular-digit number is transcendental. -/
def Result : Prop := ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (triangularSum b)

-- @@ Proof
/-! ### Triangular arithmetic -/

theorem triExp_zero : triExp 0 = 1 := by
  first
  | rfl
  | decide
  | norm_num [triExp]

theorem triExp_succ (k : ℕ) : triExp (k + 1) = triExp k + (k + 2) := by
  have h : (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
  show (k + 1 + 1) * (k + 1 + 2) / 2 = (k + 1) * (k + 2) / 2 + (k + 2)
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem triExp_strictMono : StrictMono triExp :=
  strictMono_nat_of_lt_succ (fun n => by rw [triExp_succ]; omega)

theorem triExp_ge2 (k : ℕ) : 2 * k + 1 ≤ triExp k := by
  induction k with
  | zero => simp [triExp_zero]
  | succ n ih => rw [triExp_succ]; omega

theorem triExp_gap (n j : ℕ) : triExp n + (n + 1) + j ≤ triExp (n + 1 + j) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero]
    rw [triExp_succ]; omega
  | succ j ih =>
    have e : n + 1 + (j + 1) = (n + 1 + j) + 1 := by omega
    rw [e, triExp_succ]; omega

/-! ### Small power lemmas -/

theorem pow_anti {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {m n : ℕ} (h : m ≤ n) :
    r ^ n ≤ r ^ m := by
  first
  | exact pow_le_pow_of_le_one h0 h1 h
  | (obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
     rw [pow_add]
     exact mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀ h0 h1))

theorem pow_mono_base {a c : ℝ} (h0 : 0 ≤ a) (h : a ≤ c) (n : ℕ) : a ^ n ≤ c ^ n := by
  first
  | exact pow_le_pow_left h0 h n
  | exact pow_le_pow_left₀ h0 h n

theorem bpow_mul_rpow {r B : ℝ} (h : r * B = 1) {N m : ℕ} (hm : N ≤ m) :
    B ^ N * r ^ m = r ^ (m - N) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, mul_comm B r, h,
    one_pow, one_mul]

theorem bpow_mul_rpow' {r B : ℝ} (h : r * B = 1) {N m : ℕ} (hm : m ≤ N) :
    B ^ N * r ^ m = B ^ (N - m) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm (B ^ m) (B ^ t), mul_assoc, ← mul_pow,
    mul_comm B r, h, one_pow, mul_one]

theorem summable_tri (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun k => r ^ triExp k) :=
  Summable.of_nonneg_of_le (fun k => pow_nonneg h0 _)
    (fun k => pow_anti h0 h1.le (by have := triExp_ge2 k; omega))
    (summable_geometric_of_lt_one h0 h1)

theorem tri_lt_one (r : ℝ) (h0 : 0 ≤ r) (h2 : r ≤ 1 / 2) : ∑' k, r ^ triExp k < 1 := by
  have h1 : r < 1 := by linarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hgeo : HasSum (fun k => r * (r ^ 2) ^ k) (r * (1 - r ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).mul_left r
  have hle : ∀ k, r ^ triExp k ≤ r * (r ^ 2) ^ k := by
    intro k
    rw [← pow_mul, ← pow_succ']
    exact pow_anti h0 h1.le (triExp_ge2 k)
  have hs := hasSum_le hle (summable_tri r h0 h1).hasSum hgeo
  have h3 : r * (1 - r ^ 2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by nlinarith)]
    nlinarith
  linarith

/-! ### Irrationality -/

theorem not_rat_of_approx (x : ℝ) (b : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ z : ℤ,
      0 < (b : ℝ) ^ N * x - z ∧ (b : ℝ) ^ N * x - z < ε) :
    ¬ ∃ q : ℚ, x = (q : ℝ) := by
  rintro ⟨q, rfl⟩
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hd : (q.den : ℝ) ≠ 0 := ne_of_gt hden
  have hq : (q : ℝ) * q.den = q.num := by
    first
    | exact_mod_cast Rat.mul_den_eq_num q
    | (rw [Rat.cast_def]; field_simp)
  obtain ⟨N, z, h1, h2⟩ := h (1 / q.den) (one_div_pos.2 hden)
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = q.num * (b : ℤ) ^ N - q.den * z := ⟨_, rfl⟩
  have hwR : (w : ℝ) = q.den * ((b : ℝ) ^ N * q - z) := by
    rw [hw]; push_cast
    linear_combination (-(b : ℝ) ^ N) * hq
  have hw0 : (0 : ℝ) < w := by rw [hwR]; exact mul_pos hden h1
  have hw1 : (w : ℝ) < 1 := by
    rw [hwR]
    calc (q.den : ℝ) * ((b : ℝ) ^ N * q - z) < q.den * (1 / q.den) :=
          mul_lt_mul_of_pos_left h2 hden
      _ = 1 := mul_one_div_cancel hd
  have a1 : (0 : ℤ) < w := by exact_mod_cast hw0
  have a2 : w < 1 := by exact_mod_cast hw1
  omega

theorem approx (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ z : ℤ, 0 < (b : ℝ) ^ N * triangularSum b - z ∧
      (b : ℝ) ^ N * triangularSum b - z < ε := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbne : (b : ℝ) ≠ 0 := ne_of_gt (by linarith)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (b : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact one_div_pos.2 (by linarith)
  have hr2 : r ≤ 1 / 2 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hbR
  have hr1 : r < 1 := by linarith
  have hrb : r * (b : ℝ) = 1 := by rw [hr]; exact one_div_mul_cancel hbne
  have hx : triangularSum b = ∑' k, r ^ triExp k := by rw [hr]; rfl
  have hs : Summable (fun k => r ^ triExp k) := summable_tri r hr0.le hr1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) hr1
  have hsplit : ∑' k, r ^ triExp k =
      (∑ i ∈ Finset.range (n + 1), r ^ triExp i) + ∑' i, r ^ triExp (i + (n + 1)) := by
    first
    | exact (sum_add_tsum_nat_add (n + 1) hs).symm
    | exact (hs.sum_add_tsum_nat_add (n + 1)).symm
    | (have h := ((hasSum_nat_add_iff' (n + 1)).2 hs.hasSum).tsum_eq; linarith)
  have hhead : (b : ℝ) ^ triExp n * (∑ i ∈ Finset.range (n + 1), r ^ triExp i)
      = ((∑ i ∈ Finset.range (n + 1), b ^ (triExp n - triExp i) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
    exact bpow_mul_rpow' hrb (triExp_strictMono.monotone hi')
  have htail : (b : ℝ) ^ triExp n * ∑' i, r ^ triExp (i + (n + 1))
      = ∑' i, r ^ (triExp (i + (n + 1)) - triExp n) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun i => bpow_mul_rpow hrb (triExp_strictMono.monotone (by omega)))
  have hgle : ∀ i, r ^ (triExp (i + (n + 1)) - triExp n) ≤ r ^ (n + 1) * (1 / 2 : ℝ) ^ i := by
    intro i
    have h1 : n + 1 + i ≤ triExp (i + (n + 1)) - triExp n := by
      have := triExp_gap n i
      rw [show i + (n + 1) = n + 1 + i by omega]
      omega
    calc r ^ (triExp (i + (n + 1)) - triExp n) ≤ r ^ (n + 1 + i) := pow_anti hr0.le hr1.le h1
      _ = r ^ (n + 1) * r ^ i := pow_add _ _ _
      _ ≤ r ^ (n + 1) * (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left (pow_mono_base hr0.le hr2 i) (pow_pos hr0 _).le
  have hgeo : HasSum (fun i => r ^ (n + 1) * (1 / 2 : ℝ) ^ i) (r ^ (n + 1) * 2) :=
    hasSum_geometric_two.mul_left _
  have hgs : Summable (fun i => r ^ (triExp (i + (n + 1)) - triExp n)) :=
    Summable.of_nonneg_of_le (fun i => (pow_pos hr0 _).le) hgle hgeo.summable
  have hT1 : ∑' i, r ^ (triExp (i + (n + 1)) - triExp n) ≤ r ^ (n + 1) * 2 :=
    hasSum_le hgle hgs.hasSum hgeo
  have hT0 : 0 < ∑' i, r ^ (triExp (i + (n + 1)) - triExp n) :=
    lt_of_lt_of_le (pow_pos hr0 _) (le_hasSum hgs.hasSum 0 (fun j _ => (pow_pos hr0 _).le))
  have key : (b : ℝ) ^ triExp n * triangularSum b
      - (((∑ i ∈ Finset.range (n + 1), b ^ (triExp n - triExp i) : ℕ) : ℤ) : ℝ)
      = ∑' i, r ^ (triExp (i + (n + 1)) - triExp n) := by
    rw [hx, hsplit, mul_add, hhead, htail]
    push_cast
    ring
  refine ⟨triExp n, ((∑ i ∈ Finset.range (n + 1), b ^ (triExp n - triExp i) : ℕ) : ℤ), ?_, ?_⟩
  · rw [key]; exact hT0
  · rw [key]
    have hpn : r ^ (n + 1) ≤ r ^ n := pow_anti hr0.le hr1.le (Nat.le_succ n)
    linarith

theorem triangularSum_not_rat (b : ℕ) (hb : 2 ≤ b) :
    ¬ ∃ q : ℚ, triangularSum b = (q : ℝ) :=
  not_rat_of_approx _ b (approx b hb)

/-! ### The real-time machine -/

abbrev Gam : Bool → Type := fun _ => Unit

structure AState where
  dir : Bool
  bit : Bool
  p : ℕ
  q : ℕ

def astep : AState → AState
  | ⟨d, _, 0, q⟩ => ⟨!d, true, q + 1, 0⟩
  | ⟨d, _, p + 1, q⟩ => ⟨d, false, p, q + 1⟩

theorem astep_succ (d bt : Bool) (p q : ℕ) :
    astep ⟨d, bt, p + 1, q⟩ = ⟨d, false, p, q + 1⟩ := rfl

def popUpd (v : Bool × Bool) (o : Option Unit) : Bool × Bool :=
  cond o.isSome (v.1, false) (!v.1, true)

def mach : Unit → Turing.TM2.Stmt Gam Unit (Bool × Bool) := fun _ =>
  Turing.TM2.Stmt.branch (fun v => v.1)
    (Turing.TM2.Stmt.push false (fun _ => ())
      (Turing.TM2.Stmt.pop true popUpd (Turing.TM2.Stmt.goto (fun _ => ()))))
    (Turing.TM2.Stmt.push true (fun _ => ())
      (Turing.TM2.Stmt.pop false popUpd (Turing.TM2.Stmt.goto (fun _ => ()))))

def cfgOf (s : AState) : Turing.TM2.Cfg Gam Unit (Bool × Bool) :=
  ⟨some (), (s.dir, s.bit),
    fun k => if k = s.dir then List.replicate s.p () else List.replicate s.q ()⟩

theorem cfg_eq {v : Bool × Bool} {S S' : ∀ k : Bool, List (Gam k)} (h : ∀ k, S k = S' k) :
    (⟨some (), v, S⟩ : Turing.TM2.Cfg Gam Unit (Bool × Bool)) = ⟨some (), v, S'⟩ := by
  rw [funext h]

theorem step_cfgOf (s : AState) :
    Turing.TM2.step mach (cfgOf s) = some (cfgOf (astep s)) := by
  obtain ⟨d, bt, p, q⟩ := s
  cases d <;> cases p <;>
    (apply congrArg some; apply cfg_eq; intro k; cases k <;> rfl)

def st (n : ℕ) : AState := astep^[n] ⟨false, false, 0, 0⟩

theorem st_succ (n : ℕ) : st (n + 1) = astep (st n) :=
  Function.iterate_succ_apply' astep n _

theorem st_phase (t : ℕ) : ∃ k : ℕ, ∃ d : Bool,
    (t + 1 = triExp k ∧ st (t + 1) = ⟨d, true, k + 1, 0⟩) ∨
    (∃ i, i ≤ k ∧ t + 1 = triExp k + i + 1 ∧ st (t + 1) = ⟨d, false, k - i, i + 1⟩) := by
  induction t with
  | zero => exact ⟨0, true, Or.inl ⟨by rw [triExp_zero], rfl⟩⟩
  | succ t ih =>
    obtain ⟨k, d, h⟩ := ih
    rw [st_succ]
    rcases h with ⟨ht, hs⟩ | ⟨i, hi, ht, hs⟩
    · refine ⟨k, d, Or.inr ⟨0, Nat.zero_le _, by omega, ?_⟩⟩
      rw [hs]; rfl
    · rcases Nat.lt_or_ge i k with hik | hik
      · refine ⟨k, d, Or.inr ⟨i + 1, by omega, by omega, ?_⟩⟩
        obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
        rw [hs, hm, astep_succ, show k - (i + 1) = m by omega]
      · have hik' : i = k := le_antisymm hi hik
        have hs' : st (t + 1) = ⟨d, false, 0, k + 1⟩ := by
          rw [hs, hik', Nat.sub_self]
        refine ⟨k + 1, !d, Or.inl ⟨by rw [triExp_succ]; omega, ?_⟩⟩
        rw [hs']; rfl

theorem st_bit (t : ℕ) : (st (t + 1)).bit = true ↔ ∃ k, t + 1 = triExp k := by
  obtain ⟨k, d, h⟩ := st_phase t
  rcases h with ⟨ht, hs⟩ | ⟨i, hi, ht, hs⟩
  · rw [hs]; exact ⟨fun _ => ⟨k, ht⟩, fun _ => rfl⟩
  · rw [hs]
    constructor
    · intro h
      first
      | exact absurd h Bool.false_ne_true
      | cases h
      | simp at h
    · rintro ⟨k', hk'⟩
      exfalso
      rcases Nat.lt_or_ge k' (k + 1) with h1 | h1
      · have := triExp_strictMono.monotone (Nat.lt_succ_iff.mp h1)
        omega
      · have := triExp_strictMono.monotone h1
        rw [triExp_succ] at this
        omega

def outFn (b : ℕ) (hb1 : 1 < b) (v : Bool × Bool) : Fin b :=
  if v.2 then ⟨1, hb1⟩ else ⟨0, by omega⟩

def digit (b : ℕ) (hb1 : 1 < b) (n : ℕ) : Fin b := outFn b hb1 (cfgOf (st (n + 1))).var

theorem digit_val (b : ℕ) (hb1 : 1 < b) (n : ℕ) :
    ((digit b hb1 n : ℕ) : ℝ) = if (st (n + 1)).bit then 1 else 0 := by
  unfold digit outFn cfgOf
  cases (st (n + 1)).bit <;> simp

theorem init_eq : cfgOf (st 0) =
    (⟨some (), (false, false), fun _ => []⟩ : Turing.TM2.Cfg Gam Unit (Bool × Bool)) := by
  apply cfg_eq
  intro k
  cases k <;> rfl

theorem step_st (n : ℕ) :
    Turing.TM2.step mach (cfgOf (st n)) = some (cfgOf (st (n + 1))) := by
  rw [st_succ]; exact step_cfgOf _

theorem hasSum_fract (b : ℕ) (hb : 2 ≤ b) (hb1 : 1 < b) :
    HasSum (fun n => ((digit b hb1 n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1))
      (Int.fract (triangularSum b)) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hr0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have hr2 : 1 / (b : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hbR
  have hr1 : 1 / (b : ℝ) < 1 := by linarith
  have hx0 : 0 ≤ triangularSum b := tsum_nonneg (fun k => pow_nonneg hr0 _)
  have hx1 : triangularSum b < 1 := tri_lt_one _ hr0 hr2
  rw [Int.fract_eq_self.2 ⟨hx0, hx1⟩]
  have hinj : Function.Injective (fun k => triExp k - 1) := by
    intro a c h
    have h' : triExp a - 1 = triExp c - 1 := h
    have ha := triExp_ge2 a
    have hc := triExp_ge2 c
    apply triExp_strictMono.injective
    omega
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro n hn
    have hbit : (st (n + 1)).bit = false := by
      cases hb' : (st (n + 1)).bit with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨k, hk⟩ := (st_bit n).1 hb'
        exact hn ⟨k, by show triExp k - 1 = n; omega⟩
    show ((digit b hb1 n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) = 0
    rw [digit_val, hbit]
    simp
  · have hx : HasSum (fun k => (1 / (b : ℝ)) ^ triExp k) (triangularSum b) :=
      (summable_tri _ hr0 hr1).hasSum
    convert hx using 1
    funext k
    have hk1 : 1 ≤ triExp k := by have := triExp_ge2 k; omega
    have hbk : (st (triExp k)).bit = true := by
      have := (st_bit (triExp k - 1)).2 ⟨k, by omega⟩
      rwa [Nat.sub_add_cancel hk1] at this
    show ((digit b hb1 (triExp k - 1) : ℕ) : ℝ) / (b : ℝ) ^ (triExp k - 1 + 1)
      = (1 / (b : ℝ)) ^ triExp k
    rw [digit_val, Nat.sub_add_cancel hk1, hbk]
    simp

theorem rtc_triangular (b : ℕ) (hb : 2 ≤ b) : RealTimeComputableReal b (triangularSum b) := by
  have hb1 : 1 < b := by omega
  unfold RealTimeComputableReal
  refine ⟨digit b hb1, ?_, hasSum_fract b hb hb1⟩
  unfold RealTimeComputableSeq
  exact ⟨Bool, inferInstance, inferInstance, Gam, fun _ => (inferInstance : Fintype Unit),
    Unit, inferInstance, Bool × Bool, inferInstance, mach, (), (false, false), outFn b hb1,
    fun n => cfgOf (st n), init_eq, fun n => ⟨step_st n, rfl⟩⟩

theorem main : Hypothesis → Result := by
  intro H b hb
  rcases H b hb (triangularSum b) (rtc_triangular b hb) with hq | ht
  · exact absurd hq (triangularSum_not_rat b hb)
  · exact ht
