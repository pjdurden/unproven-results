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
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2))

-- @@ Proof
abbrev Stk : Bool → Type := fun _ => Unit

def mach : Bool → Turing.TM2.Stmt Stk Bool Bool := fun dir =>
  Turing.TM2.Stmt.peek dir (fun _ o => o.isNone)
    (Turing.TM2.Stmt.branch id
      (Turing.TM2.Stmt.push (!dir) (fun _ => ())
        (Turing.TM2.Stmt.goto (fun _ => !dir)))
      (Turing.TM2.Stmt.pop dir (fun v _ => v)
        (Turing.TM2.Stmt.push (!dir) (fun _ => ())
          (Turing.TM2.Stmt.goto (fun _ => dir)))))

def stks (dir : Bool) (a t : ℕ) : ∀ k : Bool, List (Stk k) :=
  fun k => if k = dir then List.replicate a () else List.replicate t ()

theorem cfg_ext {l l' : Option Bool} {v v' : Bool} {S S' : ∀ k : Bool, List (Stk k)}
    (h1 : l = l') (h2 : v = v') (h3 : ∀ k, S k = S' k) :
    (⟨l, v, S⟩ : Turing.TM2.Cfg Stk Bool Bool) = ⟨l', v', S'⟩ := by
  subst h1
  subst h2
  have h : S = S' := funext h3
  subst h
  rfl

theorem step_pop (dir v : Bool) (a t : ℕ) :
    Turing.TM2.step mach ⟨some dir, v, stks dir (a + 1) t⟩ =
      some ⟨some dir, false, stks dir a (t + 1)⟩ := by
  cases dir <;>
    first
      | exact congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))
      | exact congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> simp [stks, Function.update]))

theorem step_push (dir v : Bool) (t : ℕ) :
    Turing.TM2.step mach ⟨some dir, v, stks dir 0 t⟩ =
      some ⟨some (!dir), true, stks (!dir) (t + 1) 0⟩ := by
  cases dir <;>
    first
      | exact congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))
      | exact congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> simp [stks, Function.update]))

def stepF (x : Turing.TM2.Cfg Stk Bool Bool) : Turing.TM2.Cfg Stk Bool Bool :=
  (Turing.TM2.step mach x).getD x

def cfgs (n : ℕ) : Turing.TM2.Cfg Stk Bool Bool :=
  stepF^[n] ⟨some true, false, fun _ => []⟩

theorem cfgs_succ (n : ℕ) : cfgs (n + 1) = stepF (cfgs n) :=
  Function.iterate_succ_apply' stepF n _

theorem stepF_of_step {x y : Turing.TM2.Cfg Stk Bool Bool}
    (h : Turing.TM2.step mach x = some y) : stepF x = y := by
  simp [stepF, h]

def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + m + 1

def dirOf : ℕ → Bool
  | 0 => true
  | m + 1 => !dirOf m

theorem round_within (m : ℕ)
    (h0 : ∃ v, cfgs (tri m) = ⟨some (dirOf m), v, stks (dirOf m) m 0⟩) :
    ∀ j, j ≤ m → ∃ v, cfgs (tri m + j) = ⟨some (dirOf m), v, stks (dirOf m) (m - j) j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.add_zero, Nat.sub_zero]
    exact h0
  | succ j ih =>
    intro hj
    obtain ⟨v, hv⟩ := ih (by omega)
    refine ⟨false, ?_⟩
    have hmj : m - j = (m - (j + 1)) + 1 := by omega
    rw [hmj] at hv
    rw [show tri m + (j + 1) = tri m + j + 1 by omega, cfgs_succ, hv,
      stepF_of_step (step_pop (dirOf m) v (m - (j + 1)) j)]

theorem round_start (m : ℕ) :
    ∃ v, cfgs (tri m) = ⟨some (dirOf m), v, stks (dirOf m) m 0⟩ := by
  induction m with
  | zero => exact ⟨false, cfg_ext rfl rfl (fun k => by cases k <;> rfl)⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := round_within m ih m le_rfl
    refine ⟨true, ?_⟩
    rw [Nat.sub_self] at hv
    show cfgs (tri m + m + 1) = ⟨some (!dirOf m), true, stks (!dirOf m) (m + 1) 0⟩
    rw [cfgs_succ, hv, stepF_of_step (step_push (dirOf m) v m)]

theorem decomp (n : ℕ) : ∃ m j, j ≤ m ∧ n = tri m + j := by
  induction n with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨m, j, hj, rfl⟩ := ih
    rcases Nat.lt_or_ge j m with h | h
    · exact ⟨m, j + 1, h, by omega⟩
    · exact ⟨m + 1, 0, Nat.zero_le _, by simp only [tri]; omega⟩

theorem step_cfgs (n : ℕ) : Turing.TM2.step mach (cfgs n) = some (cfgs (n + 1)) := by
  obtain ⟨m, j, hj, rfl⟩ := decomp n
  obtain ⟨v, hv⟩ := round_within m (round_start m) j hj
  rcases Nat.lt_or_ge j m with h | h
  · have hmj : m - j = (m - (j + 1)) + 1 := by omega
    rw [hmj] at hv
    rw [cfgs_succ, hv, stepF_of_step (step_pop (dirOf m) v (m - (j + 1)) j)] <;>
      exact step_pop (dirOf m) v (m - (j + 1)) j
  · have hjm : j = m := le_antisymm hj h
    subst hjm
    rw [Nat.sub_self] at hv
    rw [cfgs_succ, hv, stepF_of_step (step_push _ v _)] <;> exact step_push _ _ _

theorem var_pop (m j : ℕ) (h : j < m) : (cfgs (tri m + j + 1)).var = false := by
  obtain ⟨v, hv⟩ := round_within m (round_start m) j h.le
  have hmj : m - j = (m - (j + 1)) + 1 := by omega
  rw [hmj] at hv
  rw [cfgs_succ, hv, stepF_of_step (step_pop (dirOf m) v (m - (j + 1)) j)] <;> rfl

theorem var_push (m : ℕ) : (cfgs (tri m + m + 1)).var = true := by
  obtain ⟨v, hv⟩ := round_within m (round_start m) m le_rfl
  rw [Nat.sub_self] at hv
  rw [cfgs_succ, hv, stepF_of_step (step_push (dirOf m) v m)] <;> rfl

def outF (b : ℕ) (hb : 1 < b) (v : Bool) : Fin b :=
  if v then ⟨1, hb⟩ else ⟨0, by omega⟩

theorem outF_val (b : ℕ) (hb : 1 < b) (v : Bool) :
    ((outF b hb v : Fin b) : ℕ) = if v then 1 else 0 := by
  cases v <;> rfl

def digit (b : ℕ) (hb : 1 < b) (n : ℕ) : Fin b := outF b hb (cfgs (n + 1)).var

theorem digit_val (b : ℕ) (hb : 1 < b) (n : ℕ) :
    ((digit b hb n : Fin b) : ℕ) = if (cfgs (n + 1)).var then 1 else 0 :=
  outF_val b hb _

theorem digit_le (b : ℕ) (hb : 1 < b) (n : ℕ) : ((digit b hb n : Fin b) : ℕ) ≤ 1 := by
  rw [digit_val]
  split <;> omega

theorem digit_one (b : ℕ) (hb : 1 < b) (m : ℕ) :
    ((digit b hb (tri m + m) : Fin b) : ℕ) = 1 := by
  rw [digit_val, var_push] <;> rfl

theorem digit_zero (b : ℕ) (hb : 1 < b) (m j : ℕ) (h : j < m) :
    ((digit b hb (tri m + j) : Fin b) : ℕ) = 0 := by
  rw [digit_val, var_pop m j h] <;> rfl

theorem two_tri (m : ℕ) : 2 * tri m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [tri]; nlinarith [ih]

theorem tri_succ_eq (k : ℕ) : tri k + k + 1 = (k + 1) * (k + 2) / 2 := by
  have h := two_tri (k + 1)
  have h0 : tri (k + 1) = tri k + k + 1 := rfl
  rw [h0] at h
  have h' : (k + 1) * (k + 2) = (tri k + k + 1) * 2 := by nlinarith [h]
  rw [h', Nat.mul_div_cancel _ (by norm_num : 0 < 2)]

theorem my_lt_pow (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : n < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h2 : b ^ n * 2 ≤ b ^ n * b := by
      first
        | exact Nat.mul_le_mul_left _ hb
        | exact Nat.mul_le_mul_left hb
        | gcongr
    nlinarith [h2, ih]

theorem digit_term_le (b : ℕ) (hb : 2 ≤ b) (e : ℕ) (he : e ≤ 1) (i : ℕ) :
    (e : ℝ) / (b : ℝ) ^ (i + 1) ≤ 1 / 2 / 2 ^ i := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have he' : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have h2 : (2 : ℝ) ^ (i + 1) ≤ (b : ℝ) ^ (i + 1) := by
    first
      | exact pow_le_pow_left (by norm_num) hb' (i + 1)
      | exact pow_le_pow_left₀ (by norm_num) hb' (i + 1)
      | gcongr
  have hpos : (0 : ℝ) < 2 ^ (i + 1) := by positivity
  calc (e : ℝ) / (b : ℝ) ^ (i + 1) ≤ 1 / (b : ℝ) ^ (i + 1) := by
        first
          | gcongr
          | exact div_le_div_of_nonneg_right he' (by positivity)
    _ ≤ 1 / 2 ^ (i + 1) := one_div_le_one_div_of_le hpos h2
    _ = 1 / 2 / 2 ^ i := by
        first
          | ring
          | (rw [pow_succ]; field_simp)

theorem tail_sum (b : ℕ) (hb0 : (b : ℝ) ≠ 0) (E : ℕ → ℕ) (X : ℝ)
    (hX : HasSum (fun n => (E n : ℝ) / (b : ℝ) ^ (n + 1)) X) :
    ∀ K : ℕ, ∃ A : ℤ,
      HasSum (fun i => (E (i + K) : ℝ) / (b : ℝ) ^ (i + 1)) ((b : ℝ) ^ K * X - A) := by
  intro K
  induction K with
  | zero => exact ⟨0, by simpa using hX⟩
  | succ K ih =>
    obtain ⟨A, h⟩ := ih
    refine ⟨(b : ℤ) * A + (E K : ℤ), ?_⟩
    have h2 := (hasSum_nat_add_iff' 1).mpr (h.mul_left (b : ℝ))
    have hfun : (fun i => (E (i + (K + 1)) : ℝ) / (b : ℝ) ^ (i + 1)) =
        (fun i => (b : ℝ) * ((E (i + 1 + K) : ℝ) / (b : ℝ) ^ (i + 1 + 1))) := by
      funext i
      show (E (i + (K + 1)) : ℝ) / (b : ℝ) ^ (i + 1) =
        (b : ℝ) * ((E (i + 1 + K) : ℝ) / (b : ℝ) ^ (i + 1 + 1))
      rw [show i + 1 + K = i + (K + 1) by omega]
      first
        | rw [pow_succ' (b : ℝ) (i + 1), mul_div_assoc', mul_div_mul_left _ _ hb0]
        | (field_simp; done)
        | (field_simp; ring)
    have hval : (b : ℝ) ^ (K + 1) * X - (((b : ℤ) * A + (E K : ℤ) : ℤ) : ℝ) =
        (b : ℝ) * ((b : ℝ) ^ K * X - A) -
          ∑ i ∈ Finset.range 1, (b : ℝ) * ((E (i + K) : ℝ) / (b : ℝ) ^ (i + 1)) := by
      simp only [Finset.sum_range_one, zero_add, pow_one]
      push_cast
      first
        | (field_simp; done)
        | (field_simp; ring)
        | (rw [mul_div_cancel₀ _ hb0]; ring)
    first
      | (rw [hfun, hval]; exact h2)
      | (convert h2 using 1 <;> first | exact hfun | exact hval)

theorem irrat_of_gaps (b : ℕ) (hb : 2 ≤ b) (E : ℕ → ℕ) (hE : ∀ n, E n ≤ 1) (X : ℝ)
    (hX : HasSum (fun n => (E n : ℝ) / (b : ℝ) ^ (n + 1)) X)
    (hgap : ∀ L, ∃ N, (∀ i, i < L → E (i + N) = 0) ∧ E (L + N) = 1) :
    ¬ ∃ q : ℚ, X = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hbpos
  obtain ⟨N, hz, h1⟩ := hgap q.den
  obtain ⟨A, hA⟩ := tail_sum b hb0 E X hX N
  have hlow : (E (q.den + N) : ℝ) / (b : ℝ) ^ (q.den + 1) ≤ (b : ℝ) ^ N * X - A :=
    le_hasSum hA q.den (fun j _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg hbpos.le _))
  have htpos : 0 < (b : ℝ) ^ N * X - A := by
    refine lt_of_lt_of_le ?_ hlow
    rw [h1]
    exact div_pos (by norm_num) (pow_pos hbpos _)
  have hs := (hasSum_nat_add_iff' q.den).mpr hA
  have hsum0 : ∑ i ∈ Finset.range q.den, (E (i + N) : ℝ) / (b : ℝ) ^ (i + 1) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hz i (Finset.mem_range.mp hi)]; simp)
  rw [hsum0, sub_zero] at hs
  have hcomp := (hasSum_geometric_two' 1).mul_right (((b : ℝ) ^ q.den)⁻¹)
  have hup : (b : ℝ) ^ N * X - A ≤ 1 * ((b : ℝ) ^ q.den)⁻¹ := by
    refine hasSum_le (fun i => ?_) hs hcomp
    have h1' := digit_term_le b hb (E (i + q.den + N)) (hE _) i
    calc (E (i + q.den + N) : ℝ) / (b : ℝ) ^ (i + q.den + 1)
        = (E (i + q.den + N) : ℝ) / (b : ℝ) ^ (i + 1) * ((b : ℝ) ^ q.den)⁻¹ := by
          first
            | ring
            | (rw [show i + q.den + 1 = (i + 1) + q.den by omega, pow_add, ← div_div,
                div_eq_mul_inv ((E (i + q.den + N) : ℝ) / (b : ℝ) ^ (i + 1))])
            | (field_simp; ring)
      _ ≤ 1 / 2 / 2 ^ i * ((b : ℝ) ^ q.den)⁻¹ :=
          mul_le_mul_of_nonneg_right h1' (by positivity)
  have hqd : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    first
      | exact_mod_cast (Rat.mul_den_eq_num q)
      | exact_mod_cast (@Rat.mul_den_eq_num q)
  have hden : (0 : ℝ) < q.den := by
    first
      | exact_mod_cast q.pos
      | exact_mod_cast q.den_pos
      | exact_mod_cast Nat.pos_of_ne_zero q.den_nz
  have hL : (q.den : ℝ) < (b : ℝ) ^ q.den := by exact_mod_cast my_lt_pow b hb q.den
  have hbL : (0 : ℝ) < (b : ℝ) ^ q.den := pow_pos hbpos _
  have hint : ((((b : ℤ) ^ N * q.num - (q.den : ℤ) * A : ℤ)) : ℝ) =
      (q.den : ℝ) * ((b : ℝ) ^ N * X - A) := by
    push_cast
    rw [hq, ← hqd]
    ring
  have hlo : (0 : ℝ) < ((((b : ℤ) ^ N * q.num - (q.den : ℤ) * A : ℤ)) : ℝ) := by
    rw [hint]
    exact mul_pos hden htpos
  have hhi : ((((b : ℤ) ^ N * q.num - (q.den : ℤ) * A : ℤ)) : ℝ) < 1 := by
    rw [hint]
    calc (q.den : ℝ) * ((b : ℝ) ^ N * X - A)
        ≤ (q.den : ℝ) * (1 * ((b : ℝ) ^ q.den)⁻¹) := mul_le_mul_of_nonneg_left hup hden.le
      _ = (q.den : ℝ) / (b : ℝ) ^ q.den := by ring
      _ < 1 := (div_lt_one hbL).mpr hL
  have h0' : (0 : ℤ) < (b : ℤ) ^ N * q.num - (q.den : ℤ) * A := by exact_mod_cast hlo
  have h1'' : (b : ℤ) ^ N * q.num - (q.den : ℤ) * A < 1 := by exact_mod_cast hhi
  have key : ∀ z : ℤ, 0 < z → z < 1 → False := by
    intro z hz0 hz1
    omega
  exact key _ h0' h1''

theorem main : Hypothesis → Result := by
  intro H b hb
  have hb1 : 1 < b := by omega
  have hrt : RealTimeComputableSeq b (digit b hb1) :=
    ⟨Bool, inferInstance, inferInstance, Stk, fun _ => inferInstance, Bool, inferInstance,
      Bool, inferInstance, mach, true, false, outF b hb1, cfgs, rfl,
      fun n => ⟨step_cfgs n, rfl⟩⟩
  have hfs : Summable (fun n => (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => digit_term_le b hb _ (digit_le b hb1 n) n) (hasSum_geometric_two' 1).summable
  have hinj : Function.Injective (fun m : ℕ => tri m + m) :=
    StrictMono.injective (strictMono_nat_of_lt_succ (fun m => by simp only [tri]; omega))
  have hzero : ∀ n, n ∉ Set.range (fun m : ℕ => tri m + m) →
      (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) = 0 := by
    intro n hn
    obtain ⟨m, j, hj, rfl⟩ := decomp n
    rcases Nat.lt_or_ge j m with h | h
    · rw [digit_zero b hb1 m j h]
      simp
    · exact (hn (Set.mem_range.mpr ⟨m, show tri m + m = tri m + j by omega⟩)).elim
  have hX' : HasSum (fun k : ℕ => (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2))
      (∑' n, (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) := by
    have h := (hinj.hasSum_iff hzero).mpr hfs.hasSum
    convert h using 1
    funext k
    show (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2) =
      (((digit b hb1 (tri k + k) : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (tri k + k + 1)
    rw [digit_one b hb1 k, tri_succ_eq k, Nat.cast_one]
  rw [hX'.tsum_eq]
  have hS0 : 0 ≤ ∑' n, (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) :=
    tsum_nonneg (fun n => by positivity)
  have hE1 : ((digit b hb1 1 : Fin b) : ℕ) = 0 := digit_zero b hb1 1 0 (by norm_num)
  have hS1 : ∑' n, (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) < 1 :=
    hasSum_lt (by intro n; exact digit_term_le b hb _ (digit_le b hb1 n) n)
      (by
        show (((digit b hb1 1 : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (1 + 1) < 1 / 2 / 2 ^ 1
        rw [hE1]
        norm_num)
      hfs.hasSum (hasSum_geometric_two' 1)
  have hfract : Int.fract (∑' n, (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) =
      ∑' n, (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) :=
    Int.fract_eq_self.mpr ⟨hS0, hS1⟩
  rcases H b hb (∑' n, (((digit b hb1 n : Fin b) : ℕ) : ℝ) / (b : ℝ) ^ (n + 1))
      ⟨digit b hb1, hrt, by rw [hfract]; exact hfs.hasSum⟩ with hq | ht
  · exact absurd hq (irrat_of_gaps b hb (fun n => ((digit b hb1 n : Fin b) : ℕ))
      (fun n => digit_le b hb1 n) _ hfs.hasSum
      (fun L => ⟨tri L,
        fun i hi => by
          show ((digit b hb1 (i + tri L) : Fin b) : ℕ) = 0
          rw [Nat.add_comm]
          exact digit_zero b hb1 L i hi,
        by
          show ((digit b hb1 (L + tri L) : Fin b) : ℕ) = 1
          rw [Nat.add_comm]
          exact digit_one b hb1 L⟩))
  · exact ht
