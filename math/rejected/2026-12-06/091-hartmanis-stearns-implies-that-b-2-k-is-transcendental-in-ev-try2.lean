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
/-- For every integer base `b ≥ 2`, the number `∑_{k ≥ 0} b^(-2^k)` is transcendental. -/
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (∑' k : ℕ, 1 / (b : ℝ) ^ (2 ^ k))

-- @@ Proof
def kM (l : Bool) : Turing.TM2.Stmt (fun _ : Bool => Unit) Bool Bool :=
  Turing.TM2.Stmt.pop l (fun _ o => o.isSome)
    (Turing.TM2.Stmt.branch id
      (Turing.TM2.Stmt.push (!l) (fun _ => ())
        (Turing.TM2.Stmt.push (!l) (fun _ => ())
          (Turing.TM2.Stmt.peek l (fun _ o => o.isNone)
            (Turing.TM2.Stmt.goto (fun v => if v then !l else l)))))
      (Turing.TM2.Stmt.push (!l) (fun _ => ())
        (Turing.TM2.Stmt.peek l (fun _ o => o.isNone)
          (Turing.TM2.Stmt.goto (fun v => if v then !l else l)))))

def kInit : Turing.TM2.Cfg (fun _ : Bool => Unit) Bool Bool := ⟨some false, false, fun _ => []⟩

def kNext (c : Turing.TM2.Cfg (fun _ : Bool => Unit) Bool Bool) :
    Turing.TM2.Cfg (fun _ : Bool => Unit) Bool Bool :=
  Turing.TM2.stepAux (kM (c.l.getD false)) c.var c.stk

def kCfg : ℕ → Turing.TM2.Cfg (fun _ : Bool => Unit) Bool Bool
  | 0 => kInit
  | n + 1 => kNext (kCfg n)

def outB (b : ℕ) (hb : 2 ≤ b) (v : Bool) : Fin b :=
  if v then ⟨1, by omega⟩ else ⟨0, by omega⟩

def dig (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : Fin b := outB b hb (kCfg (n + 1)).var

theorem my_lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem two_pow_ge (K n : ℕ) : 2 * 2 ^ K + n ≤ 2 ^ (n + (K + 1)) := by
  induction n with
  | zero => rw [Nat.zero_add, pow_succ]; omega
  | succ n ih =>
    have hpos : 0 < 2 ^ K := by positivity
    rw [show n + 1 + (K + 1) = (n + (K + 1)) + 1 by omega, pow_succ]
    omega

theorem stepAux_kM (l v : Bool) (S : ∀ _ : Bool, List Unit) (x : Unit) (t : List Unit)
    (hS : S l = x :: t) :
    (Turing.TM2.stepAux (kM l) v S).l = some (if t = [] then !l else l) ∧
    (Turing.TM2.stepAux (kM l) v S).var = decide (t = []) ∧
    (Turing.TM2.stepAux (kM l) v S).stk l = t ∧
    (Turing.TM2.stepAux (kM l) v S).stk (!l) = () :: () :: S (!l) := by
  cases l <;> cases t <;>
    simp [kM, Turing.TM2.stepAux, hS, Function.update_self, Function.update_of_ne,
      Function.update_apply]

theorem kCfg_one : (kCfg 1).l = some true ∧ (kCfg 1).var = true ∧
    (kCfg 1).stk true = [()] ∧ (kCfg 1).stk false = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first
    | rfl
    | decide
    | simp [kCfg, kNext, kInit, kM, Turing.TM2.stepAux, Function.update_self,
        Function.update_of_ne]

theorem kInv (j : ℕ) : ∃ l : Bool, (kCfg (j + 1)).l = some l ∧
    1 ≤ ((kCfg (j + 1)).stk l).length ∧
    ((kCfg (j + 1)).stk l).length + ((kCfg (j + 1)).stk (!l)).length = j + 1 ∧
    ∃ m : ℕ, j + 1 + ((kCfg (j + 1)).stk l).length = 2 ^ m := by
  induction j with
  | zero =>
    obtain ⟨h1, -, h3, h4⟩ := kCfg_one
    refine ⟨true, h1, ?_, ?_, 1, ?_⟩
    · simp [h3]
    · simp [h3, h4]
    · simp [h3]
  | succ j ih =>
    obtain ⟨l, hl, h1, h2, m, hm⟩ := ih
    obtain ⟨x, t, hS⟩ : ∃ x t, (kCfg (j + 1)).stk l = x :: t := by
      cases h : (kCfg (j + 1)).stk l with
      | nil => rw [h] at h1; simp at h1
      | cons x t => exact ⟨x, t, rfl⟩
    have hn : kCfg (j + 1 + 1) =
        Turing.TM2.stepAux (kM l) (kCfg (j + 1)).var (kCfg (j + 1)).stk := by
      show kNext (kCfg (j + 1)) = _
      simp only [kNext, hl, Option.getD_some]
    obtain ⟨k1, -, k3, k4⟩ := stepAux_kM l (kCfg (j + 1)).var (kCfg (j + 1)).stk x t hS
    rw [hn]
    rw [hS] at h1 h2 hm
    generalize Turing.TM2.stepAux (kM l) (kCfg (j + 1)).var (kCfg (j + 1)).stk = c at k1 k3 k4 ⊢
    generalize (kCfg (j + 1)).stk (!l) = o at h2 k4
    cases t with
    | nil =>
      simp only [List.length_cons, List.length_nil] at h2 hm
      refine ⟨!l, ?_, ?_, ?_, m + 1, ?_⟩
      · rw [k1]; simp
      · rw [k4]; simp only [List.length_cons]; omega
      · rw [k4, Bool.not_not, k3]; simp only [List.length_cons, List.length_nil]; omega
      · rw [k4, pow_succ]; simp only [List.length_cons]; omega
    | cons y t =>
      simp only [List.length_cons] at h2 hm
      refine ⟨l, ?_, ?_, ?_, m, ?_⟩
      · rw [k1]; simp
      · rw [k3]; simp only [List.length_cons]; omega
      · rw [k3, k4]; simp only [List.length_cons]; omega
      · rw [k3]; simp only [List.length_cons]; omega

theorem var_iff (n : ℕ) : (kCfg (n + 1)).var = true ↔ ∃ k, n + 1 = 2 ^ k := by
  cases n with
  | zero =>
    obtain ⟨-, h2, -, -⟩ := kCfg_one
    exact ⟨fun _ => ⟨0, rfl⟩, fun _ => h2⟩
  | succ j =>
    obtain ⟨l, hl, h1, h2, m, hm⟩ := kInv j
    obtain ⟨x, t, hS⟩ : ∃ x t, (kCfg (j + 1)).stk l = x :: t := by
      cases h : (kCfg (j + 1)).stk l with
      | nil => rw [h] at h1; simp at h1
      | cons x t => exact ⟨x, t, rfl⟩
    have hn : kCfg (j + 1 + 1) =
        Turing.TM2.stepAux (kM l) (kCfg (j + 1)).var (kCfg (j + 1)).stk := by
      show kNext (kCfg (j + 1)) = _
      simp only [kNext, hl, Option.getD_some]
    obtain ⟨-, k2, -, -⟩ := stepAux_kM l (kCfg (j + 1)).var (kCfg (j + 1)).stk x t hS
    rw [hn, k2]
    rw [hS] at h2 hm
    cases t with
    | nil =>
      simp only [List.length_cons, List.length_nil] at h2 hm
      exact ⟨fun _ => ⟨m, by omega⟩, fun _ => by simp⟩
    | cons y t =>
      simp only [List.length_cons] at h2 hm
      constructor
      · intro h; simp at h
      · rintro ⟨k, hk⟩
        exfalso
        rcases Nat.lt_or_ge k m with hkm | hkm
        · have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) (show k + 1 ≤ m by omega)
          rw [pow_succ] at this
          omega
        · have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hkm
          omega

theorem kCfg_l (n : ℕ) : ∃ l, (kCfg n).l = some l := by
  cases n with
  | zero => exact ⟨false, rfl⟩
  | succ j =>
    obtain ⟨l, hl, -⟩ := kInv j
    exact ⟨l, hl⟩

theorem step_cf (n : ℕ) : Turing.TM2.step kM (kCfg n) = some (kCfg (n + 1)) := by
  obtain ⟨l, hl⟩ := kCfg_l n
  show Turing.TM2.step kM (kCfg n) = some (kNext (kCfg n))
  generalize kCfg n = c at hl ⊢
  obtain ⟨l', v, S⟩ := c
  change l' = some l at hl
  subst hl
  rfl

theorem dig_rt (b : ℕ) (hb : 2 ≤ b) : RealTimeComputableSeq b (dig b hb) := by
  refine ⟨Bool, inferInstance, inferInstance, fun _ => Unit, fun _ => inferInstance, Bool,
    inferInstance, Bool, inferInstance, kM, false, false, outB b hb, kCfg, rfl, ?_⟩
  intro n
  exact ⟨step_cf n, rfl⟩

theorem dig_hasSum (b : ℕ) (hb : 2 ≤ b) (y : ℝ)
    (hy : HasSum (fun k : ℕ => 1 / (b : ℝ) ^ (2 ^ k)) y) :
    HasSum (fun n : ℕ => ((dig b hb n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) y := by
  have hinj : Function.Injective (fun k : ℕ => 2 ^ k - 1) := by
    intro a c h
    have h' : 2 ^ a - 1 = 2 ^ c - 1 := h
    have ha := my_lt_two_pow a
    have hc := my_lt_two_pow c
    have h'' : 2 ^ a = 2 ^ c := by omega
    exact Nat.pow_right_injective (le_refl 2) h''
  have hzero : ∀ n, n ∉ Set.range (fun k : ℕ => 2 ^ k - 1) →
      ((dig b hb n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) = 0 := by
    intro n hn
    have hv : (kCfg (n + 1)).var = false := by
      cases h : (kCfg (n + 1)).var
      · rfl
      · obtain ⟨k, hk⟩ := (var_iff n).mp h
        exact (hn ⟨k, by show 2 ^ k - 1 = n; omega⟩).elim
    simp [dig, outB, hv]
  have hval : ∀ k, ((dig b hb (2 ^ k - 1) : ℕ) : ℝ) / (b : ℝ) ^ (2 ^ k - 1 + 1)
      = 1 / (b : ℝ) ^ (2 ^ k) := by
    intro k
    have hk : 2 ^ k - 1 + 1 = 2 ^ k := by have := my_lt_two_pow k; omega
    have hv : (kCfg (2 ^ k - 1 + 1)).var = true := (var_iff _).mpr ⟨k, hk⟩
    rw [hk] at hv
    simp [dig, outB, hk, hv]
  have hfun : ((fun n : ℕ => ((dig b hb n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) ∘
      (fun k : ℕ => 2 ^ k - 1)) = (fun k : ℕ => 1 / (b : ℝ) ^ (2 ^ k)) := funext hval
  have hcomp : HasSum ((fun n : ℕ => ((dig b hb n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) ∘
      (fun k : ℕ => 2 ^ k - 1)) y := by
    rw [hfun]; exact hy
  exact (hinj.hasSum_iff hzero).mp hcomp

theorem term_le (b : ℕ) (hb : 2 ≤ b) (k : ℕ) : 1 / (b : ℝ) ^ (2 ^ k) ≤ 1 / 2 / 2 ^ k := by
  have hn : 2 * 2 ^ k ≤ b ^ (2 ^ k) := by
    calc 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (my_lt_two_pow k)
      _ ≤ b ^ (2 ^ k) := Nat.pow_le_pow_left hb _
  have hr : (2 : ℝ) * 2 ^ k ≤ (b : ℝ) ^ (2 ^ k) := by exact_mod_cast hn
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) hr

theorem kemp_irrational (b : ℕ) (hb : 2 ≤ b) (y : ℝ)
    (hy : HasSum (fun k : ℕ => 1 / (b : ℝ) ^ (2 ^ k)) y) : Irrational y := by
  rintro ⟨q, hq⟩
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hb0 : (b : ℝ) ≠ 0 := hbpos.ne'
  have hden : (0 : ℝ) < q.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hyQ : y * (q.den : ℝ) = (q.num : ℝ) := by
    rw [← hq]
    have h := congrArg (fun r : ℚ => (r : ℝ)) (Rat.mul_den_eq_num q)
    push_cast at h
    exact h
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * q.den := ⟨_, rfl⟩
  have hN : 2 * q.den < b ^ (2 ^ K) := by
    have h1 := my_lt_two_pow K
    have h2 := my_lt_two_pow (2 ^ K)
    have h3 : 2 ^ (2 ^ K) ≤ b ^ (2 ^ K) := Nat.pow_le_pow_left hb _
    omega
  have hBpos : (0 : ℝ) < (b : ℝ) ^ (2 ^ K) := pow_pos hbpos _
  have hBgt : (2 : ℝ) * (q.den : ℝ) < (b : ℝ) ^ (2 ^ K) := by exact_mod_cast hN
  have ht := (hasSum_nat_add_iff' (K + 1)).mpr hy
  have ht' : HasSum (fun n : ℕ => 1 / (b : ℝ) ^ (2 ^ (n + (K + 1))))
      (y - ∑ i ∈ Finset.range (K + 1), 1 / (b : ℝ) ^ (2 ^ i)) := ht
  have hT0 : 0 < y - ∑ i ∈ Finset.range (K + 1), 1 / (b : ℝ) ^ (2 ^ i) := by
    have hle : (fun _ : ℕ => (0 : ℝ)) ≤ (fun n : ℕ => 1 / (b : ℝ) ^ (2 ^ (n + (K + 1)))) :=
      fun n => by
        show (0 : ℝ) ≤ 1 / (b : ℝ) ^ (2 ^ (n + (K + 1)))
        positivity
    have hlt : (fun _ : ℕ => (0 : ℝ)) 0 <
        (fun n : ℕ => 1 / (b : ℝ) ^ (2 ^ (n + (K + 1)))) 0 := by
      show (0 : ℝ) < 1 / (b : ℝ) ^ (2 ^ (0 + (K + 1)))
      exact div_pos one_pos (pow_pos hbpos _)
    exact hasSum_lt hle hlt hasSum_zero ht'
  have hTle : y - ∑ i ∈ Finset.range (K + 1), 1 / (b : ℝ) ^ (2 ^ i) ≤
      1 / ((b : ℝ) ^ (2 ^ K) * (b : ℝ) ^ (2 ^ K)) * 2 := by
    have hg : HasSum (fun n : ℕ => 1 / ((b : ℝ) ^ (2 ^ K) * (b : ℝ) ^ (2 ^ K)) * (1 / 2) ^ n)
        (1 / ((b : ℝ) ^ (2 ^ K) * (b : ℝ) ^ (2 ^ K)) * 2) :=
      hasSum_geometric_two.mul_left _
    refine hasSum_le (fun n => ?_) ht' hg
    show 1 / (b : ℝ) ^ (2 ^ (n + (K + 1))) ≤
      1 / ((b : ℝ) ^ (2 ^ K) * (b : ℝ) ^ (2 ^ K)) * (1 / 2) ^ n
    rw [one_div_pow, one_div_mul_one_div]
    refine one_div_le_one_div_of_le (mul_pos (mul_pos hBpos hBpos) (by positivity)) ?_
    have hnat : b ^ (2 ^ K) * b ^ (2 ^ K) * 2 ^ n ≤ b ^ (2 ^ (n + (K + 1))) := by
      calc b ^ (2 ^ K) * b ^ (2 ^ K) * 2 ^ n ≤ b ^ (2 ^ K) * b ^ (2 ^ K) * b ^ n :=
            Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hb n)
        _ = b ^ (2 * 2 ^ K + n) := by rw [← pow_add, ← pow_add, two_mul]
        _ ≤ b ^ (2 ^ (n + (K + 1))) := Nat.pow_le_pow_right (by omega) (two_pow_ge K n)
    exact_mod_cast hnat
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (b : ℝ) ^ (2 ^ K) *
      ∑ i ∈ Finset.range (K + 1), 1 / (b : ℝ) ^ (2 ^ i) = (m : ℝ) := by
    refine ⟨∑ i ∈ Finset.range (K + 1), b ^ (2 ^ K - 2 ^ i), ?_⟩
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hiK : i ≤ K := by have := Finset.mem_range.mp hi; omega
    have hle : 2 ^ i ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hiK
    rw [← pow_sub_mul_pow (b : ℝ) hle, mul_assoc, mul_one_div_cancel (pow_ne_zero _ hb0),
      mul_one]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, (Z : ℝ) = (q.den : ℝ) * (b : ℝ) ^ (2 ^ K) *
      (y - ∑ i ∈ Finset.range (K + 1), 1 / (b : ℝ) ^ (2 ^ i)) := by
    refine ⟨q.num * (b : ℤ) ^ (2 ^ K) - (q.den : ℤ) * (m : ℤ), ?_⟩
    push_cast
    rw [← hyQ, ← hm]
    ring
  have hZpos : (0 : ℝ) < Z := by
    rw [hZ]; exact mul_pos (mul_pos hden hBpos) hT0
  have hZlt : (Z : ℝ) < 1 := by
    rw [hZ]
    have hu : (0 : ℝ) < 1 / (b : ℝ) ^ (2 ^ K) := one_div_pos.mpr hBpos
    have hBu : (b : ℝ) ^ (2 ^ K) * (1 / (b : ℝ) ^ (2 ^ K)) = 1 :=
      mul_one_div_cancel (ne_of_gt hBpos)
    have e1 : 1 / ((b : ℝ) ^ (2 ^ K) * (b : ℝ) ^ (2 ^ K)) =
        1 / (b : ℝ) ^ (2 ^ K) * (1 / (b : ℝ) ^ (2 ^ K)) := (one_div_mul_one_div _ _).symm
    calc (q.den : ℝ) * (b : ℝ) ^ (2 ^ K) *
          (y - ∑ i ∈ Finset.range (K + 1), 1 / (b : ℝ) ^ (2 ^ i))
        ≤ (q.den : ℝ) * (b : ℝ) ^ (2 ^ K) *
            (1 / ((b : ℝ) ^ (2 ^ K) * (b : ℝ) ^ (2 ^ K)) * 2) :=
          mul_le_mul_of_nonneg_left hTle (le_of_lt (mul_pos hden hBpos))
      _ = 2 * (q.den : ℝ) * (1 / (b : ℝ) ^ (2 ^ K)) := by
          rw [e1]
          linear_combination (2 * (q.den : ℝ) * (1 / (b : ℝ) ^ (2 ^ K))) * hBu
      _ < (b : ℝ) ^ (2 ^ K) * (1 / (b : ℝ) ^ (2 ^ K)) := mul_lt_mul_of_pos_right hBgt hu
      _ = 1 := hBu
  have h1 : (0 : ℤ) < Z := by exact_mod_cast hZpos
  have h2 : Z < 1 := by exact_mod_cast hZlt
  omega

theorem main : Hypothesis → Result := by
  intro H b hb
  have hsum : Summable (fun k : ℕ => 1 / (b : ℝ) ^ (2 ^ k)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => term_le b hb k)
      (hasSum_geometric_two' 1).summable
  have hy := hsum.hasSum
  have hy0 : 0 ≤ ∑' k : ℕ, 1 / (b : ℝ) ^ (2 ^ k) := tsum_nonneg (fun k => by positivity)
  have hy1 : ∑' k : ℕ, 1 / (b : ℝ) ^ (2 ^ k) < 1 := by
    have hle : (fun k : ℕ => 1 / (b : ℝ) ^ (2 ^ k)) ≤ (fun n : ℕ => (1 : ℝ) / 2 / 2 ^ n) :=
      fun k => term_le b hb k
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hsq : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have h16 : (16 : ℝ) ≤ (b : ℝ) ^ 4 := by
      have e : (b : ℝ) ^ 4 = (b : ℝ) ^ 2 * (b : ℝ) ^ 2 := by ring
      rw [e]; nlinarith
    have hlt : (fun k : ℕ => 1 / (b : ℝ) ^ (2 ^ k)) 2 < (fun n : ℕ => (1 : ℝ) / 2 / 2 ^ n) 2 := by
      show 1 / (b : ℝ) ^ (2 ^ 2) < 1 / 2 / 2 ^ 2
      have h' : (1 : ℝ) / (b : ℝ) ^ (2 ^ 2) ≤ 1 / 16 := by
        rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
        exact one_div_le_one_div_of_le (by norm_num) h16
      linarith [show (1 : ℝ) / 2 / 2 ^ 2 = 1 / 8 by norm_num]
    exact hasSum_lt hle hlt hy (hasSum_geometric_two' 1)
  have hrt : RealTimeComputableReal b (∑' k : ℕ, 1 / (b : ℝ) ^ (2 ^ k)) := by
    refine ⟨dig b hb, dig_rt b hb, ?_⟩
    rw [Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
    exact dig_hasSum b hb _ hy
  rcases H b hb _ hrt with ⟨q, hq⟩ | ht
  · exact (kemp_irrational b hb _ hy ⟨q, hq.symm⟩).elim
  · exact ht
