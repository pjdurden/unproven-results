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
  Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ (k * (k + 3) / 2 + 1))

-- @@ Proof
def tri (k : ℕ) : ℕ := k * (k + 3) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 2) := by
  unfold tri
  have e : (k + 1) * (k + 1 + 3) = k * (k + 3) + (k + 2) * 2 := by ring
  rw [e]
  exact Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)

theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ (fun k => by have := tri_succ k; omega)

theorem not_tri_between (k j : ℕ) (h0 : 0 < j) (hj : j < k + 2) (m : ℕ) :
    tri m ≠ tri k + j := by
  intro h
  rcases Nat.lt_or_ge m (k + 1) with hm | hm
  · have h1 : tri m ≤ tri k := tri_strictMono.monotone (by omega)
    omega
  · have h1 : tri (k + 1) ≤ tri m := tri_strictMono.monotone hm
    have h2 := tri_succ k
    omega

theorem tri_decomp (n : ℕ) : ∃ k j, j < k + 2 ∧ n = tri k + j := by
  induction n with
  | zero => exact ⟨0, 0, by omega, by have := tri_zero; omega⟩
  | succ n ih =>
    obtain ⟨k, j, hj, hn⟩ := ih
    by_cases h : j + 1 < k + 2
    · exact ⟨k, j + 1, h, by omega⟩
    · refine ⟨k + 1, 0, by omega, ?_⟩
      have := tri_succ k
      omega

open Classical in
def dig (n : ℕ) : ℕ := if ∃ k, tri k = n then 1 else 0

theorem dig_tri (k : ℕ) : dig (tri k) = 1 := by
  unfold dig
  split_ifs with h
  · rfl
  · exact (h ⟨k, rfl⟩).elim

theorem dig_mid (k j : ℕ) (h0 : 0 < j) (hj : j < k + 2) : dig (tri k + j) = 0 := by
  unfold dig
  split_ifs with h
  · exact (not_tri_between k j h0 hj h.choose h.choose_spec).elim
  · rfl

theorem dig_le_one (n : ℕ) : dig n ≤ 1 := by
  unfold dig
  split <;> omega

def Mach (l : Bool) : Turing.TM2.Stmt (fun _ : Bool => Unit) Bool Bool :=
  Turing.TM2.Stmt.pop l (fun _ o => o.isNone)
    (Turing.TM2.Stmt.push (!l) (fun _ => ())
      (Turing.TM2.Stmt.goto (fun v => if v then !l else l)))

def outF (v : Bool) : Fin 2 := if v then 1 else 0

def absNext : Bool × ℕ × ℕ × Bool → Bool × ℕ × ℕ × Bool
  | (l, 0, b, _) => (!l, b + 1, 0, true)
  | (l, a + 1, b, _) => (l, a, b + 1, false)

def absSeq : ℕ → Bool × ℕ × ℕ × Bool
  | 0 => (false, 0, 0, false)
  | n + 1 => absNext (absSeq n)

def toCfg (s : Bool × ℕ × ℕ × Bool) : Turing.TM2.Cfg (fun _ : Bool => Unit) Bool Bool :=
  ⟨some s.1, s.2.2.2,
    fun k => if k = s.1 then List.replicate s.2.1 () else List.replicate s.2.2.1 ()⟩

theorem step_toCfg (s : Bool × ℕ × ℕ × Bool) :
    Turing.TM2.step Mach (toCfg s) = some (toCfg (absNext s)) := by
  obtain ⟨l, a, b, v⟩ := s
  cases l <;> cases a <;>
  (refine congrArg some ?_;
   show Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _;
   congr 1; funext k; cases k <;> rfl)

theorem toCfg_zero :
    toCfg (absSeq 0) = (⟨some false, false, fun _ => []⟩ :
      Turing.TM2.Cfg (fun _ : Bool => Unit) Bool Bool) := by
  show Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

theorem absSeq_succ (n : ℕ) : absSeq (n + 1) = absNext (absSeq n) := rfl

theorem absNext_pos (l : Bool) (a b : ℕ) (v : Bool) :
    absNext (l, a + 1, b, v) = (l, a, b + 1, false) := rfl

theorem absNext_zero (l : Bool) (b : ℕ) (v : Bool) :
    absNext (l, 0, b, v) = (!l, b + 1, 0, true) := rfl

theorem runZeros (l : Bool) (a b : ℕ) (v : Bool) (n : ℕ) (h : absSeq n = (l, a, b, v)) :
    ∀ j, j < a → absSeq (n + j + 1) = (l, a - (j + 1), b + (j + 1), false) := by
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_zero, absSeq_succ, h, absNext_pos]
    simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    obtain ⟨c, hc⟩ : ∃ c, a - (j + 1) = c + 1 := ⟨a - (j + 2), by omega⟩
    rw [show n + (j + 1) + 1 = n + j + 1 + 1 by omega, absSeq_succ, h1, hc, absNext_pos,
      show a - (j + 1 + 1) = c by omega, show b + (j + 1 + 1) = b + (j + 1) + 1 by omega]

theorem roundStep (l : Bool) (a b : ℕ) (v : Bool) (n : ℕ) (h : absSeq n = (l, a, b, v)) :
    absSeq (n + a + 1) = (!l, b + a + 1, 0, true) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.add_zero]
    rw [absSeq_succ, h, absNext_zero]
  · have h1 := runZeros l a b v n h (a - 1) (by omega)
    rw [show n + (a - 1) + 1 = n + a by omega, show a - (a - 1 + 1) = 0 by omega,
      show b + (a - 1 + 1) = b + a by omega] at h1
    rw [absSeq_succ, h1, absNext_zero]

theorem absSeq_tri (k : ℕ) : ∃ l, absSeq (tri k + 1) = (l, k + 1, 0, true) := by
  induction k with
  | zero =>
    refine ⟨true, ?_⟩
    rw [tri_zero]
    rfl
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    have h := roundStep l (k + 1) 0 true (tri k + 1) hl
    refine ⟨!l, ?_⟩
    have e : tri (k + 1) + 1 = tri k + 1 + (k + 1) + 1 := by have := tri_succ k; omega
    rw [e, h, Nat.zero_add]

theorem out_eq (n : ℕ) : ((outF (absSeq (n + 1)).2.2.2 : Fin 2) : ℕ) = dig n := by
  obtain ⟨k, j, hj, rfl⟩ := tri_decomp n
  obtain ⟨l, hl⟩ := absSeq_tri k
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have e : dig (tri k + 0) = 1 := dig_tri k
    show ((outF (absSeq (tri k + 1)).2.2.2 : Fin 2) : ℕ) = dig (tri k + 0)
    rw [e, hl]
    all_goals rfl
  · have h1 := runZeros l (k + 1) 0 true (tri k + 1) hl (j - 1) (by omega)
    rw [show tri k + 1 + (j - 1) + 1 = tri k + j + 1 by omega] at h1
    rw [h1, dig_mid k j hj0 hj]
    all_goals rfl

def Fd (n : ℕ) : ℝ := (dig n : ℝ) * (1 / 2 : ℝ) ^ (n + 1)

def Wd (N i : ℕ) : ℝ := (dig (i + N) : ℝ) * (1 / 2 : ℝ) ^ (i + 1)

def Apart (N : ℕ) : ℕ := ∑ i ∈ Finset.range N, dig i * 2 ^ (N - (i + 1))

theorem geomHalf : HasSum (fun i : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i) (1 / 2 * 2) :=
  hasSum_geometric_two.mul_left (1 / 2)

theorem Fd_nonneg (n : ℕ) : 0 ≤ Fd n := by
  unfold Fd
  positivity

theorem Fd_le (n : ℕ) : Fd n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold Fd
  have h1 : (dig n : ℝ) ≤ 1 := by exact_mod_cast dig_le_one n
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  nlinarith

theorem Fd_le' (n : ℕ) : Fd n ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
  calc Fd n ≤ (1 / 2 : ℝ) ^ (n + 1) := Fd_le n
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by ring

theorem Wd_nonneg (N i : ℕ) : 0 ≤ Wd N i := by
  unfold Wd
  positivity

theorem Wd_le (N i : ℕ) : Wd N i ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  unfold Wd
  have h1 : (dig (i + N) : ℝ) ≤ 1 := by exact_mod_cast dig_le_one (i + N)
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
  nlinarith

theorem Wd_le' (N i : ℕ) : Wd N i ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i :=
  calc Wd N i ≤ (1 / 2 : ℝ) ^ (i + 1) := Wd_le N i
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by ring

theorem Apart_eq (N : ℕ) : (2 : ℝ) ^ N * ∑ i ∈ Finset.range N, Fd i = (Apart N : ℝ) := by
  unfold Apart
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hp : (2 : ℝ) ^ N = 2 ^ (N - (i + 1)) * 2 ^ (i + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : i + 1 ≤ N)]
  have h2 : (2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (i + 1) = 1 := by
    rw [← mul_pow]; norm_num
  unfold Fd
  rw [hp]
  linear_combination ((dig i : ℝ) * 2 ^ (N - (i + 1))) * h2

theorem term_eq (n : ℕ) :
    (((outF (absSeq (n + 1)).2.2.2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1)) = Fd n := by
  rw [out_eq]
  unfold Fd
  rw [one_div_pow, mul_one_div]
  all_goals norm_num

theorem lt_two_pow_aux (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem not_rat (S : ℝ) (hS : HasSum Fd S) (q : ℚ) (hq : S = (q : ℝ)) : False := by
  obtain ⟨k, hk⟩ : ∃ k, k = q.den := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = tri k + 1 := ⟨_, rfl⟩
  have hT : HasSum (fun i => Fd (i + N)) (S - ∑ i ∈ Finset.range N, Fd i) :=
    (hasSum_nat_add_iff' N).mpr hS
  have hWs : Summable (Wd N) :=
    Summable.of_nonneg_of_le (fun i => Wd_nonneg N i) (fun i => Wd_le' N i) geomHalf.summable
  obtain ⟨U, hW⟩ := hWs
  have hT' : HasSum (fun i => (1 / 2 : ℝ) ^ N * Wd N i) (S - ∑ i ∈ Finset.range N, Fd i) := by
    convert hT using 1
    funext i
    unfold Fd Wd
    ring
  have e4 : S - ∑ i ∈ Finset.range N, Fd i = (1 / 2 : ℝ) ^ N * U :=
    hT'.unique (hW.mul_left _)
  have hW2 : HasSum (fun i => Wd N (i + (k + 1)))
      (U - ∑ i ∈ Finset.range (k + 1), Wd N i) :=
    (hasSum_nat_add_iff' (k + 1)).mpr hW
  have hz : ∑ i ∈ Finset.range (k + 1), Wd N i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hd : dig (i + N) = 0 := by
      have h := dig_mid k (i + 1) (by omega) (by omega)
      rw [show tri k + (i + 1) = i + N by omega] at h
      exact h
    unfold Wd
    rw [hd, Nat.cast_zero, zero_mul]
  rw [hz, sub_zero] at hW2
  have hU1 : U ≤ (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 * 2) := by
    refine hasSum_le (fun i => ?_) hW2 (geomHalf.mul_left ((1 / 2 : ℝ) ^ (k + 1)))
    calc Wd N (i + (k + 1)) ≤ (1 / 2 : ℝ) ^ (i + (k + 1) + 1) := Wd_le N _
      _ = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 * (1 / 2 : ℝ) ^ i) := by ring
  have hU0 : (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ U := by
    have h := le_hasSum hW (k + 1) (fun j _ => Wd_nonneg N j)
    have hd : dig (k + 1 + N) = 1 := by
      rw [show k + 1 + N = tri (k + 1) by have := tri_succ k; omega]
      exact dig_tri (k + 1)
    unfold Wd at h
    rw [hd, Nat.cast_one, one_mul] at h
    exact h
  have e5 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  have e6 : (2 : ℝ) ^ N * ∑ i ∈ Finset.range N, Fd i = (Apart N : ℝ) := Apart_eq N
  have e2 : S * (q.den : ℝ) = (q.num : ℝ) := by
    rw [hq]
    exact_mod_cast Rat.mul_den_eq_num q
  have key : (q.den : ℝ) * U =
      (2 : ℝ) ^ N * (q.num : ℝ) - (q.den : ℝ) * (Apart N : ℝ) := by
    linear_combination (-(q.den : ℝ)) * ((2 : ℝ) ^ N * e4 + e6 + U * e5) + (2 : ℝ) ^ N * e2
  have hzcast : ((((2 : ℤ) ^ N * q.num - (q.den : ℤ) * (Apart N : ℤ)) : ℤ) : ℝ) =
      (2 : ℝ) ^ N * (q.num : ℝ) - (q.den : ℝ) * (Apart N : ℝ) := by
    push_cast
    ring
  have hb : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero q.den_nz
  have hpos : (0 : ℝ) < (q.den : ℝ) * U := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1 + 1) := by positivity
    exact mul_pos hb (lt_of_lt_of_le this hU0)
  have hlt : (q.den : ℝ) * U < 1 := by
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h12, mul_one] at hU1
    have h3 := lt_two_pow_aux (k + 1)
    have h4 : q.den < 2 ^ (k + 1) := by
      rw [← hk]; exact lt_trans (Nat.lt_succ_self k) h3
    have hb2 : (q.den : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast h4
    have e7 : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have t1 := mul_le_mul_of_nonneg_left hU1 hb.le
    have t2 := mul_lt_mul_of_pos_right hb2 hp
    linarith
  rw [key, ← hzcast] at hpos hlt
  have h1 : (0 : ℤ) < (2 : ℤ) ^ N * q.num - (q.den : ℤ) * (Apart N : ℤ) := by
    exact_mod_cast hpos
  have h2 : (2 : ℤ) ^ N * q.num - (q.den : ℤ) * (Apart N : ℤ) < 1 := by
    exact_mod_cast hlt
  omega

theorem tsum_eq_S (S : ℝ) (hS : HasSum Fd S) :
    ∑' k : ℕ, (1 : ℝ) / 2 ^ (k * (k + 3) / 2 + 1) = S := by
  have hinj : Function.Injective tri := tri_strictMono.injective
  have h0 : ∀ x, x ∉ Set.range tri → Fd x = 0 := by
    intro x hx
    have hd : dig x = 0 := by
      unfold dig
      split_ifs with h
      · obtain ⟨k, hk⟩ := h
        exact (hx ⟨k, hk⟩).elim
      · rfl
    unfold Fd
    rw [hd, Nat.cast_zero, zero_mul]
  have h1 : HasSum (Fd ∘ tri) S := (hinj.hasSum_iff h0).mpr hS
  have hfun : (fun k : ℕ => (1 : ℝ) / 2 ^ (k * (k + 3) / 2 + 1)) = Fd ∘ tri := by
    funext k
    rw [Function.comp_apply]
    unfold Fd
    rw [dig_tri, Nat.cast_one, one_mul, one_div_pow]
    rfl
  rw [hfun]
  exact h1.tsum_eq

theorem main : Hypothesis → Result := by
  intro H
  have hFs : Summable Fd :=
    Summable.of_nonneg_of_le Fd_nonneg Fd_le' geomHalf.summable
  obtain ⟨S, hS⟩ := hFs
  have hS0 : 0 ≤ S := hasSum_le (fun n => Fd_nonneg n) hasSum_zero hS
  have hd1 : dig 1 = 0 := by
    have h := dig_mid 0 1 (by norm_num) (by norm_num)
    have e : tri 0 + 1 = 1 := by have := tri_zero; omega
    rw [e] at h
    exact h
  have hle : Fd ≤ fun i : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := fun n => Fd_le' n
  have hi : Fd 1 < (fun i : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i) 1 := by
    show Fd 1 < 1 / 2 * (1 / 2 : ℝ) ^ 1
    unfold Fd
    rw [hd1]
    norm_num
  have hS1 : S < 1 := by
    have h := hasSum_lt hle hi hS geomHalf
    have e : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [e] at h
    exact h
  have hfr : Int.fract S = S := Int.fract_eq_self.mpr ⟨hS0, hS1⟩
  have hRT : RealTimeComputableReal 2 S := by
    refine ⟨fun n => outF (absSeq (n + 1)).2.2.2, ?_, ?_⟩
    · refine ⟨Bool, inferInstance, inferInstance, fun _ => Unit, fun _ => inferInstance,
        Bool, inferInstance, Bool, inferInstance, Mach, false, false, outF,
        fun n => toCfg (absSeq n), toCfg_zero, ?_⟩
      intro n
      exact ⟨step_toCfg (absSeq n), rfl⟩
    · rw [hfr]
      convert hS using 1
      funext n
      exact term_eq n
  rcases H 2 le_rfl S hRT with ⟨q, hq⟩ | ht
  · exact (not_rat S hS q hq).elim
  · unfold Result
    rw [tsum_eq_S S hS]
    exact ht
