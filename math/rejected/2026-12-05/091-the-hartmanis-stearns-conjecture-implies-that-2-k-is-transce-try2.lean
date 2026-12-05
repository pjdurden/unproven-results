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
/-- The real number `∑_{k ≥ 0} 2^{-k²} = 1 + 1/2 + 1/2^4 + 1/2^9 + ...`; after the binary
point its digits are `1` exactly at the positions `k²` (`k ≥ 1`, counting from 1). -/
def squareSum : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ (k ^ 2)

/-- `∑_{k ≥ 0} 2^{-k²}` is a transcendental number. -/
def Result : Prop := Transcendental ℚ squareSum

-- @@ Proof
inductive Lab : Type
  | p1 | p2
  deriving DecidableEq

instance : Fintype Lab :=
  ⟨{Lab.p1, Lab.p2}, fun x => by
    cases x
    · first | decide | simp
    · first | decide | simp⟩

abbrev Γu : Bool → Type := fun _ => Unit

abbrev Sv : Type := Bool × Bool

def popF : Sv → Option Unit → Sv := fun v o => (o.isSome, v.2)

def setB (o : Bool) : Sv → Sv := fun _ => (false, o)

def machine : Lab → Turing.TM2.Stmt Γu Lab Sv
  | .p1 => Turing.TM2.Stmt.pop true popF
      (Turing.TM2.Stmt.branch (fun v => v.1)
        (Turing.TM2.Stmt.push false (fun _ => ())
          (Turing.TM2.Stmt.load (setB false) (Turing.TM2.Stmt.goto (fun _ => Lab.p1))))
        (Turing.TM2.Stmt.pop false popF
          (Turing.TM2.Stmt.branch (fun v => v.1)
            (Turing.TM2.Stmt.push true (fun _ => ())
              (Turing.TM2.Stmt.load (setB false) (Turing.TM2.Stmt.goto (fun _ => Lab.p2))))
            (Turing.TM2.Stmt.push true (fun _ => ())
              (Turing.TM2.Stmt.load (setB true) (Turing.TM2.Stmt.goto (fun _ => Lab.p1)))))))
  | .p2 => Turing.TM2.Stmt.pop false popF
      (Turing.TM2.Stmt.branch (fun v => v.1)
        (Turing.TM2.Stmt.push true (fun _ => ())
          (Turing.TM2.Stmt.load (setB false) (Turing.TM2.Stmt.goto (fun _ => Lab.p2))))
        (Turing.TM2.Stmt.push true (fun _ => ())
          (Turing.TM2.Stmt.load (setB true) (Turing.TM2.Stmt.goto (fun _ => Lab.p1)))))

def cf (s : Lab × ℕ × ℕ × Bool) : Turing.TM2.Cfg Γu Lab Sv :=
  ⟨some s.1, (false, s.2.2.2), fun k => List.replicate (cond k s.2.1 s.2.2.1) ()⟩

def nxt : Lab × ℕ × ℕ × Bool → Lab × ℕ × ℕ × Bool
  | (.p1, a+1, b, _) => (.p1, a, b+1, false)
  | (.p1, 0, b+1, _) => (.p2, 1, b, false)
  | (.p1, 0, 0, _) => (.p1, 1, 0, true)
  | (.p2, a, b+1, _) => (.p2, a+1, b, false)
  | (.p2, a, 0, _) => (.p1, a+1, 0, true)

theorem cfg_eq {l : Option Lab} {v : Sv} {S T : ∀ k, List (Γu k)} (h : ∀ k, S k = T k) :
    (⟨l, v, S⟩ : Turing.TM2.Cfg Γu Lab Sv) = ⟨l, v, T⟩ := by
  rw [funext h]

theorem step_cf (s : Lab × ℕ × ℕ × Bool) :
    Turing.TM2.step machine (cf s) = some (cf (nxt s)) := by
  obtain ⟨l, a, b, o⟩ := s
  cases l <;> cases a <;> cases b <;>
    exact congrArg some (cfg_eq (fun k => by cases k <;> rfl))

def s0 : Lab × ℕ × ℕ × Bool := (Lab.p1, 0, 0, true)

theorem iterB (j : ℕ) : ∀ a b, nxt^[j] (Lab.p1, a + j, b, false) = (Lab.p1, a, b + j, false) := by
  induction j with
  | zero => intro a b; rfl
  | succ j ih =>
    intro a b
    rw [Function.iterate_succ_apply]
    have h : nxt (Lab.p1, a + (j+1), b, false) = (Lab.p1, a + j, b + 1, false) := rfl
    rw [h, ih a (b+1), show b + 1 + j = b + (j+1) by omega]

theorem iterC (j : ℕ) : ∀ a b, nxt^[j] (Lab.p2, a, b + j, false) = (Lab.p2, a + j, b, false) := by
  induction j with
  | zero => intro a b; rfl
  | succ j ih =>
    intro a b
    rw [Function.iterate_succ_apply]
    have h : nxt (Lab.p2, a, b + (j+1), false) = (Lab.p2, a + 1, b + j, false) := rfl
    rw [h, ih (a+1) b, show a + 1 + j = a + (j+1) by omega]

theorem mid2 (m : ℕ) : nxt^[m + 2] (Lab.p1, m+1, 0, true) = (Lab.p2, 1, m, false) := by
  rw [show m + 2 = 1 + (m + 1) by omega, Function.iterate_add_apply, Function.iterate_add_apply]
  have h1 : nxt^[1] (Lab.p1, m+1, 0, true) = (Lab.p1, m, 1, false) := rfl
  have h2 : nxt^[m] (Lab.p1, m, 1, false) = (Lab.p1, 0, m+1, false) := by
    have := iterB m 0 1
    rwa [Nat.zero_add, Nat.add_comm 1 m] at this
  have h3 : nxt^[1] (Lab.p1, 0, m+1, false) = (Lab.p2, 1, m, false) := rfl
  rw [h1, h2, h3]

theorem iterD (k : ℕ) : nxt^[2*k+1] (Lab.p1, k, 0, true) = (Lab.p1, k+1, 0, true) := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [show 2*(m+1)+1 = 1 + (m + (m+2)) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, mid2]
    have h3 : nxt^[m] (Lab.p2, 1, m, false) = (Lab.p2, m+1, 0, false) := by
      have := iterC m 1 0
      rwa [Nat.zero_add, Nat.add_comm 1 m] at this
    have h4 : nxt^[1] (Lab.p2, m+1, 0, false) = (Lab.p1, m+1+1, 0, true) := rfl
    rw [h3, h4]

theorem iterA (k : ℕ) : nxt^[k*k] s0 = (Lab.p1, k, 0, true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show (k+1)*(k+1) = (2*k+1) + k*k by ring, Function.iterate_add_apply, ih, iterD]

theorem iterE1 (m i : ℕ) (h : i ≤ m) : (nxt^[i+1] (Lab.p1, m+1, 0, true)).2.2.2 = false := by
  rw [Function.iterate_add_apply]
  have h1 : nxt^[1] (Lab.p1, m+1, 0, true) = (Lab.p1, m, 1, false) := rfl
  rw [h1]
  have := iterB i (m - i) 1
  rw [show m - i + i = m by omega] at this
  exact congrArg (fun s : Lab × ℕ × ℕ × Bool => s.2.2.2) this

theorem iterE2 (m i : ℕ) (h : i ≤ m) :
    (nxt^[i + (m+2)] (Lab.p1, m+1, 0, true)).2.2.2 = false := by
  rw [Function.iterate_add_apply, mid2]
  have := iterC i 1 (m - i)
  rw [show m - i + i = m by omega] at this
  exact congrArg (fun s : Lab × ℕ × ℕ × Bool => s.2.2.2) this

theorem iterE (k j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 2*k) :
    (nxt^[j] (Lab.p1, k, 0, true)).2.2.2 = false := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  by_cases hj : j ≤ m + 1
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact iterE1 m i (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + (m + 2) := ⟨j - (m+2), by omega⟩
    exact iterE2 m i (by omega)

theorem exists_sqrt (n : ℕ) : ∃ s, s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  induction n with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨s, h1, h2⟩ := ih
    have e1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    have e2 : (s + 1 + 1) * (s + 1 + 1) = s * s + 4 * s + 4 := by ring
    by_cases h : n + 1 < (s + 1) * (s + 1)
    · exact ⟨s, by omega, h⟩
    · exact ⟨s + 1, by omega, by omega⟩

def dig (n : ℕ) : Bool := (nxt^[n+1] s0).2.2.2

theorem dig_sq (k : ℕ) : dig (k*k + 2*k) = true := by
  have h := iterA (k+1)
  rw [show (k+1)*(k+1) = k*k + 2*k + 1 by ring] at h
  exact congrArg (fun s : Lab × ℕ × ℕ × Bool => s.2.2.2) h

theorem dig_ns (n : ℕ) (h : ∀ k, n ≠ k*k + 2*k) : dig n = false := by
  obtain ⟨s, h1, h2⟩ := exists_sqrt (n+1)
  have e1 : (s+1)*(s+1) = s*s + 2*s + 1 := by ring
  obtain ⟨j, hj⟩ : ∃ j, n + 1 = j + s*s := ⟨n + 1 - s*s, by omega⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    cases s with
    | zero => simp at hj
    | succ t =>
      apply h t
      have e : (t+1)*(t+1) = t*t + 2*t + 1 := by ring
      omega
  have hj2 : j ≤ 2*s := by omega
  show (nxt^[n+1] s0).2.2.2 = false
  rw [hj, Function.iterate_add_apply, iterA]
  exact iterE s j (by omega) hj2

def dSeq (n : ℕ) : Fin 2 := if dig n then 1 else 0

def outF (v : Sv) : Fin 2 := if v.2 then 1 else 0

theorem dSeq_rt : RealTimeComputableSeq 2 dSeq := by
  refine ⟨Bool, inferInstance, inferInstance, Γu, fun _ => inferInstanceAs (Fintype Unit),
    Lab, inferInstance, Sv, inferInstance, machine, Lab.p1, (false, true), outF,
    fun n => cf (nxt^[n] s0), ?_, ?_⟩
  · exact cfg_eq (fun k => by cases k <;> rfl)
  · intro n
    refine ⟨?_, rfl⟩
    show Turing.TM2.step machine (cf (nxt^[n] s0)) = some (cf (nxt^[n+1] s0))
    rw [step_cf, Function.iterate_succ_apply']

theorem half_pow_le_one (t : ℕ) : (1/2:ℝ)^t ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    have : (0:ℝ) ≤ (1/2)^t := by positivity
    nlinarith

theorem half_pow_le {i j : ℕ} (h : i ≤ j) : (1/2:ℝ)^j ≤ (1/2)^i := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h1 := half_pow_le_one t
  have h2 : (0:ℝ) ≤ (1/2)^i := by positivity
  nlinarith

theorem summable_half (m : ℕ → ℕ) (hm : ∀ k, k ≤ m k) :
    Summable (fun k => (1/2:ℝ)^(m k)) :=
  Summable.of_nonneg_of_le (fun k => by positivity) (fun k => half_pow_le (hm k))
    summable_geometric_two

theorem two_half (c : ℕ) : (2:ℝ)^c * (1/2)^c = 1 := by
  rw [← mul_pow]; norm_num

theorem my_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    generalize 2 ^ n = t at ih ⊢
    omega

theorem squareSum_eq : squareSum = ∑' k : ℕ, (1/2:ℝ)^(k*k) := by
  unfold squareSum
  simp only [sq]

theorem theta_split :
    (∑' k : ℕ, (1/2:ℝ)^(k*k)) = 1 + ∑' k : ℕ, (1/2:ℝ)^((k+1)*(k+1)) := by
  have hs : Summable (fun k : ℕ => (1/2:ℝ)^(k*k)) := summable_half (fun k => k*k) Nat.le_mul_self
  first
  | rw [Summable.tsum_eq_zero_add hs]
  | rw [tsum_eq_zero_add hs]
  norm_num

theorem r_lt_one : (∑' k : ℕ, (1/2:ℝ)^((k+1)*(k+1))) < 1 := by
  have hs : Summable (fun k : ℕ => (1/2:ℝ)^((k+1)*(k+1))) :=
    summable_half (fun k => (k+1)*(k+1)) (fun k => le_trans (Nat.le_succ k) (Nat.le_mul_self _))
  have hg : HasSum (fun k : ℕ => (1/2:ℝ)^(k+1)) 1 := by
    have h := hasSum_geometric_two.mul_left (1/2:ℝ)
    have e1 : (fun k : ℕ => (1/2:ℝ)^(k+1)) = fun i : ℕ => 1/2 * (1/2:ℝ)^i := by
      funext k; ring
    have e2 : (1/2:ℝ) * 2 = 1 := by norm_num
    rw [e2] at h
    rw [e1]; exact h
  have hle : (fun k : ℕ => (1/2:ℝ)^((k+1)*(k+1))) ≤ fun k => (1/2:ℝ)^(k+1) :=
    fun k => half_pow_le (Nat.le_mul_self _)
  have hlt : (1/2:ℝ)^((1+1)*(1+1)) < (1/2)^(1+1) := by norm_num
  exact hasSum_lt hle hlt hs.hasSum hg

theorem fract_theta : Int.fract squareSum = ∑' k : ℕ, (1/2:ℝ)^((k+1)*(k+1)) := by
  rw [squareSum_eq, theta_split, Int.fract_eq_iff]
  refine ⟨tsum_nonneg (fun k => by positivity), r_lt_one, 1, ?_⟩
  first
  | (norm_num; done)
  | (push_cast; ring)
  | simp

def sqIdx (k : ℕ) : ℕ := k*k + 2*k

theorem sqIdx_inj : Function.Injective sqIdx := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro k
  show k*k + 2*k < (k+1)*(k+1) + 2*(k+1)
  have e : (k+1)*(k+1) = k*k + 2*k + 1 := by ring
  omega

def fS (n : ℕ) : ℝ := ((dSeq n : ℕ) : ℝ) / ((2:ℕ):ℝ) ^ (n + 1)

theorem fS_comp : fS ∘ sqIdx = fun k : ℕ => (1/2:ℝ)^((k+1)*(k+1)) := by
  funext k
  have h1 : dSeq (sqIdx k) = 1 := by
    have h := dig_sq k
    unfold dSeq sqIdx
    rw [h]
    all_goals rfl
  show fS (sqIdx k) = (1/2:ℝ)^((k+1)*(k+1))
  unfold fS
  rw [h1, show sqIdx k + 1 = (k+1)*(k+1) by unfold sqIdx; ring]
  first
  | (norm_num; done)
  | (simp; done)
  | (field_simp; done)

theorem fS_zero (n : ℕ) (hn : n ∉ Set.range sqIdx) : fS n = 0 := by
  have h : ∀ k, n ≠ k*k + 2*k := fun k hk => hn ⟨k, hk.symm⟩
  have h2 : dSeq n = 0 := by
    unfold dSeq
    rw [dig_ns n h]
    all_goals rfl
  unfold fS
  rw [h2]
  simp

theorem dSeq_sum : HasSum fS (Int.fract squareSum) := by
  rw [fract_theta]
  have hs : Summable (fun k : ℕ => (1/2:ℝ)^((k+1)*(k+1))) :=
    summable_half (fun k => (k+1)*(k+1)) (fun k => le_trans (Nat.le_succ k) (Nat.le_mul_self _))
  have h : HasSum (fS ∘ sqIdx) (∑' k : ℕ, (1/2:ℝ)^((k+1)*(k+1))) := by
    rw [fS_comp]; exact hs.hasSum
  exact (sqIdx_inj.hasSum_iff fS_zero).mp h

theorem not_rat : ¬ ∃ q : ℚ, (∑' k : ℕ, (1/2:ℝ)^(k*k)) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  obtain ⟨N, hN⟩ : ∃ N, q.den = N := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [← hN]
    first
    | exact q.pos
    | exact q.den_pos
    | exact Nat.pos_of_ne_zero q.den_nz
  have hN0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have hs : Summable (fun k : ℕ => (1/2:ℝ)^(k*k)) := summable_half (fun k => k*k) Nat.le_mul_self
  have hT : Summable (fun i : ℕ => (1/2:ℝ)^((i+(N+1))*(i+(N+1)))) :=
    summable_half (fun i => (i+(N+1))*(i+(N+1)))
      (fun i => le_trans (Nat.le_add_right i (N+1)) (Nat.le_mul_self _))
  have hsplit : (∑' k : ℕ, (1/2:ℝ)^(k*k)) =
      (∑ k ∈ Finset.range (N+1), (1/2:ℝ)^(k*k)) +
        ∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1))) := by
    first
    | exact (sum_add_tsum_nat_add (N+1) hs).symm
    | exact (hs.sum_add_tsum_nat_add (N+1)).symm
    | exact (Summable.sum_add_tsum_nat_add (N+1) hs).symm
    | exact (sum_add_tsum_nat_add' (N+1) hs).symm
  have hHint : (2:ℝ)^(N*N) * (∑ k ∈ Finset.range (N+1), (1/2:ℝ)^(k*k)) =
      ((∑ k ∈ Finset.range (N+1), 2^(N*N - k*k) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkk : k*k ≤ N*N := Nat.mul_le_mul hkN hkN
    have e : (2:ℝ)^(N*N) = 2^(N*N - k*k) * 2^(k*k) := by
      rw [← pow_add]; congr 1; omega
    rw [e, mul_assoc, two_half, mul_one]
    norm_cast
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, (2:ℝ)^(N*N) * (∑ k ∈ Finset.range (N+1), (1/2:ℝ)^(k*k)) = (Z:ℝ) :=
    ⟨_, hHint⟩
  have hTpos : (0:ℝ) < ∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1))) := by
    first
    | exact tsum_pos hT (fun i => by positivity) 0 (by positivity)
    | exact hT.tsum_pos (fun i => by positivity) 0 (by positivity)
  have hTb : (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1)))) ≤ (1/2:ℝ)^(N*N+2*N+1) * 2 := by
    have hle : ∀ i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1))) ≤ (1/2:ℝ)^(N*N+2*N+1) * (1/2)^i := by
      intro i
      rw [← pow_add]
      apply half_pow_le
      have e : (i+(N+1))*(i+(N+1)) = N*N + 2*N + 1 + i + (i*i + 2*i*N + i) := by ring
      omega
    have hg : Summable (fun i : ℕ => (1/2:ℝ)^(N*N+2*N+1) * (1/2)^i) :=
      summable_geometric_two.mul_left _
    calc (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1))))
        ≤ ∑' i : ℕ, (1/2:ℝ)^(N*N+2*N+1) * (1/2)^i := by
          first
          | exact tsum_le_tsum hle hT hg
          | exact Summable.tsum_le_tsum hle hT hg
          | exact hT.tsum_le_tsum hle hg
      _ = (1/2:ℝ)^(N*N+2*N+1) * 2 := by rw [tsum_mul_left, tsum_geometric_two]
  have hP : (0:ℝ) < 2^(N*N) := by positivity
  have hTle : (2:ℝ)^(N*N) * (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1)))) ≤ (1/2)^(2*N) := by
    calc (2:ℝ)^(N*N) * (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1))))
        ≤ 2^(N*N) * ((1/2:ℝ)^(N*N+2*N+1) * 2) := mul_le_mul_of_nonneg_left hTb hP.le
      _ = (1/2)^(2*N) := by
        rw [pow_add, pow_add]
        have := two_half (N*N)
        linear_combination (1/2:ℝ)^(2*N) * this
  have hA : (1/2:ℝ)^(2*N) * N < 1 := by
    have h1 : (N:ℝ) < 2^(2*N) := by
      have : N < 2^(2*N) := lt_of_le_of_lt (by omega : N ≤ 2*N) (my_lt_two_pow _)
      exact_mod_cast this
    have h2 : (0:ℝ) < (1/2)^(2*N) := by positivity
    calc (1/2:ℝ)^(2*N) * N < (1/2)^(2*N) * 2^(2*N) := mul_lt_mul_of_pos_left h1 h2
      _ = 1 := by rw [mul_comm]; exact two_half _
  have hq' : (∑' k : ℕ, (1/2:ℝ)^(k*k)) * (N:ℝ) = (q.num : ℝ) := by
    rw [hq, Rat.cast_def, hN]
    first
    | (field_simp; done)
    | exact div_mul_cancel₀ _ hN0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2^(N*N) * q.num - (Z:ℤ) * N := ⟨_, rfl⟩
  have key : (m:ℝ) = (2:ℝ)^(N*N) * (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1)))) * N := by
    rw [hm]
    push_cast
    linear_combination (-(2:ℝ)^(N*N)) * hq' + ((2:ℝ)^(N*N) * N) * hsplit + (N:ℝ) * hZ
  have hpos : (0:ℝ) < (2:ℝ)^(N*N) * (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1)))) * N :=
    mul_pos (mul_pos hP hTpos) hNr
  have hlt1 : (2:ℝ)^(N*N) * (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1)))) * N < 1 := by
    calc (2:ℝ)^(N*N) * (∑' i : ℕ, (1/2:ℝ)^((i+(N+1))*(i+(N+1)))) * N
        ≤ (1/2)^(2*N) * N := mul_le_mul_of_nonneg_right hTle (Nat.cast_nonneg N)
      _ < 1 := hA
  have h1' : (0:ℝ) < (m:ℝ) := by rw [key]; exact hpos
  have h2' : (m:ℝ) < 1 := by rw [key]; exact hlt1
  have h1 : (0:ℤ) < m := by exact_mod_cast h1'
  have h2 : m < 1 := by exact_mod_cast h2'
  omega

theorem main : Hypothesis → Result := by
  intro H
  have hrt : RealTimeComputableReal 2 squareSum := ⟨dSeq, dSeq_rt, dSeq_sum⟩
  rcases H 2 le_rfl squareSum hrt with ⟨q, hq⟩ | ht
  · exact (not_rat ⟨q, by rw [← squareSum_eq]; exact hq⟩).elim
  · exact ht
