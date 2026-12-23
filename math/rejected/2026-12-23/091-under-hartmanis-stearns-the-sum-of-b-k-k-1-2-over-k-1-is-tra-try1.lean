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
  ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2))

-- @@ Proof
abbrev Γu : Bool → Type := fun _ => Unit

def rtMachine : Bool → Turing.TM2.Stmt Γu Bool Bool := fun s =>
  Turing.TM2.Stmt.pop s (fun _ o => o.isSome)
    (Turing.TM2.Stmt.branch id
      (Turing.TM2.Stmt.push (!s) (fun _ => ())
        (Turing.TM2.Stmt.load (fun _ => false) (Turing.TM2.Stmt.goto (fun _ => s))))
      (Turing.TM2.Stmt.push (!s) (fun _ => ())
        (Turing.TM2.Stmt.load (fun _ => true) (Turing.TM2.Stmt.goto (fun _ => !s)))))

def rtCfg (s : Bool) (a c : ℕ) (v : Bool) : Turing.TM2.Cfg Γu Bool Bool :=
  ⟨some s, v, fun k => if k = s then List.replicate a () else List.replicate c ()⟩

theorem cfg_ext {c₁ c₂ : Turing.TM2.Cfg Γu Bool Bool} (h1 : c₁.l = c₂.l) (h2 : c₁.var = c₂.var)
    (h3 : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  obtain ⟨l₁, v₁, s₁⟩ := c₁
  obtain ⟨l₂, v₂, s₂⟩ := c₂
  have e1 : l₁ = l₂ := h1
  have e2 : v₁ = v₂ := h2
  have e3 : s₁ = s₂ := funext h3
  subst e1 e2 e3
  rfl

theorem step_succ (s : Bool) (a c : ℕ) (v : Bool) :
    Turing.TM2.step rtMachine (rtCfg s (a + 1) c v) = some (rtCfg s a (c + 1) false) := by
  cases s
  all_goals
    refine congrArg some (cfg_ext ?_ ?_ ?_)
    · rfl
    · rfl
    · intro k
      cases k <;> rfl

theorem step_zero (s : Bool) (c : ℕ) (v : Bool) :
    Turing.TM2.step rtMachine (rtCfg s 0 c v) = some (rtCfg (!s) (c + 1) 0 true) := by
  cases s
  all_goals
    refine congrArg some (cfg_ext ?_ ?_ ?_)
    · rfl
    · rfl
    · intro k
      cases k <;> rfl

def rtNext : Bool × ℕ × ℕ → Bool × ℕ × ℕ
  | (s, 0, c) => (!s, c + 1, 0)
  | (s, a + 1, c) => (s, a, c + 1)

def rtFlag : Bool × ℕ × ℕ → Bool
  | (_, 0, _) => true
  | (_, _ + 1, _) => false

def stt : ℕ → Bool × ℕ × ℕ
  | 0 => (false, 0, 0)
  | n + 1 => rtNext (stt n)

def rtVar : ℕ → Bool
  | 0 => false
  | n + 1 => rtFlag (stt n)

def runCfg (n : ℕ) : Turing.TM2.Cfg Γu Bool Bool :=
  rtCfg (stt n).1 (stt n).2.1 (stt n).2.2 (rtVar n)

theorem step_gen (x : Bool × ℕ × ℕ) (v : Bool) :
    Turing.TM2.step rtMachine (rtCfg x.1 x.2.1 x.2.2 v) =
      some (rtCfg (rtNext x).1 (rtNext x).2.1 (rtNext x).2.2 (rtFlag x)) := by
  obtain ⟨s, a, c⟩ := x
  cases a with
  | zero => exact step_zero s c v
  | succ a => exact step_succ s a c v

theorem run_step (n : ℕ) : Turing.TM2.step rtMachine (runCfg n) = some (runCfg (n + 1)) :=
  step_gen (stt n) (rtVar n)

theorem run_zero : runCfg 0 = (⟨some false, false, fun _ => []⟩ : Turing.TM2.Cfg Γu Bool Bool) := by
  refine cfg_ext ?_ ?_ ?_
  · rfl
  · rfl
  · intro k
    cases k <;> rfl

def rtDigit (n : ℕ) : ℕ := if rtFlag (stt n) then 1 else 0

def outF (b : ℕ) (hb : 2 ≤ b) (v : Bool) : Fin b :=
  ⟨if v then 1 else 0, by split <;> omega⟩

def digF (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : Fin b := outF b hb (rtFlag (stt n))

theorem rt_seq (b : ℕ) (hb : 2 ≤ b) : RealTimeComputableSeq b (digF b hb) :=
  ⟨Bool, inferInstance, inferInstance, Γu, fun _ => inferInstance, Bool, inferInstance,
    Bool, inferInstance, rtMachine, false, false, outF b hb, runCfg, run_zero,
    fun n => ⟨run_step n, rfl⟩⟩

def tp : ℕ → ℕ
  | 0 => 0
  | k + 1 => tp k + 1 + (k + 1)

theorem st_mid (k : ℕ) (s : Bool) (h : stt (tp k) = (s, 0, k)) :
    ∀ i, i ≤ k + 1 → stt (tp k + 1 + i) = (!s, k + 1 - i, i) := by
  intro i
  induction i with
  | zero =>
    intro _
    show rtNext (stt (tp k)) = (!s, k + 1 - 0, 0)
    rw [h]
    rfl
  | succ i ih =>
    intro hi
    show rtNext (stt (tp k + 1 + i)) = (!s, k + 1 - (i + 1), i + 1)
    rw [ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, k + 1 - i = j + 1 := ⟨k - i, by omega⟩
    rw [hj]
    show (!s, j, i + 1) = (!s, k + 1 - (i + 1), i + 1)
    rw [show k + 1 - (i + 1) = j by omega]

theorem st_p (k : ℕ) : ∃ s, stt (tp k) = (s, 0, k) := by
  induction k with
  | zero => exact ⟨false, rfl⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨!s, ?_⟩
    have h := st_mid k s hs (k + 1) le_rfl
    rw [Nat.sub_self] at h
    exact h

theorem digit_p (k : ℕ) : rtDigit (tp k) = 1 := by
  obtain ⟨s, hs⟩ := st_p k
  show (if rtFlag (stt (tp k)) = true then 1 else 0) = 1
  rw [hs]
  rfl

theorem digit_mid (k i : ℕ) (hi : i ≤ k) : rtDigit (tp k + 1 + i) = 0 := by
  obtain ⟨s, hs⟩ := st_p k
  have h := st_mid k s hs i (by omega)
  obtain ⟨j, hj⟩ : ∃ j, k + 1 - i = j + 1 := ⟨k - i, by omega⟩
  show (if rtFlag (stt (tp k + 1 + i)) = true then 1 else 0) = 0
  rw [h, hj]
  rfl

theorem digit_le (n : ℕ) : rtDigit n ≤ 1 := by
  show (if rtFlag (stt n) = true then 1 else 0) ≤ 1
  split <;> omega

theorem digit_one : rtDigit 1 = 0 := rfl

theorem cover (n : ℕ) : ∃ k, tp k ≤ n ∧ n < tp (k + 1) := by
  induction n with
  | zero => exact ⟨0, le_refl _, by show 0 < 0 + 1 + (0 + 1); omega⟩
  | succ n ih =>
    obtain ⟨k, h1, h2⟩ := ih
    by_cases h : n + 1 < tp (k + 1)
    · exact ⟨k, by omega, h⟩
    · refine ⟨k + 1, by omega, ?_⟩
      have e : tp (k + 1 + 1) = tp (k + 1) + 1 + (k + 1 + 1) := rfl
      omega

theorem digit_zero_of_not_range (n : ℕ) (hn : n ∉ Set.range tp) : rtDigit n = 0 := by
  obtain ⟨k, h1, h2⟩ := cover n
  have hne : n ≠ tp k := fun h => hn ⟨k, h.symm⟩
  have h2' : n < tp k + 1 + (k + 1) := h2
  have h := digit_mid k (n - tp k - 1) (by omega)
  rwa [show tp k + 1 + (n - tp k - 1) = n by omega] at h

theorem digit_gap (G : ℕ) :
    ∃ t, (∀ i, i < G → rtDigit (t + 1 + i) = 0) ∧ ∃ j, 0 < rtDigit (j + (t + 1 + G)) := by
  refine ⟨tp G, fun i hi => digit_mid G i (by omega), 1, ?_⟩
  have e : 1 + (tp G + 1 + G) = tp (G + 1) := by
    show _ = tp G + 1 + (G + 1)
    omega
  rw [e, digit_p]
  exact Nat.one_pos

theorem tp_injective : Function.Injective tp :=
  (strictMono_nat_of_lt_succ (fun k => by show tp k < tp k + 1 + (k + 1); omega)).injective

theorem tp_two (k : ℕ) : (k + 1) * (k + 2) = (tp k + 1) * 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (k + 1 + 1) * (k + 1 + 2) = (tp k + 1 + (k + 1) + 1) * 2
    nlinarith [ih]

theorem tp_tri (k : ℕ) : (k + 1) * (k + 2) / 2 = tp k + 1 :=
  Nat.div_eq_of_eq_mul_left (by norm_num) (tp_two k)

theorem hasSum_tri (b : ℕ) {y : ℝ}
    (hy : HasSum (fun n => (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1)) y) :
    HasSum (fun k : ℕ => (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2)) y := by
  have h := (Function.Injective.hasSum_iff tp_injective
    (fun n hn => by
      show (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1) = 0
      rw [digit_zero_of_not_range n hn]
      simp)).mpr hy
  convert h using 1
  funext k
  show (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2) = (rtDigit (tp k) : ℝ) / (b : ℝ) ^ (tp k + 1)
  rw [digit_p, tp_tri]
  simp

theorem lt_pow_aux (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : n < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith [ih, hb, Nat.zero_le (b ^ n)]

theorem scaled_partial_int (b : ℕ) (D : ℕ → ℕ) (hb0 : (b : ℝ) ≠ 0) (s : ℕ) :
    ∃ N : ℕ, (b : ℝ) ^ s * ∑ i ∈ Finset.range s, (D i : ℝ) / (b : ℝ) ^ (i + 1) = N := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨b * N + D s, ?_⟩
    rw [Finset.sum_range_succ]
    push_cast
    rw [← hN]
    first
      | (field_simp; ring)
      | field_simp

theorem irr_of_gaps (b : ℕ) (hb : 2 ≤ b) (D : ℕ → ℕ) (hD1 : ∀ n, D n ≤ 1) (y : ℝ)
    (hy : HasSum (fun n => (D n : ℝ) / (b : ℝ) ^ (n + 1)) y)
    (gap : ∀ G : ℕ, ∃ t, (∀ i, i < G → D (t + 1 + i) = 0) ∧ ∃ j, 0 < D (j + (t + 1 + G)))
    (q : ℕ) (hq : 0 < q) (m : ℤ) (hm : (q : ℝ) * y = m) : False := by
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hb0 : (b : ℝ) ≠ 0 := hbpos.ne'
  obtain ⟨G, hG⟩ : ∃ G : ℕ, 2 * q < b ^ G := ⟨2 * q, lt_pow_aux b hb (2 * q)⟩
  obtain ⟨t, hz, j, hj⟩ := gap G
  obtain ⟨T, hTdef⟩ : ∃ T, T = y - ∑ i ∈ Finset.range (t + 1 + G), (D i : ℝ) / (b : ℝ) ^ (i + 1) :=
    ⟨_, rfl⟩
  have hT : HasSum (fun n => (D (n + (t + 1 + G)) : ℝ) / (b : ℝ) ^ (n + (t + 1 + G) + 1)) T := by
    rw [hTdef]
    exact (hasSum_nat_add_iff' (t + 1 + G)).mpr hy
  have hTpos : 0 < T := by
    have hle0 : (fun _ : ℕ => (0 : ℝ)) ≤
        (fun n => (D (n + (t + 1 + G)) : ℝ) / (b : ℝ) ^ (n + (t + 1 + G) + 1)) := by
      intro n
      show (0 : ℝ) ≤ (D (n + (t + 1 + G)) : ℝ) / (b : ℝ) ^ (n + (t + 1 + G) + 1)
      positivity
    have hlt0 : (fun _ : ℕ => (0 : ℝ)) j <
        (fun n => (D (n + (t + 1 + G)) : ℝ) / (b : ℝ) ^ (n + (t + 1 + G) + 1)) j := by
      show (0 : ℝ) < (D (j + (t + 1 + G)) : ℝ) / (b : ℝ) ^ (j + (t + 1 + G) + 1)
      have hj' : (0 : ℝ) < (D (j + (t + 1 + G)) : ℝ) := by exact_mod_cast hj
      exact div_pos hj' (by positivity)
    exact hasSum_lt hle0 hlt0 hasSum_zero hT
  have hTle : T ≤ (1 / (b : ℝ) ^ (t + 1 + G + 1)) * 2 := by
    have hU : HasSum (fun n : ℕ => (1 / (b : ℝ) ^ (t + 1 + G + 1)) * (1 / 2 : ℝ) ^ n)
        ((1 / (b : ℝ) ^ (t + 1 + G + 1)) * 2) := hasSum_geometric_two.mul_left _
    refine hasSum_le (fun n => ?_) hT hU
    show (D (n + (t + 1 + G)) : ℝ) / (b : ℝ) ^ (n + (t + 1 + G) + 1)
        ≤ (1 / (b : ℝ) ^ (t + 1 + G + 1)) * (1 / 2 : ℝ) ^ n
    calc (D (n + (t + 1 + G)) : ℝ) / (b : ℝ) ^ (n + (t + 1 + G) + 1)
        ≤ 1 / (b : ℝ) ^ (n + (t + 1 + G) + 1) := by
          gcongr
          exact_mod_cast hD1 _
      _ = (1 / (b : ℝ) ^ (t + 1 + G + 1)) * (1 / (b : ℝ)) ^ n := by ring
      _ ≤ (1 / (b : ℝ) ^ (t + 1 + G + 1)) * (1 / 2 : ℝ) ^ n := by gcongr
  have hw : ∀ g, g ≤ G → ∑ i ∈ Finset.range (t + 1 + g), (D i : ℝ) / (b : ℝ) ^ (i + 1)
      = ∑ i ∈ Finset.range (t + 1), (D i : ℝ) / (b : ℝ) ^ (i + 1) := by
    intro g
    induction g with
    | zero => intro _; rfl
    | succ g ih =>
      intro hg
      rw [show t + 1 + (g + 1) = (t + 1 + g) + 1 from rfl, Finset.sum_range_succ, ih (by omega),
        hz g (by omega)]
      simp
  obtain ⟨N, hN⟩ := scaled_partial_int b D hb0 (t + 1)
  have hX : (q : ℝ) * (b : ℝ) ^ (t + 1) * T = ((m * (b : ℤ) ^ (t + 1) - q * N : ℤ) : ℝ) := by
    rw [hTdef, hw G le_rfl]
    push_cast
    rw [← hm, ← hN]
    ring
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) * (b : ℝ) ^ (t + 1) * T :=
    mul_pos (mul_pos hq' (pow_pos hbpos _)) hTpos
  have hG' : 2 * (q : ℝ) < (b : ℝ) ^ G := by exact_mod_cast hG
  have h4 : (b : ℝ) ^ G ≤ (b : ℝ) ^ (G + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos hbpos G]
  have h2 : (q : ℝ) * (b : ℝ) ^ (t + 1) * ((1 / (b : ℝ) ^ (t + 1 + G + 1)) * 2)
      = 2 * (q : ℝ) / (b : ℝ) ^ (G + 1) := by
    first
      | (field_simp; ring)
      | field_simp
  have h3 : 2 * (q : ℝ) / (b : ℝ) ^ (G + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hlt : (q : ℝ) * (b : ℝ) ^ (t + 1) * T < 1 := by
    have h1 : (q : ℝ) * (b : ℝ) ^ (t + 1) * T ≤
        (q : ℝ) * (b : ℝ) ^ (t + 1) * ((1 / (b : ℝ) ^ (t + 1 + G + 1)) * 2) :=
      mul_le_mul_of_nonneg_left hTle (by positivity)
    exact lt_of_le_of_lt h1 (by rw [h2]; exact h3)
  rw [hX] at hpos hlt
  have h0 : (0 : ℤ) < m * (b : ℤ) ^ (t + 1) - q * N := by exact_mod_cast hpos
  have h1 : m * (b : ℤ) ^ (t + 1) - q * N < 1 := by exact_mod_cast hlt
  generalize m * (b : ℤ) ^ (t + 1) - q * N = Z at h0 h1
  omega

theorem main : Hypothesis → Result := by
  intro H b hb
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    convert h using 1 <;> first | (funext n; ring) | norm_num
  have hle : ∀ n, (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    calc (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1) ≤ 1 / (b : ℝ) ^ (n + 1) := by
          gcongr
          exact_mod_cast digit_le n
      _ = (1 / (b : ℝ)) ^ (n + 1) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) := by gcongr
  have hsum : Summable (fun n => (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hg.summable
  obtain ⟨y, hy⟩ : ∃ y, HasSum (fun n => (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1)) y :=
    ⟨_, hsum.hasSum⟩
  have hy0 : 0 ≤ y := hy.nonneg (fun n => by positivity)
  have hy1 : y < 1 := by
    have hle' : (fun n => (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1)) ≤
        (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
      intro n
      exact hle n
    have hlt' : (fun n => (rtDigit n : ℝ) / (b : ℝ) ^ (n + 1)) 1 <
        (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
      show (rtDigit 1 : ℝ) / (b : ℝ) ^ (1 + 1) < (1 / 2 : ℝ) ^ (1 + 1)
      rw [digit_one]
      norm_num
    exact hasSum_lt hle' hlt' hy hg
  have hrt : RealTimeComputableReal b y := by
    refine ⟨digF b hb, rt_seq b hb, ?_⟩
    rw [Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
    exact hy
  have hirr : ¬ ∃ r : ℚ, y = (r : ℝ) := by
    rintro ⟨r, hr⟩
    have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have key : (r.den : ℝ) * y = (r.num : ℝ) := by
      rw [hr, Rat.cast_def]
      first
        | (field_simp; ring)
        | field_simp
    exact irr_of_gaps b hb rtDigit digit_le y hy digit_gap r.den
      (Nat.pos_of_ne_zero r.den_nz) r.num key
  have hY : (∑' k : ℕ, (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2)) = y :=
    (hasSum_tri b hy).tsum_eq
  rw [hY]
  rcases H b hb y hrt with h | h
  · exact absurd h hirr
  · exact h
