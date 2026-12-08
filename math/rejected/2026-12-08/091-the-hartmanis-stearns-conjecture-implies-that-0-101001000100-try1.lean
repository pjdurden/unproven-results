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
open Classical in
/-- The `n`-th binary digit of `theta`: it is `1` exactly when `2n = k(k+3)` for some `k`,
i.e. at positions `0, 2, 5, 9, 14, ...`. -/
noncomputable def triDigit (n : ℕ) : ℕ := if ∃ k : ℕ, 2 * n = k * (k + 3) then 1 else 0

/-- `theta = 0.1010010001000010..._2 = Σ_{j ≥ 1} 2^(-j(j+1)/2)`. -/
noncomputable def theta : ℝ := ∑' n : ℕ, (triDigit n : ℝ) / 2 ^ (n + 1)

def Result : Prop := Transcendental ℚ theta

-- @@ Proof
abbrev Gm : Bool → Type := fun _ => Unit
abbrev Sm : Type := Bool × Bool

def popStep (k : Bool) : Turing.TM2.Stmt Gm Unit Sm :=
  Turing.TM2.Stmt.pop k (fun v o => (v.1, o.isNone))
    (Turing.TM2.Stmt.branch (fun v => v.2)
      (Turing.TM2.Stmt.push (!k) (fun _ => ())
        (Turing.TM2.Stmt.load (fun v => (!v.1, v.2)) (Turing.TM2.Stmt.goto fun _ => ())))
      (Turing.TM2.Stmt.push (!k) (fun _ => ()) (Turing.TM2.Stmt.goto fun _ => ())))

def Mm : Unit → Turing.TM2.Stmt Gm Unit Sm := fun _ =>
  Turing.TM2.Stmt.branch (fun v => v.1) (popStep true) (popStep false)

def outF (v : Sm) : Fin 2 := if v.2 then 1 else 0

def cfgOf (s o : Bool) (a b : ℕ) : Turing.TM2.Cfg Gm Unit Sm :=
  ⟨some (), (s, o), fun k => if k = s then List.replicate a () else List.replicate b ()⟩

def traj : ℕ → Turing.TM2.Cfg Gm Unit Sm
  | 0 => ⟨some (), (true, false), fun _ => []⟩
  | n + 1 => (Turing.TM2.step Mm (traj n)).getD (traj n)

def digM (n : ℕ) : Fin 2 := outF (traj (n + 1)).var

theorem wcfg_ext {c c' : Turing.TM2.Cfg Gm Unit Sm} (h1 : c.l = c'.l) (h2 : c.var = c'.var)
    (h3 : ∀ k, c.stk k = c'.stk k) : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  change l = l' at h1
  change v = v' at h2
  change ∀ k, S k = S' k at h3
  have h4 : S = S' := funext h3
  subst h1 h2 h4
  rfl

theorem wstep_some (v : Sm) (S : ∀ k, List (Gm k)) :
    Turing.TM2.step Mm ⟨some (), v, S⟩ = some (Turing.TM2.stepAux (Mm ()) v S) := rfl

theorem wstep_pos (s o : Bool) (a b : ℕ) :
    Turing.TM2.step Mm (cfgOf s o (a + 1) b) = some (cfgOf s false a (b + 1)) := by
  unfold cfgOf
  rw [wstep_some]
  congr 1
  apply wcfg_ext
  · cases s <;> rfl
  · cases s <;> rfl
  · intro k
    cases s <;> cases k <;> rfl

theorem wstep_zero (s o : Bool) (b : ℕ) :
    Turing.TM2.step Mm (cfgOf s o 0 b) = some (cfgOf (!s) true (b + 1) 0) := by
  unfold cfgOf
  rw [wstep_some]
  congr 1
  apply wcfg_ext
  · cases s <;> rfl
  · cases s <;> rfl
  · intro k
    cases s <;> cases k <;> rfl

theorem traj_zero : traj 0 = cfgOf true false 0 0 := by
  apply wcfg_ext
  · rfl
  · rfl
  · intro k
    cases k <;> rfl

theorem traj_pos {n : ℕ} {s o : Bool} {a b : ℕ} (h : traj n = cfgOf s o (a + 1) b) :
    traj (n + 1) = cfgOf s false a (b + 1) := by
  show (Turing.TM2.step Mm (traj n)).getD (traj n) = _
  rw [h, wstep_pos, Option.getD_some]

theorem traj_zz {n : ℕ} {s o : Bool} {b : ℕ} (h : traj n = cfgOf s o 0 b) :
    traj (n + 1) = cfgOf (!s) true (b + 1) 0 := by
  show (Turing.TM2.step Mm (traj n)).getD (traj n) = _
  rw [h, wstep_zero, Option.getD_some]

theorem traj_form (n : ℕ) : ∃ s o a b, traj n = cfgOf s o a b := by
  induction n with
  | zero => exact ⟨true, false, 0, 0, traj_zero⟩
  | succ n ih =>
    obtain ⟨s, o, a, b, h⟩ := ih
    cases a with
    | zero => exact ⟨!s, true, b + 1, 0, traj_zz h⟩
    | succ a => exact ⟨s, false, a, b + 1, traj_pos h⟩

theorem traj_step (n : ℕ) : Turing.TM2.step Mm (traj n) = some (traj (n + 1)) := by
  obtain ⟨s, o, a, b, h⟩ := traj_form n
  cases a with
  | zero => rw [traj_zz h, h, wstep_zero]
  | succ a => rw [traj_pos h, h, wstep_pos]

theorem var2_of {c : Turing.TM2.Cfg Gm Unit Sm} {s o : Bool} {a b : ℕ}
    (h : c = cfgOf s o a b) : c.var.2 = o := by
  subst h
  rfl

theorem rt_run (m : ℕ) : ∀ (n : ℕ) (s o : Bool) (b : ℕ), traj n = cfgOf s o m b →
    (∀ i, i < m → (traj (n + i + 1)).var.2 = false) ∧
      traj (n + m + 1) = cfgOf (!s) true (b + m + 1) 0 := by
  induction m with
  | zero =>
    intro n s o b h
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    simp only [Nat.add_zero]
    exact traj_zz h
  | succ m ih =>
    intro n s o b h
    have h1 := traj_pos h
    obtain ⟨hz, hend⟩ := ih (n + 1) s false (b + 1) h1
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · exact var2_of h1
      · rw [show n + (i + 1) + 1 = n + 1 + i + 1 by omega]
        exact hz i (by omega)
    · rw [show n + (m + 1) + 1 = n + 1 + m + 1 by omega, hend,
        show b + 1 + m + 1 = b + (m + 1) + 1 by omega]

def stT : ℕ → ℕ
  | 0 => 0
  | k + 1 => stT k + k + 1

theorem rt_start (k : ℕ) : ∃ s o, traj (stT k) = cfgOf s o k 0 := by
  induction k with
  | zero => exact ⟨true, false, traj_zero⟩
  | succ k ih =>
    obtain ⟨s, o, h⟩ := ih
    refine ⟨!s, true, ?_⟩
    have hr := (rt_run k (stT k) s o 0 h).2
    rw [Nat.zero_add] at hr
    exact hr

theorem rt_phase (k : ℕ) : (∀ i, i < k → (traj (stT k + i + 1)).var.2 = false) ∧
    (traj (stT k + k + 1)).var.2 = true := by
  obtain ⟨s, o, h⟩ := rt_start k
  have hr := rt_run k (stT k) s o 0 h
  exact ⟨hr.1, var2_of hr.2⟩

theorem stT_mono {a b : ℕ} (h : a ≤ b) : stT a ≤ stT b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
    show stT a ≤ stT (a + j) + (a + j) + 1
    omega

theorem rt_cover (n : ℕ) : ∃ k i, i ≤ k ∧ n = stT k + i := by
  induction n with
  | zero => exact ⟨0, 0, le_refl _, rfl⟩
  | succ n ih =>
    obtain ⟨k, i, hik, rfl⟩ := ih
    rcases Nat.lt_or_ge i k with h | h
    · exact ⟨k, i + 1, h, by omega⟩
    · refine ⟨k + 1, 0, Nat.zero_le _, ?_⟩
      show stT k + i + 1 = stT k + k + 1 + 0
      omega

theorem rt_not_peak {k i : ℕ} (h : i < k) : ¬ ∃ k', stT k + i = stT k' + k' := by
  rintro ⟨k', hk'⟩
  rcases lt_trichotomy k' k with hlt | heq | hgt
  · have h1 := stT_mono (show k' + 1 ≤ k by omega)
    have e : stT (k' + 1) = stT k' + k' + 1 := rfl
    omega
  · rw [heq] at hk'
    omega
  · have h1 := stT_mono (show k + 1 ≤ k' by omega)
    have e : stT (k + 1) = stT k + k + 1 := rfl
    omega

theorem st_two (k : ℕ) : 2 * stT k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 2 * (stT k + k + 1) = (k + 1) * (k + 1 + 1)
    rw [show 2 * (stT k + k + 1) = 2 * stT k + 2 * k + 2 by ring, ih]
    ring

theorem peak_eq (k : ℕ) : 2 * (stT k + k) = k * (k + 3) := by
  rw [show 2 * (stT k + k) = 2 * stT k + 2 * k by ring, st_two]
  ring

theorem tri_iff (n : ℕ) : (∃ k : ℕ, 2 * n = k * (k + 3)) ↔ ∃ k, n = stT k + k := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := peak_eq k
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, peak_eq k⟩

theorem triDigit_pos (k : ℕ) : triDigit (stT k + k) = 1 := by
  unfold triDigit
  rw [if_pos ((tri_iff _).mpr ⟨k, rfl⟩)]

theorem triDigit_zero {k i : ℕ} (h : i < k) : triDigit (stT k + i) = 0 := by
  unfold triDigit
  rw [if_neg (fun hc => rt_not_peak h ((tri_iff _).mp hc))]

theorem triDigit_le (n : ℕ) : triDigit n ≤ 1 := by
  unfold triDigit
  split_ifs <;> omega

theorem dig_val (n : ℕ) : ((digM n : Fin 2) : ℕ) = triDigit n := by
  obtain ⟨k, i, hik, rfl⟩ := rt_cover n
  rcases hik.lt_or_eq with h | h
  · rw [triDigit_zero h]
    have h0 := (rt_phase k).1 i h
    simp [digM, outF, h0]
  · rw [h, triDigit_pos]
    have h1 := (rt_phase k).2
    simp [digM, outF, h1]

theorem my_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have := my_lt_two_pow n
    rw [pow_succ]
    omega

theorem wgeo_le (g : ℕ → ℕ) (hg : ∀ n, g n ≤ 1) (M n : ℕ) :
    (g (n + M) : ℝ) / 2 ^ (n + M + 1) ≤ 1 / 2 ^ M / 2 / 2 ^ n := by
  have h1 : (g (n + M) : ℝ) ≤ 1 := by exact_mod_cast hg (n + M)
  have h2 : (1:ℝ) / 2 ^ M / 2 / 2 ^ n = 1 / 2 ^ (n + M + 1) := by
    rw [div_div, div_div]
    congr 1
    ring
  rw [h2]
  gcongr

theorem wgeo_le0 (g : ℕ → ℕ) (hg : ∀ n, g n ≤ 1) (n : ℕ) :
    (g n : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 / 2 ^ n := by
  have h1 : (g n : ℝ) ≤ 1 := by exact_mod_cast hg n
  have h2 : (1:ℝ) / 2 / 2 ^ n = 1 / 2 ^ (n + 1) := by
    rw [div_div]
    congr 1
    ring
  rw [h2]
  gcongr

theorem irr_of_runs (g : ℕ → ℕ) (hg : ∀ n, g n ≤ 1)
    (hrun : ∀ L, ∃ N, (∀ i, i < L → g (N + i) = 0) ∧ g (N + L) = 1)
    (x : ℝ) (hx : HasSum (fun n => (g n : ℝ) / 2 ^ (n + 1)) x) :
    ¬ ∃ r : ℚ, x = r := by
  rintro ⟨r, hr⟩
  have hq0 : (0:ℝ) < r.den := by exact_mod_cast Nat.pos_of_ne_zero r.den_nz
  have hden : (r.den : ℝ) ≠ 0 := hq0.ne'
  have hint : ∀ n : ℕ, ∃ z : ℤ,
      (r.den : ℝ) * 2 ^ n * (x - ∑ i ∈ Finset.range n, (g i : ℝ) / 2 ^ (i + 1)) = z := by
    intro n
    induction n with
    | zero =>
      refine ⟨r.num, ?_⟩
      rw [Finset.sum_range_zero, pow_zero, sub_zero, mul_one, hr, Rat.cast_def]
      field_simp <;> ring
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨2 * z - (r.den : ℤ) * (g n : ℤ), ?_⟩
      have h2 : ((2:ℝ) ^ (n + 1)) * ((g n : ℝ) / 2 ^ (n + 1)) = g n := by
        field_simp <;> ring
      rw [Finset.sum_range_succ]
      have e : (r.den : ℝ) * 2 ^ (n + 1) *
            (x - (∑ i ∈ Finset.range n, (g i : ℝ) / 2 ^ (i + 1) + (g n : ℝ) / 2 ^ (n + 1)))
          = 2 * ((r.den : ℝ) * 2 ^ n * (x - ∑ i ∈ Finset.range n, (g i : ℝ) / 2 ^ (i + 1)))
            - r.den * ((2:ℝ) ^ (n + 1) * ((g n : ℝ) / 2 ^ (n + 1))) := by ring
      rw [e, h2, hz]
      push_cast <;> ring
  obtain ⟨N, hzero, hone⟩ := hrun r.den
  obtain ⟨z, hz⟩ := hint N
  have hsplit : ∑ i ∈ Finset.range (N + r.den), (g i : ℝ) / 2 ^ (i + 1)
      = ∑ i ∈ Finset.range N, (g i : ℝ) / 2 ^ (i + 1) := by
    rw [Finset.sum_range_add]
    have h0 : ∑ i ∈ Finset.range r.den, (g (N + i) : ℝ) / 2 ^ (N + i + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero i (Finset.mem_range.mp hi)]
      simp
    rw [h0, add_zero]
  have htail : HasSum (fun n => (g (n + (N + r.den)) : ℝ) / 2 ^ (n + (N + r.den) + 1))
      (x - ∑ i ∈ Finset.range N, (g i : ℝ) / 2 ^ (i + 1)) := by
    rw [← hsplit]
    have key := (hasSum_nat_add_iff' (N + r.den)).mpr hx
    exact key
  set t := x - ∑ i ∈ Finset.range N, (g i : ℝ) / 2 ^ (i + 1) with ht
  have hpos : 0 < t := by
    have h1 : (g (0 + (N + r.den)) : ℝ) / 2 ^ (0 + (N + r.den) + 1) ≤ t :=
      le_hasSum htail 0 (fun j _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
    have h2 : (0:ℝ) < (g (0 + (N + r.den)) : ℝ) / 2 ^ (0 + (N + r.den) + 1) := by
      rw [Nat.zero_add, hone, Nat.cast_one]
      positivity
    linarith
  have hup : t ≤ 1 / 2 ^ (N + r.den) :=
    hasSum_le (fun n => wgeo_le g hg (N + r.den) n) htail (hasSum_geometric_two' _)
  have hlt : (r.den : ℝ) < 2 ^ r.den := by exact_mod_cast my_lt_two_pow r.den
  have h2N : (0:ℝ) < 2 ^ N := by positivity
  have hA : 0 < (2:ℝ) ^ N * t := mul_pos h2N hpos
  have key : t * 2 ^ (N + r.den) ≤ 1 := by
    have hp : (0:ℝ) < 2 ^ (N + r.den) := by positivity
    calc t * 2 ^ (N + r.den) ≤ 1 / 2 ^ (N + r.den) * 2 ^ (N + r.den) :=
          mul_le_mul_of_nonneg_right hup hp.le
      _ = 1 := by field_simp
  have hz0 : (0:ℝ) < z := by
    rw [← hz]
    exact mul_pos (mul_pos hq0 h2N) hpos
  have hz1 : (z:ℝ) < 1 := by
    rw [← hz]
    calc (r.den : ℝ) * 2 ^ N * t = r.den * (2 ^ N * t) := by ring
      _ < 2 ^ r.den * (2 ^ N * t) := mul_lt_mul_of_pos_right hlt hA
      _ = t * 2 ^ (N + r.den) := by rw [pow_add]; ring
      _ ≤ 1 := key
  have a1 : (0:ℤ) < z := by exact_mod_cast hz0
  have a2 : z < 1 := by exact_mod_cast hz1
  omega

theorem main : Hypothesis → Result := by
  intro hH
  have hsum : Summable (fun n => (triDigit n : ℝ) / 2 ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => wgeo_le0 triDigit triDigit_le n) (hasSum_geometric_two' 1).summable
  have hθ : HasSum (fun n => (triDigit n : ℝ) / 2 ^ (n + 1)) theta := hsum.hasSum
  have hrun : ∀ L, ∃ N, (∀ i, i < L → triDigit (N + i) = 0) ∧ triDigit (N + L) = 1 :=
    fun L => ⟨stT L, fun i hi => triDigit_zero hi, triDigit_pos L⟩
  have hirr := irr_of_runs triDigit triDigit_le hrun theta hθ
  have h0 : 0 ≤ theta := HasSum.nonneg (fun n => by positivity) hθ
  have h1 : theta ≤ 1 :=
    hasSum_le (fun n => wgeo_le0 triDigit triDigit_le n) hθ (hasSum_geometric_two' 1)
  have h1' : theta < 1 := by
    refine lt_of_le_of_ne h1 ?_
    intro h
    exact hirr ⟨1, by simp [h]⟩
  have hfr : Int.fract theta = theta := by
    show theta - (⌊theta⌋ : ℝ) = theta
    rw [Int.floor_eq_zero_iff.mpr (Set.mem_Ico.mpr ⟨h0, h1'⟩)]
    simp
  have hseq : RealTimeComputableSeq 2 digM :=
    ⟨Bool, inferInstance, inferInstance, Gm, fun _ => inferInstance, Unit, inferInstance,
      Sm, inferInstance, Mm, (), (true, false), outF, traj, rfl,
      fun n => ⟨traj_step n, rfl⟩⟩
  have hfun : (fun n => ((digM n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1))
      = fun n => (triDigit n : ℝ) / 2 ^ (n + 1) := by
    funext n
    rw [dig_val n]
    norm_num
  have hreal : RealTimeComputableReal 2 theta := by
    refine ⟨digM, hseq, ?_⟩
    rw [hfr, hfun]
    exact hθ
  rcases hH 2 le_rfl theta hreal with hq | ht
  · exact absurd hq hirr
  · exact ht
