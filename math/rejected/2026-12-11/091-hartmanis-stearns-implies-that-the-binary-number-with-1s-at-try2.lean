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
/-- The binary number with digit 1 exactly at the pentagonal places `m(3m-1)/2`, `m ≥ 1`
(written with `m = k + 1`): `1/2 + 1/2^5 + 1/2^12 + 1/2^22 + ...`. -/
def Result : Prop :=
  Transcendental ℚ (∑' k : ℕ, (1 / 2 : ℝ) ^ ((k + 1) * (3 * k + 2) / 2))

-- @@ Proof
open Turing

abbrev PΓ : Bool → Type := fun _ => Unit

def pM (p : Bool) : TM2.Stmt PΓ Bool (Fin 2) :=
  TM2.Stmt.pop p (fun _ o => if o.isSome then 0 else 1)
    (TM2.Stmt.branch (fun v => decide (v = 0))
      (TM2.Stmt.push (!p) (fun _ => ()) (TM2.Stmt.goto (fun _ => p)))
      (TM2.Stmt.push (!p) (fun _ => ()) (TM2.Stmt.push (!p) (fun _ => ())
        (TM2.Stmt.push (!p) (fun _ => ()) (TM2.Stmt.goto (fun _ => !p))))))

def pcfg (p : Bool) (v : Fin 2) (a b : ℕ) : TM2.Cfg PΓ Bool (Fin 2) :=
  ⟨some p, v, fun q => if q = p then List.replicate a () else List.replicate b ()⟩

def pc : ℕ → TM2.Cfg PΓ Bool (Fin 2)
  | 0 => ⟨some true, 0, fun _ => []⟩
  | n + 1 => (TM2.step pM (pc n)).getD (pc n)

theorem pc_succ (n : ℕ) (x : TM2.Cfg PΓ Bool (Fin 2)) (h : TM2.step pM (pc n) = some x) :
    pc (n + 1) = x := by
  show (TM2.step pM (pc n)).getD (pc n) = x
  rw [h]
  rfl

theorem pc_zero : pc 0 = pcfg true 0 0 0 := by
  apply congrArg (TM2.Cfg.mk _ _); funext q; cases q <;> rfl

theorem step_succ (p : Bool) (v : Fin 2) (a b : ℕ) :
    TM2.step pM (pcfg p v (a + 1) b) = some (pcfg p 0 a (b + 1)) := by
  cases p <;>
  (apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q; cases q <;> rfl)

theorem step_one (p : Bool) (v : Fin 2) (b : ℕ) :
    TM2.step pM (pcfg p v 0 b) = some (pcfg (!p) 1 (b + 3) 0) := by
  cases p <;>
  (apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q; cases q <;> rfl)

theorem reach (n : ℕ) : ∃ p v a b, pc n = pcfg p v a b := by
  induction n with
  | zero => exact ⟨true, 0, 0, 0, pc_zero⟩
  | succ n ih =>
    obtain ⟨p, v, a, b, h⟩ := ih
    cases a with
    | zero => exact ⟨!p, 1, b + 3, 0, pc_succ n _ (by rw [h]; exact step_one p v b)⟩
    | succ a => exact ⟨p, 0, a, b + 1, pc_succ n _ (by rw [h]; exact step_succ p v a b)⟩

theorem step_pc (n : ℕ) : TM2.step pM (pc n) = some (pc (n + 1)) := by
  obtain ⟨p, v, a, b, h⟩ := reach n
  cases a with
  | zero =>
    have hs : TM2.step pM (pc n) = some (pcfg (!p) 1 (b + 3) 0) := by
      rw [h]; exact step_one p v b
    rw [pc_succ n _ hs]; exact hs
  | succ a =>
    have hs : TM2.step pM (pc n) = some (pcfg p 0 a (b + 1)) := by
      rw [h]; exact step_succ p v a b
    rw [pc_succ n _ hs]; exact hs

theorem runZ (p : Bool) (a : ℕ) : ∀ j n v b, pc n = pcfg p v (a + j + 1) b →
    pc (n + j + 1) = pcfg p 0 a (b + j + 1) := by
  intro j
  induction j with
  | zero =>
    intro n v b h
    exact pc_succ n _ (by rw [h]; exact step_succ p v a b)
  | succ j ih =>
    intro n v b h
    have h1 : pc (n + 1) = pcfg p 0 (a + j + 1) (b + 1) :=
      pc_succ n _ (by rw [h]; exact step_succ p v (a + j + 1) b)
    have h2 := ih (n + 1) 0 (b + 1) h1
    rw [show n + (j + 1) + 1 = n + 1 + j + 1 by omega, h2,
      show b + 1 + j + 1 = b + (j + 1) + 1 by omega]

theorem cycle (k n : ℕ) (p : Bool) (h : pc n = pcfg p 1 (3 * (k + 1)) 0) :
    pc (n + 3 * (k + 1) + 1) = pcfg (!p) 1 (3 * (k + 2)) 0 := by
  have e : 3 * (k + 1) = 0 + (3 * k + 2) + 1 := by omega
  rw [e] at h
  have h2 := runZ p 0 (3 * k + 2) n 1 0 h
  have h3 : n + 3 * (k + 1) + 1 = n + (3 * k + 2) + 1 + 1 := by omega
  rw [h3]
  apply pc_succ
  rw [h2, step_one]
  have e2 : 0 + (3 * k + 2) + 1 + 3 = 3 * (k + 2) := by omega
  rw [e2]

def pe : ℕ → ℕ
  | 0 => 0
  | k + 1 => pe k + 3 * (k + 1) + 1

theorem sched : ∀ k, ∃ p, pc (pe k + 1) = pcfg p 1 (3 * (k + 1)) 0
  | 0 => ⟨false, pc_succ 0 _ (by rw [pc_zero]; exact step_one true 0 0)⟩
  | k + 1 => by
    obtain ⟨p, h⟩ := sched k
    refine ⟨!p, ?_⟩
    have e : pe (k + 1) + 1 = pe k + 1 + 3 * (k + 1) + 1 := by
      show pe k + 3 * (k + 1) + 1 + 1 = _
      omega
    rw [e]
    exact cycle k _ p h

theorem inrun (k : ℕ) (p : Bool) (h : pc (pe k + 1) = pcfg p 1 (3 * (k + 1)) 0) (j : ℕ)
    (hj : j < 3 * (k + 1)) : (pc (pe k + 1 + j + 1)).var = 0 := by
  have e : 3 * (k + 1) = (3 * (k + 1) - j - 1) + j + 1 := by omega
  rw [e] at h
  exact (congrArg TM2.Cfg.var (runZ p _ j _ _ _ h)).trans rfl

theorem decomp (n : ℕ) : ∃ k j, j ≤ 3 * (k + 1) ∧ n = pe k + j := by
  induction n with
  | zero => exact ⟨0, 0, by omega, rfl⟩
  | succ n ih =>
    obtain ⟨k, j, hj, rfl⟩ := ih
    by_cases h : j < 3 * (k + 1)
    · exact ⟨k, j + 1, by omega, by omega⟩
    · refine ⟨k + 1, 0, by omega, ?_⟩
      show pe k + j + 1 = pe k + 3 * (k + 1) + 1 + 0
      omega

def dg (n : ℕ) : Fin 2 := (pc (n + 1)).var

theorem dg_rt : RealTimeComputableSeq 2 dg :=
  ⟨Bool, inferInstance, inferInstance, PΓ, fun _ => inferInstance, Bool, inferInstance,
    Fin 2, inferInstance, pM, true, 0, id, pc, rfl, fun n => ⟨step_pc n, rfl⟩⟩

theorem dg_P (k : ℕ) : dg (pe k) = 1 := by
  obtain ⟨p, hp⟩ := sched k
  exact (congrArg TM2.Cfg.var hp).trans rfl

theorem dg_off (n : ℕ) (hn : n ∉ Set.range pe) : dg n = 0 := by
  obtain ⟨k, j, hj, rfl⟩ := decomp n
  cases j with
  | zero => exact (hn ⟨k, rfl⟩).elim
  | succ j =>
    obtain ⟨p, hp⟩ := sched k
    have h := inrun k p hp j (by omega)
    show (pc (pe k + (j + 1) + 1)).var = 0
    rw [show pe k + (j + 1) + 1 = pe k + 1 + j + 1 by omega]
    exact h

theorem pe_mono : StrictMono pe :=
  strictMono_nat_of_lt_succ (fun k => by show pe k < pe k + 3 * (k + 1) + 1; omega)

theorem pe_ge (K : ℕ) : ∀ k, pe K + k ≤ pe (k + K)
  | 0 => by simp
  | k + 1 => by
    have ih := pe_ge K k
    rw [show k + 1 + K = (k + K) + 1 by omega]
    show pe K + (k + 1) ≤ pe (k + K) + 3 * (k + K + 1) + 1
    omega

theorem pe_two : ∀ k, (k + 1) * (3 * k + 2) = (pe k + 1) * 2
  | 0 => rfl
  | k + 1 => by
    have ih := pe_two k
    show (k + 1 + 1) * (3 * (k + 1) + 2) = (pe k + 3 * (k + 1) + 1 + 1) * 2
    nlinarith [ih]

theorem expo_eq (k : ℕ) : (k + 1) * (3 * k + 2) / 2 = pe k + 1 :=
  Nat.div_eq_of_eq_mul_left (by norm_num) (pe_two k)

theorem half_pow_anti (m : ℕ) : ∀ t, (1 / 2 : ℝ) ^ (m + t) ≤ (1 / 2 : ℝ) ^ m
  | 0 => by simp
  | t + 1 => by
    have ih := half_pow_anti m t
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + t) := by positivity
    rw [show m + (t + 1) = (m + t) + 1 from rfl, pow_succ]
    linarith

theorem half_pow_le {m n : ℕ} (h : m ≤ n) : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  exact half_pow_anti m t

theorem my_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have := my_lt_two_pow n
    rw [pow_succ]; omega

theorem hgeo : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  convert h using 1
  all_goals first | (funext k; ring) | norm_num

def FT (K k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (pe (k + K) + 1)

def sT (K : ℕ) : ℝ := ∑' k, FT K k

theorem FT_summable (K : ℕ) : Summable (FT K) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_geometric_two
  · unfold FT; positivity
  · unfold FT; exact half_pow_le (by have := pe_ge K k; omega)

theorem hsT (K : ℕ) : HasSum (FT K) (sT K) := (FT_summable K).hasSum

theorem sT_succ (K : ℕ) : sT K = (1 / 2 : ℝ) ^ (pe K + 1) + sT (K + 1) := by
  have h : HasSum (fun n => FT K (n + 1)) (sT K - ∑ i ∈ Finset.range 1, FT K i) :=
    (hasSum_nat_add_iff' 1).mpr (hsT K)
  have e : (fun n => FT K (n + 1)) = FT (K + 1) := by
    funext n
    unfold FT
    rw [show n + 1 + K = n + (K + 1) by omega]
  rw [e, Finset.sum_range_one] at h
  have h2 := h.unique (hsT (K + 1))
  have h3 : FT K 0 = (1 / 2 : ℝ) ^ (pe K + 1) := by
    unfold FT; rw [Nat.zero_add]
  linarith

theorem sT_le (K : ℕ) : sT K ≤ (1 / 2 : ℝ) ^ pe K := by
  have hg : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ pe K * (1 / 2 : ℝ) ^ (k + 1))
      ((1 / 2 : ℝ) ^ pe K * 1) := hgeo.mul_left _
  rw [mul_one] at hg
  refine hasSum_le (fun k => ?_) (hsT K) hg
  show FT K k ≤ (1 / 2 : ℝ) ^ pe K * (1 / 2 : ℝ) ^ (k + 1)
  rw [← pow_add]
  unfold FT
  exact half_pow_le (by have := pe_ge K k; omega)

theorem sT_pos (K : ℕ) : 0 < sT K := by
  have h := le_hasSum (hsT K) 0 (fun j _ => by unfold FT; positivity)
  have h0 : 0 < FT K 0 := by unfold FT; positivity
  linarith

theorem sT_int : ∀ K, ∃ z : ℤ, (2 : ℝ) ^ pe K * sT 0 = z + (2 : ℝ) ^ pe K * sT K
  | 0 => ⟨0, by simp⟩
  | K + 1 => by
    obtain ⟨z, hz⟩ := sT_int K
    refine ⟨2 ^ (3 * K + 4) * z + 2 ^ (3 * K + 3), ?_⟩
    have hP : pe (K + 1) = pe K + (3 * K + 4) := by
      show pe K + 3 * (K + 1) + 1 = _
      omega
    have key : (2 : ℝ) ^ pe K * (1 / 2 : ℝ) ^ (pe K + 1) = 1 / 2 := by
      rw [pow_succ (1 / 2 : ℝ) (pe K), ← mul_assoc, ← mul_pow]; norm_num
    have hs1 := sT_succ K
    rw [hP, pow_add (2 : ℝ) (pe K) (3 * K + 4)]
    push_cast
    linear_combination (2 : ℝ) ^ (3 * K + 4) * hz
      + (2 : ℝ) ^ (3 * K + 4) * (2 : ℝ) ^ pe K * hs1 + (2 : ℝ) ^ (3 * K + 4) * key

theorem y_eq : (∑' k : ℕ, (1 / 2 : ℝ) ^ ((k + 1) * (3 * k + 2) / 2)) = sT 0 := by
  unfold sT
  refine tsum_congr (fun k => ?_)
  unfold FT
  have h0 : pe (k + 0) = pe k := rfl
  rw [h0, expo_eq]

def fd (n : ℕ) : ℝ := ((dg n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)

theorem fd_hasSum : HasSum fd (sT 0) := by
  have hinj : Function.Injective pe := pe_mono.injective
  have hoff : ∀ n, n ∉ Set.range pe → fd n = 0 := by
    intro n hn
    unfold fd
    simp [dg_off n hn]
  have hcomp : fd ∘ pe = FT 0 := by
    funext k
    show fd (pe k) = FT 0 k
    unfold fd FT
    rw [dg_P]
    simp
  exact (hinj.hasSum_iff hoff).mp (by rw [hcomp]; exact hsT 0)

theorem sT_bounds : 0 ≤ sT 0 ∧ sT 0 < 1 := by
  refine ⟨(sT_pos 0).le, ?_⟩
  have h1 : sT 1 ≤ (1 / 2 : ℝ) ^ pe 1 := sT_le 1
  have h2 : sT 0 = (1 / 2 : ℝ) ^ (pe 0 + 1) + sT 1 := sT_succ 0
  have hP0 : pe 0 = 0 := rfl
  have hP1 : pe 1 = 4 := rfl
  have e1 : (1 / 2 : ℝ) ^ (pe 0 + 1) = 1 / 2 := by rw [hP0]; norm_num
  have e2 : (1 / 2 : ℝ) ^ pe 1 = 1 / 16 := by rw [hP1]; norm_num
  rw [e1] at h2
  rw [e2] at h1
  linarith

theorem sT_irr (q : ℚ) : sT 0 ≠ (q : ℝ) := by
  intro hq
  have hm0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdpos : (0 : ℝ) < q.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hm : (q.den : ℝ) * (q : ℝ) = q.num := by
    rw [Rat.cast_def]; field_simp
  obtain ⟨z, hz⟩ := sT_int q.den
  have hs1 := sT_succ q.den
  have key : (2 : ℝ) ^ pe q.den * (1 / 2 : ℝ) ^ (pe q.den + 1) = 1 / 2 := by
    rw [pow_succ (1 / 2 : ℝ) (pe q.den), ← mul_assoc, ← mul_pow]; norm_num
  have key2 : (2 : ℝ) ^ pe q.den * (1 / 2 : ℝ) ^ pe q.den = 1 := by
    rw [← mul_pow]; norm_num
  have hP : pe (q.den + 1) = pe q.den + (3 * q.den + 4) := by
    show pe q.den + 3 * (q.den + 1) + 1 = _
    omega
  have he_pos : 0 < (2 : ℝ) ^ pe q.den * sT (q.den + 1) :=
    mul_pos (by positivity) (sT_pos _)
  have he_le : (2 : ℝ) ^ pe q.den * sT (q.den + 1) ≤ (1 / 2 : ℝ) ^ (3 * q.den + 4) := by
    calc (2 : ℝ) ^ pe q.den * sT (q.den + 1) ≤ (2 : ℝ) ^ pe q.den * (1 / 2 : ℝ) ^ pe (q.den + 1) :=
          mul_le_mul_of_nonneg_left (sT_le _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (3 * q.den + 4) := by
          rw [hP, pow_add (1 / 2 : ℝ) (pe q.den) (3 * q.den + 4), ← mul_assoc, key2, one_mul]
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = 2 * 2 ^ pe q.den * q.num - 2 * (q.den : ℤ) * z - q.den :=
    ⟨_, rfl⟩
  have hWe : (W : ℝ) = 2 * (q.den : ℝ) * ((2 : ℝ) ^ pe q.den * sT (q.den + 1)) := by
    rw [hW]
    push_cast
    linear_combination (-2 * (2 : ℝ) ^ pe q.den) * hm
      + (-2 * (q.den : ℝ) * (2 : ℝ) ^ pe q.den) * hq + (2 * (q.den : ℝ)) * hz
      + (2 * (q.den : ℝ) * (2 : ℝ) ^ pe q.den) * hs1 + (2 * (q.den : ℝ)) * key
  have hlt : 2 * (q.den : ℝ) * ((2 : ℝ) ^ pe q.den * sT (q.den + 1)) < 1 := by
    have h1 : (q.den : ℝ) < 2 ^ q.den := by exact_mod_cast my_lt_two_pow q.den
    have h2 : (1 / 2 : ℝ) ^ (3 * q.den + 4) ≤ (1 / 2 : ℝ) ^ q.den * (1 / 2) := by
      rw [← pow_succ]; exact half_pow_le (by omega)
    have h3 : (2 : ℝ) ^ q.den * (1 / 2 : ℝ) ^ q.den = 1 := by rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ q.den := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (he_le.trans h2) (by positivity : (0 : ℝ) ≤ 2 * q.den),
      mul_lt_mul_of_pos_right h1 hp]
  have h0 : (0 : ℤ) < W := by
    have : (0 : ℝ) < (W : ℝ) := by
      rw [hWe]; exact mul_pos (mul_pos (by norm_num) hdpos) he_pos
    exact_mod_cast this
  have h1 : W < 1 := by
    have : (W : ℝ) < 1 := by rw [hWe]; exact hlt
    exact_mod_cast this
  omega

theorem main : Hypothesis → Result := by
  intro hyp
  have hrt : RealTimeComputableReal 2 (sT 0) := by
    refine ⟨dg, dg_rt, ?_⟩
    rw [Int.fract_eq_self.mpr sT_bounds]
    rw [Nat.cast_ofNat]; exact fd_hasSum
  rcases hyp 2 le_rfl (sT 0) hrt with ⟨q, hq⟩ | ht
  · exact absurd hq (sT_irr q)
  · unfold Result
    rw [y_eq]
    exact ht
