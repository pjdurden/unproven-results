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
  Transcendental ℚ (∑' m : ℕ, (1 / 2 : ℝ) ^ ((m + 1) * (m + 2) / 2))

-- @@ Proof
def P : ℕ → ℕ
  | 0 => 0
  | k + 1 => P k + k + 2

theorem P_strict : StrictMono P :=
  strictMono_nat_of_lt_succ (fun n => by show P n < P n + n + 2; omega)

theorem le_P (k : ℕ) : k ≤ P k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => show k + 1 ≤ P k + k + 2; omega

theorem P_gap (K n : ℕ) : P K + K + 2 + n ≤ P (n + (K + 1)) := by
  induction n with
  | zero =>
    have h : P (0 + (K + 1)) = P K + K + 2 := by
      rw [Nat.zero_add]
      try rfl
    omega
  | succ n ih =>
    have e : n + 1 + (K + 1) = (n + (K + 1)) + 1 := by omega
    have h : P (n + 1 + (K + 1)) = P (n + (K + 1)) + (n + (K + 1)) + 2 := by
      rw [e]
      try rfl
    omega

theorem two_P (m : ℕ) : 2 * (P m + 1) = (m + 1) * (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show 2 * (P m + m + 2 + 1) = (m + 1 + 1) * (m + 1 + 2)
    linarith

theorem expo (m : ℕ) : (m + 1) * (m + 2) / 2 = P m + 1 := by
  have h := two_P m
  exact Nat.div_eq_of_eq_mul_left (by norm_num) (by linarith)

theorem lt_two_pow' (n : ℕ) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [h]
    generalize 2 ^ (n + 1) = t at ih ⊢
    omega

abbrev Gam : Bool → Type := fun _ => Unit

def M (s : Bool) : Turing.TM2.Stmt Gam Bool Bool :=
  Turing.TM2.Stmt.pop s (fun _ o => o.isSome)
    (Turing.TM2.Stmt.push (!s) (fun _ => ())
      (Turing.TM2.Stmt.branch (fun v => v)
        (Turing.TM2.Stmt.goto (fun _ => s))
        (Turing.TM2.Stmt.goto (fun _ => !s))))

def cfgOf (s v : Bool) (a b : ℕ) : Turing.TM2.Cfg Gam Bool Bool :=
  ⟨some s, v, fun k => if k = s then List.replicate a () else List.replicate b ()⟩

theorem cfg_ext {c₁ c₂ : Turing.TM2.Cfg Gam Bool Bool} (h1 : c₁.l = c₂.l)
    (h2 : c₁.var = c₂.var) (h3 : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  obtain ⟨l₁, v₁, S₁⟩ := c₁
  obtain ⟨l₂, v₂, S₂⟩ := c₂
  have e1 : l₁ = l₂ := h1
  have e2 : v₁ = v₂ := h2
  have e3 : S₁ = S₂ := funext h3
  subst e1 e2 e3
  rfl

theorem stepA (s v : Bool) (a b : ℕ) :
    Turing.TM2.step M (cfgOf s v (a + 1) b) = some (cfgOf s true a (b + 1)) := by
  show some (Turing.TM2.stepAux (M s) v (cfgOf s v (a + 1) b).stk) = _
  congr 1
  apply cfg_ext
  · cases s <;> first | rfl | simp [Turing.TM2.stepAux, M, cfgOf, Function.update]
  · cases s <;> first | rfl | simp [Turing.TM2.stepAux, M, cfgOf, Function.update]
  · intro k
    cases s <;> cases k <;> first | rfl | simp [Turing.TM2.stepAux, M, cfgOf, Function.update]

theorem stepZ (s v : Bool) (b : ℕ) :
    Turing.TM2.step M (cfgOf s v 0 b) = some (cfgOf (!s) false (b + 1) 0) := by
  show some (Turing.TM2.stepAux (M s) v (cfgOf s v 0 b).stk) = _
  congr 1
  apply cfg_ext
  · cases s <;> first | rfl | simp [Turing.TM2.stepAux, M, cfgOf, Function.update]
  · cases s <;> first | rfl | simp [Turing.TM2.stepAux, M, cfgOf, Function.update]
  · intro k
    cases s <;> cases k <;> first | rfl | simp [Turing.TM2.stepAux, M, cfgOf, Function.update]

def nxt : Bool × Bool × ℕ × ℕ → Bool × Bool × ℕ × ℕ
  | (s, _, 0, b) => (!s, false, b + 1, 0)
  | (s, _, a + 1, b) => (s, true, a, b + 1)

def st : ℕ → Bool × Bool × ℕ × ℕ
  | 0 => (true, false, 0, 0)
  | n + 1 => nxt (st n)

def cfg (x : Bool × Bool × ℕ × ℕ) : Turing.TM2.Cfg Gam Bool Bool :=
  cfgOf x.1 x.2.1 x.2.2.1 x.2.2.2

theorem step_cfg (x : Bool × Bool × ℕ × ℕ) :
    Turing.TM2.step M (cfg x) = some (cfg (nxt x)) := by
  obtain ⟨s, v, a, b⟩ := x
  cases a with
  | zero => exact stepZ s v b
  | succ a => exact stepA s v a b

def cseq (n : ℕ) : Turing.TM2.Cfg Gam Bool Bool := cfg (st n)

def out (v : Bool) : Fin 2 := if v then 0 else 1

def dig (n : ℕ) : Fin 2 := out (cseq (n + 1)).var

theorem c0 : cseq 0 = ⟨some true, false, fun _ => []⟩ := by
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem dig_rt : RealTimeComputableSeq 2 dig :=
  ⟨Bool, inferInstance, inferInstance, Gam, fun _ => (inferInstance : Fintype Unit),
    Bool, inferInstance, Bool, inferInstance, M, true, false, out, cseq, c0,
    fun n => ⟨step_cfg (st n), rfl⟩⟩

theorem dig_eq (n : ℕ) : dig n = if (st n).2.2.1 = 0 then 1 else 0 := by
  show out (nxt (st n)).2.1 = _
  generalize st n = x
  obtain ⟨s, v, a, b⟩ := x
  cases a <;> first | rfl | simp [nxt, out]

theorem cls_step (n k : ℕ) (x : Bool × Bool × ℕ × ℕ)
    (hk : (n = P k ∧ x.2.2 = (0, k)) ∨
      (∃ j, j ≤ k ∧ n = P k + 1 + j ∧ x.2.2 = (k + 1 - j, j))) :
    ∃ k', (n + 1 = P k' ∧ (nxt x).2.2 = (0, k')) ∨
      (∃ j, j ≤ k' ∧ n + 1 = P k' + 1 + j ∧ (nxt x).2.2 = (k' + 1 - j, j)) := by
  obtain ⟨s, v, a, b⟩ := x
  rcases hk with ⟨hn, hab⟩ | ⟨j, hj, hn, hab⟩
  · have hab0 : (a, b) = (0, k) := hab
    have ha : a = 0 := congrArg Prod.fst hab0
    have hb : b = k := congrArg Prod.snd hab0
    subst ha
    refine ⟨k, Or.inr ⟨0, Nat.zero_le _, by omega, ?_⟩⟩
    show (b + 1, 0) = (k + 1 - 0, 0)
    rw [hb, Nat.sub_zero]
  · have hab0 : (a, b) = (k + 1 - j, j) := hab
    have ha : a = k + 1 - j := congrArg Prod.fst hab0
    have hb : b = j := congrArg Prod.snd hab0
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨k - j, by omega⟩
    rcases Nat.lt_or_ge j k with hjk | hjk
    · refine ⟨k, Or.inr ⟨j + 1, by omega, by omega, ?_⟩⟩
      show (a', b + 1) = (k + 1 - (j + 1), j + 1)
      have e1 : a' = k + 1 - (j + 1) := by omega
      rw [e1, hb]
    · refine ⟨k + 1, Or.inl ⟨?_, ?_⟩⟩
      · show n + 1 = P k + k + 2
        omega
      · show (a', b + 1) = (0, k + 1)
        have e1 : a' = 0 := by omega
        have e2 : b = k := by omega
        rw [e1, e2]

theorem classify (n : ℕ) : ∃ k, (n = P k ∧ (st n).2.2 = (0, k)) ∨
    (∃ j, j ≤ k ∧ n = P k + 1 + j ∧ (st n).2.2 = (k + 1 - j, j)) := by
  induction n with
  | zero => exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact cls_step n k (st n) hk

theorem a_zero_range (n : ℕ) (h : (st n).2.2.1 = 0) : n ∈ Set.range P := by
  obtain ⟨k, ⟨hn, _⟩ | ⟨j, hj, hn, hab⟩⟩ := classify n
  · exact ⟨k, hn.symm⟩
  · rw [hab] at h
    have h' : k + 1 - j = 0 := h
    omega

theorem a_P (k : ℕ) : (st (P k)).2.2.1 = 0 := by
  obtain ⟨k', ⟨_, hab⟩ | ⟨j, hj, hn, _⟩⟩ := classify (P k)
  · first | (rw [hab]; done) | simp [hab] | (rw [hab]; rfl)
  · exfalso
    rcases Nat.lt_or_ge k' k with h | h
    · have h1 : k' + 1 ≤ k := h
      have := P_strict.monotone h1
      have e : P (k' + 1) = P k' + k' + 2 := rfl
      omega
    · have := P_strict.monotone h
      omega

theorem dig_P (k : ℕ) : dig (P k) = 1 := by
  rw [dig_eq, if_pos (a_P k)]

theorem dig_notP (n : ℕ) (hn : n ∉ Set.range P) : dig n = 0 := by
  rw [dig_eq, if_neg (fun h0 => hn (a_zero_range n h0))]

def lac (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (P k + 1)

def X : ℝ := ∑' m : ℕ, lac m

theorem lac_pos (k : ℕ) : 0 < lac k := by
  unfold lac; positivity

theorem half_pow_le_one (r : ℕ) : (1 / 2 : ℝ) ^ r ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem half_pow_anti {m n : ℕ} (h : m ≤ n) : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  exact mul_le_of_le_one_right h0 (half_pow_le_one r)

theorem lac_le (k : ℕ) : lac k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold lac
  exact half_pow_anti (by have := le_P k; omega)

theorem summable_lac : Summable lac :=
  Summable.of_nonneg_of_le (fun k => (lac_pos k).le)
    (fun k => (lac_le k).trans (half_pow_anti (Nat.le_succ k)))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem hasSum_X : HasSum lac X := summable_lac.hasSum

theorem hgeo : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (1 / 2)
  convert h using 1 <;> first | (funext k; ring) | norm_num

theorem X_nonneg : 0 ≤ X := tsum_nonneg (fun k => (lac_pos k).le)

theorem X_lt_one : X < 1 := by
  have hi : lac 1 < (1 / 2 : ℝ) ^ (1 + 1) := by
    first
    | (unfold lac; show (1 / 2 : ℝ) ^ (2 + 1) < (1 / 2) ^ (1 + 1); norm_num)
    | norm_num [lac, P]
  exact hasSum_lt (Pi.le_def.2 fun k => lac_le k) hi hasSum_X hgeo

theorem fract_X : Int.fract X = X := Int.fract_eq_self.2 ⟨X_nonneg, X_lt_one⟩

theorem hsum_machine :
    HasSum (fun n => ((dig n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (n + 1)) (Int.fract X) := by
  rw [fract_X]
  refine (P_strict.injective.hasSum_iff ?_).1 ?_
  · intro n hn
    simp [dig_notP n hn]
  · convert hasSum_X using 1
    funext k
    simp only [Function.comp_apply]
    rw [dig_P k]
    unfold lac
    first
    | (simp; done)
    | (simp [one_div_pow]; done)
    | (norm_num [one_div_pow]; done)
    | (rw [one_div_pow]; norm_num)

theorem sum_int (K : ℕ) : (2 : ℝ) ^ (P K + 1) * ∑ i ∈ Finset.range (K + 1), lac i =
    ((∑ i ∈ Finset.range (K + 1), 2 ^ (P K - P i) : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hiK : P i ≤ P K := P_strict.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hiK
  rw [hr, Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat]
  unfold lac
  have h2 : (2 : ℝ) ^ (P i + 1) * (1 / 2) ^ (P i + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ (P i + r + 1) * (1 / 2) ^ (P i + 1)
      = (2 ^ (P i + 1) * (1 / 2) ^ (P i + 1)) * 2 ^ r := by ring
    _ = 2 ^ r := by rw [h2, one_mul]

theorem term_bound (K n : ℕ) :
    (2 : ℝ) ^ (P K + 1) * lac (n + (K + 1)) ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2) ^ (n + 1) := by
  have hgap : P K + 1 + (K + 1 + (n + 1)) ≤ P (n + (K + 1)) + 1 := by
    have := P_gap K n; omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hgap
  unfold lac
  rw [hr]
  have h2 : (2 : ℝ) ^ (P K + 1) * (1 / 2) ^ (P K + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ (P K + 1) * (1 / 2) ^ (P K + 1 + (K + 1 + (n + 1)) + r)
      = (2 ^ (P K + 1) * (1 / 2) ^ (P K + 1)) *
          ((1 / 2) ^ (K + 1) * (1 / 2) ^ (n + 1) * (1 / 2) ^ r) := by ring
    _ = (1 / 2) ^ (K + 1) * (1 / 2) ^ (n + 1) * (1 / 2) ^ r := by rw [h2, one_mul]
    _ ≤ (1 / 2) ^ (K + 1) * (1 / 2) ^ (n + 1) * 1 :=
        mul_le_mul_of_nonneg_left (half_pow_le_one r) (by positivity)
    _ = (1 / 2) ^ (K + 1) * (1 / 2) ^ (n + 1) := mul_one _

theorem no_rat (Q : ℕ) (Z : ℤ) (hQ : 0 < Q) (h : (Q : ℝ) * X = Z) : False := by
  have htail : HasSum (fun n => lac (n + (Q + 1)))
      (X - ∑ i ∈ Finset.range (Q + 1), lac i) :=
    (hasSum_nat_add_iff' (Q + 1)).2 hasSum_X
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      (2 : ℝ) ^ (P Q + 1) * ∑ i ∈ Finset.range (Q + 1), lac i = N := ⟨_, sum_int Q⟩
  have hT0 : 0 < X - ∑ i ∈ Finset.range (Q + 1), lac i :=
    lt_of_lt_of_le (lac_pos (0 + (Q + 1)))
      (le_hasSum htail 0 (fun j _ => (lac_pos _).le))
  have hTb : (2 : ℝ) ^ (P Q + 1) * (X - ∑ i ∈ Finset.range (Q + 1), lac i)
      ≤ (1 / 2 : ℝ) ^ (Q + 1) * 1 :=
    hasSum_le (fun n => term_bound Q n) (htail.mul_left ((2 : ℝ) ^ (P Q + 1)))
      (hgeo.mul_left ((1 / 2 : ℝ) ^ (Q + 1)))
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (w : ℝ) =
      (Q : ℝ) * ((2 : ℝ) ^ (P Q + 1) * (X - ∑ i ∈ Finset.range (Q + 1), lac i)) :=
    ⟨(2 : ℤ) ^ (P Q + 1) * Z - (Q : ℤ) * (N : ℤ), by
      push_cast
      linear_combination (-(2 : ℝ) ^ (P Q + 1)) * h + (Q : ℝ) * hN⟩
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : (0 : ℝ) < w := by
    rw [hw]
    exact mul_pos hQpos (mul_pos (by positivity) hT0)
  have h2 : (w : ℝ) < 1 := by
    rw [hw]
    have hQr : (Q : ℝ) < 2 ^ (Q + 1) := by exact_mod_cast lt_two_pow' Q
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have hhalf : (2 : ℝ) ^ (Q + 1) * (1 / 2) ^ (Q + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (Q : ℝ) * ((2 : ℝ) ^ (P Q + 1) * (X - ∑ i ∈ Finset.range (Q + 1), lac i))
        ≤ (Q : ℝ) * ((1 / 2 : ℝ) ^ (Q + 1) * 1) := mul_le_mul_of_nonneg_left hTb hQ0
      _ < 2 ^ (Q + 1) * ((1 / 2 : ℝ) ^ (Q + 1) * 1) :=
          mul_lt_mul_of_pos_right hQr (by positivity)
      _ = 1 := by rw [mul_one, hhalf]
  have h1' : 0 < w := by exact_mod_cast h1
  have h2' : w < 1 := by exact_mod_cast h2
  omega

theorem hQx_of (q : ℚ) (hq : X = (q : ℝ)) : (q.den : ℝ) * X = (q.num : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  rw [hq]
  first
  | (rw [Rat.cast_def]; field_simp; done)
  | (rw [Rat.cast_def]; field_simp; ring)
  | (exact_mod_cast Rat.den_mul_eq_num q)
  | (rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q)

theorem X_eq : (∑' m : ℕ, (1 / 2 : ℝ) ^ ((m + 1) * (m + 2) / 2)) = X := by
  unfold X
  exact tsum_congr (fun m => by unfold lac; rw [expo m])

theorem main : Hypothesis → Result := by
  intro H
  rcases H 2 le_rfl X ⟨dig, dig_rt, hsum_machine⟩ with ⟨q, hq⟩ | ht
  · exfalso
    exact no_rat q.den q.num (Nat.pos_of_ne_zero q.den_nz) (hQx_of q hq)
  · unfold Result
    rw [X_eq]
    exact ht
