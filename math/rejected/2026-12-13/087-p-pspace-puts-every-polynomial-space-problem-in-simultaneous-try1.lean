-- @@ Hyp
/-- Total work space of a TM2 configuration: the sum of the lengths of all its stacks. -/
def cfgSize (tm : Turing.FinTM2) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) : ℕ :=
  ∑ k ∈ @Finset.univ tm.K tm.kFin, (c.stk k).length

/-- `f` is a decision problem in P: a Mathlib finite TM2 machine computes it in polynomial
time. Inputs are binary strings, encoded as themselves; the output bit `b` is encoded as `[b]`. -/
def InP (f : List Bool → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (fun b : Bool => [b]) f)

/-- `f` is a decision problem in PSPACE: some finite TM2 machine halts on every input with
output `[f a]`, and every configuration on its run uses at most polynomially many stack
cells, measured in the input length. -/
def InPSPACE (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)])) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

/-- P = PSPACE. It is already known that P ⊆ PSPACE, so the open claim is the reverse
inclusion: every problem solvable in polynomial space is solvable in polynomial time. -/
def Hypothesis : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP f

-- @@ Stmt
/-- `f` is decided by one finite TM2 machine that simultaneously halts within polynomially
many steps and uses polynomially many stack cells in every configuration of its run. -/
def InTISP (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (q.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

/-- Every polynomial-space decision problem is decidable in simultaneous polynomial time
and polynomial space. -/
def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InTISP f

-- @@ Proof
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem size_update_le {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) (d : ℕ)
    (h : l.length ≤ (S k).length + d) :
    ∑ j, (Function.update S k l j).length ≤ ∑ j, (S j).length + d := by
  calc ∑ j, (Function.update S k l j).length
      ≤ ∑ j, ((S j).length + if j = k then d else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = k
        · subst hj; simp [h]
        · simp [hj]
    _ = ∑ j, (S j).length + d := by simp [Finset.sum_add_distrib]

theorem size_stepAux {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      ∑ k, ((Turing.TM2.stepAux q v S).stk k).length ≤ ∑ k, (S k).length + pushes q := by
  induction q with
  | push k f q ih =>
    intro v S
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := size_update_le S k (f v :: S k) 1 (by simp)
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | peek k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ S
  | pop k f q ih =>
    intro v S
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := size_update_le S k (S k).tail 0 (by rw [List.length_tail]; omega)
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | load a q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    have h3 := le_max_left (pushes q₁) (pushes q₂)
    have h4 := le_max_right (pushes q₁) (pushes q₂)
    simp only [Turing.TM2.stepAux, pushes]
    cases p v <;> (try simp only [Bool.cond_true, Bool.cond_false]) <;> omega
  | goto l =>
    intro v S
    simp [Turing.TM2.stepAux, pushes]
  | halt =>
    intro v S
    simp [Turing.TM2.stepAux, pushes]

def maxPush (tm : Turing.FinTM2) : ℕ :=
  @Finset.sum tm.Λ ℕ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pushes (tm.m l))

theorem step_size (tm : Turing.FinTM2) (x y : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m x = some y) : cfgSize tm y ≤ cfgSize tm x + maxPush tm := by
  obtain ⟨l, v, S⟩ := x
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    letI : Fintype tm.K := tm.kFin
    have h1 := size_stepAux (tm.m l) v S
    have h2 : pushes (tm.m l) ≤ maxPush tm := by
      letI : Fintype tm.Λ := tm.ΛFin
      exact Finset.single_le_sum (f := fun l => pushes (tm.m l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    unfold cfgSize
    exact le_trans h1 (Nat.add_le_add_left h2 _)

theorem init_stk_len (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    (Turing.TM2.Cfg.stk (Turing.initList tm s) k).length
      = if k = tm.k₀ then s.length else 0 := by
  by_cases hk : k = tm.k₀
  · subst hk
    rw [if_pos rfl]
    simp only [Turing.initList]
    first
      | rfl
      | (rw [dif_pos rfl] <;> rfl)
      | simp
  · rw [if_neg hk]
    simp only [Turing.initList]
    first
      | rfl
      | (rw [dif_neg hk] <;> rfl)
      | simp [hk]

theorem init_size (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) ≤ s.length := by
  unfold cfgSize
  simp [init_stk_len]

theorem flip_bind_eq {α : Type} (f : α → Option α) (o : Option α) :
    flip bind f o = o.bind f := rfl

theorem iter_none {α : Type} (f : α → Option α) : ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', iter_none f n]; rfl

theorem iter_bound {α : Type} (f : α → Option α) (g : α → ℕ) (B : ℕ)
    (hf : ∀ x y, f x = some y → g y ≤ g x + B) :
    ∀ (n : ℕ) (x y : α), (flip bind f)^[n] (some x) = some y → g y ≤ g x + n * B := by
  intro n
  induction n with
  | zero =>
    intro x y h
    simp at h
    subst h
    simp
  | succ n ih =>
    intro x y h
    rw [Function.iterate_succ_apply', flip_bind_eq] at h
    cases hz : (flip bind f)^[n] (some x) with
    | none =>
      rw [hz] at h
      simp at h
    | some z =>
      rw [hz] at h
      have h1 := ih x z hz
      have h2 := hf z y h
      calc g y ≤ g z + B := h2
        _ ≤ g x + n * B + B := Nat.add_le_add_right h1 B
        _ = g x + (n + 1) * B := by ring

theorem iter_after_halt {α : Type} (f : α → Option α) (x z : α) (s : ℕ)
    (hs : (flip bind f)^[s] (some x) = some z) (hh : f z = none) (n : ℕ) (hn : s < n) :
    (flip bind f)^[n] (some x) = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have e : Option.bind (some z) f = none := hh
  rw [show s + k + 1 = (k + 1) + s by omega, Function.iterate_add_apply, hs,
    Function.iterate_succ_apply, flip_bind_eq, e, iter_none]

theorem main : Hypothesis → Result := by
  unfold Result
  intro H f hf
  obtain ⟨P⟩ := H f hf
  unfold InTISP
  refine ⟨P.toTM2ComputableAux, Polynomial.X + P.time * Polynomial.C (maxPush P.tm), P.time,
    fun a => ⟨⟨P.outputsFun a⟩, ?_⟩⟩
  intro n c hc
  have ho := P.outputsFun a
  first
    | unfold Turing.TM2OutputsInTime at ho
    | skip
  have hs : (flip bind (Turing.TM2.step P.tm.m))^[ho.steps]
      (some (Turing.initList P.tm (a.map P.inputAlphabet.symm)))
        = some (Turing.haltList P.tm [P.outputAlphabet.symm (f a)]) := ho.evals_in_steps
  have hT : ho.steps ≤ P.time.eval a.length := ho.steps_le_m
  have hn : n ≤ ho.steps := by
    by_contra hlt
    have hnone := iter_after_halt (Turing.TM2.step P.tm.m) _ _ ho.steps hs (by rfl) n
      (not_le.mp hlt)
    exact absurd (hc.symm.trans hnone) (by simp)
  have hsz := iter_bound (Turing.TM2.step P.tm.m) (cfgSize P.tm) (maxPush P.tm)
    (fun x y h => step_size P.tm x y h) n _ c hc
  have hinit := init_size P.tm (a.map P.inputAlphabet.symm)
  rw [List.length_map] at hinit
  have h3 : n * maxPush P.tm ≤ P.time.eval a.length * maxPush P.tm :=
    Nat.mul_le_mul (le_trans hn hT) le_rfl
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  linarith

theorem reverse : Result → Hypothesis := by
  intro R f hf
  obtain ⟨M, p, q, hM⟩ := R f hf
  exact Nonempty.intro
    { toTM2ComputableAux := M, time := q, outputsFun := fun a => Classical.choice (hM a).1 }
