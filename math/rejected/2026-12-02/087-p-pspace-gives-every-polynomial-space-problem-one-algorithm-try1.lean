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
/-- `f` has one TM2 machine that decides it in polynomial time and whose every reachable
configuration uses polynomially many stack cells. -/
def InTISP (f : List Bool → Bool) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∃ q : Polynomial ℕ, ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      (flip bind (Turing.TM2.step M.tm.m))^[n]
          (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
        cfgSize M.tm c ≤ q.eval a.length

/-- Every polynomial-space decision problem is decided by a single machine running
simultaneously in polynomial time and polynomial space. -/
def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InTISP f

-- @@ Proof
open Turing

def pushBound {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | TM2.Stmt.push _ _ q => pushBound q + 1
  | TM2.Stmt.peek _ _ q => pushBound q
  | TM2.Stmt.pop _ _ q => pushBound q
  | TM2.Stmt.load _ q => pushBound q
  | TM2.Stmt.branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | TM2.Stmt.goto _ => 0
  | TM2.Stmt.halt => 0

theorem stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)) (j : K),
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + pushBound q := by
  induction q with
  | push k f q ih =>
    intro v S j
    have h1 := ih v (Function.update S k (f v :: S k)) j
    have h2 : (Function.update S k (f v :: S k) j).length ≤ (S j).length + 1 := by
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update, hj]
    simp only [TM2.stepAux, pushBound]
    omega
  | peek k f q ih =>
    intro v S j
    simp only [TM2.stepAux, pushBound]
    exact ih _ S j
  | pop k f q ih =>
    intro v S j
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail) j
    have h2 : (Function.update S k (S k).tail j).length ≤ (S j).length := by
      by_cases hj : j = k
      · subst hj; simp <;> omega
      · simp [Function.update, hj]
    simp only [TM2.stepAux, pushBound]
    omega
  | load a q ih =>
    intro v S j
    simp only [TM2.stepAux, pushBound]
    exact ih _ S j
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S j
    cases hp : p v
    · have e : TM2.stepAux (TM2.Stmt.branch p q₁ q₂) v S = TM2.stepAux q₂ v S := by
        simp [TM2.stepAux, hp]
      rw [e]
      simp only [pushBound]
      exact le_trans (ih₂ v S j) (Nat.add_le_add_left (le_max_right _ _) _)
    · have e : TM2.stepAux (TM2.Stmt.branch p q₁ q₂) v S = TM2.stepAux q₁ v S := by
        simp [TM2.stepAux, hp]
      rw [e]
      simp only [pushBound]
      exact le_trans (ih₁ v S j) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto l =>
    intro v S j
    simp [TM2.stepAux, pushBound]
  | halt =>
    intro v S j
    simp [TM2.stepAux, pushBound]

def stepBound {K : Type} {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
    (M : Λ → TM2.Stmt Γ Λ σ) : ℕ :=
  Finset.univ.sup (fun l => pushBound (M l))

theorem step_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
    (M : Λ → TM2.Stmt Γ Λ σ) (c c' : TM2.Cfg Γ Λ σ) (h : TM2.step M c = some c') (j : K) :
    (c'.stk j).length ≤ (c.stk j).length + stepBound M := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none =>
    have e : (none : Option (TM2.Cfg Γ Λ σ)) = some c' := h
    cases e
  | some q =>
    have e : TM2.stepAux (M q) v S = c' := Option.some.inj h
    subst e
    exact le_trans (stepAux_len (M q) v S j)
      (Nat.add_le_add_left
        (Finset.le_sup (f := fun l => pushBound (M l)) (Finset.mem_univ q)) _)

theorem step_size {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    [Fintype Λ] (M : Λ → TM2.Stmt Γ Λ σ) (c c' : TM2.Cfg Γ Λ σ)
    (h : TM2.step M c = some c') :
    ∑ k, (c'.stk k).length ≤ ∑ k, (c.stk k).length + Fintype.card K * stepBound M := by
  calc ∑ k, (c'.stk k).length ≤ ∑ k, ((c.stk k).length + stepBound M) :=
        Finset.sum_le_sum (fun k _ => step_len M c c' h k)
    _ = ∑ k, (c.stk k).length + Fintype.card K * stepBound M := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem iter_bound {α : Type} (f : α → Option α) (size : α → ℕ) (B : ℕ)
    (hf : ∀ c c', f c = some c' → size c' ≤ size c + B) (c₀ : α) :
    ∀ (n : ℕ) (c : α), (flip bind f)^[n] (some c₀) = some c → size c ≤ size c₀ + n * B := by
  intro n
  induction n with
  | zero =>
    intro c h
    have h' : some c₀ = some c := h
    cases h'
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip bind f)^[n] (some c₀) with
    | none =>
      rw [hc] at h
      have h' : (none : Option α) = some c := h
      cases h'
    | some c₁ =>
      rw [hc] at h
      have h1 := ih c₁ hc
      have h2 := hf c₁ c h
      have h3 : (n + 1) * B = n * B + B := Nat.succ_mul n B
      omega

theorem iter_none {α : Type} (f : α → Option α) (m : ℕ) :
    (flip bind f)^[m] (none : Option α) = none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem iter_le {α : Type} (f : α → Option α) (a : Option α) (k : ℕ) (h : α)
    (hk : (flip bind f)^[k] a = some h) (hh : f h = none) (n : ℕ) (c : α)
    (hn : (flip bind f)^[n] a = some c) : n ≤ k := by
  by_contra hlt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', hk] at hn
  have e : flip bind f (some h) = none := hh
  rw [e, iter_none] at hn
  cases hn

theorem initList_size (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  letI : Fintype tm.K := tm.kFin
  unfold cfgSize
  rw [Finset.sum_eq_single tm.k₀]
  · simp [Turing.initList]
  · intro k _ hk
    simp [Turing.initList, hk]
  · intro h
    exact absurd (Finset.mem_univ tm.k₀) h

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro f hf
  have hP : InP f := H f hf
  unfold InP at hP
  obtain ⟨M⟩ := hP
  letI iK : Fintype M.tm.K := M.tm.kFin
  letI iΛ : Fintype M.tm.Λ := M.tm.ΛFin
  obtain ⟨B, hB⟩ : ∃ B, B = Fintype.card M.tm.K * stepBound M.tm.m := ⟨_, rfl⟩
  unfold InTISP
  refine ⟨M, M.time * Polynomial.C B + Polynomial.X, ?_⟩
  intro a n c hn
  have hout := M.outputsFun a
  obtain ⟨hc, hk, hhalt⟩ : ∃ hc : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ,
      (flip bind (TM2.step M.tm.m))^[hout.steps]
        (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some hc ∧
      TM2.step M.tm.m hc = none := ⟨_, hout.evals_in_steps, rfl⟩
  have hnk : n ≤ hout.steps := iter_le _ _ _ hc hk hhalt n c hn
  have hkT : hout.steps ≤ M.time.eval a.length := hout.steps_le_m
  have hstep : ∀ x y : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ, TM2.step M.tm.m x = some y →
      cfgSize M.tm y ≤ cfgSize M.tm x + B := by
    intro x y h
    rw [hB]
    exact step_size M.tm.m x y h
  have hsz := iter_bound (TM2.step M.tm.m) (cfgSize M.tm) B hstep _ n c hn
  rw [initList_size, List.length_map] at hsz
  have h1 : n * B ≤ M.time.eval a.length * B := Nat.mul_le_mul (le_trans hnk hkT) le_rfl
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem reverse : Result → Hypothesis := by
  intro R
  unfold Hypothesis
  intro f hf
  have h := R f hf
  unfold InTISP at h
  obtain ⟨M, _, _⟩ := h
  exact Nonempty.intro M
