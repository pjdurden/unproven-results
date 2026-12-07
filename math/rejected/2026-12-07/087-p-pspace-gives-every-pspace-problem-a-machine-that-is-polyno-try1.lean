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
/-- `f` is decided by one TM2 machine that runs in polynomial time and whose every
reachable configuration uses polynomially many stack cells, with one polynomial for both. -/
def InPolyTimeSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (p.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPolyTimeSpace f

-- @@ Proof
def pushBound {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBound q + 1
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q₁ q₂ => pushBound q₁ + pushBound q₂
  | .goto _ => 0
  | .halt => 0

def stkSize (tm : Turing.FinTM2) (S : ∀ k, List (tm.Γ k)) : ℕ :=
  ∑ k ∈ @Finset.univ tm.K tm.kFin, (S k).length

def stepBound (tm : Turing.FinTM2) : ℕ :=
  ∑ l ∈ @Finset.univ tm.Λ tm.ΛFin, pushBound (tm.m l)

theorem size_update (tm : Turing.FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K)
    (l : List (tm.Γ k)) (d : ℕ) (h : l.length ≤ (S k).length + d) :
    stkSize tm (Function.update S k l) ≤ stkSize tm S + d := by
  unfold stkSize
  calc ∑ j ∈ @Finset.univ tm.K tm.kFin, (Function.update S k l j).length
      ≤ ∑ j ∈ @Finset.univ tm.K tm.kFin, ((S j).length + if j = k then d else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = k
        · subst hj
          simpa using h
        · simp [hj]
    _ = (∑ j ∈ @Finset.univ tm.K tm.kFin, (S j).length) + d := by
        simp [Finset.sum_add_distrib]

theorem stepAux_size (tm : Turing.FinTM2) (s : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) :
    ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)),
      stkSize tm (Turing.TM2.stepAux s v S).stk ≤ stkSize tm S + pushBound s := by
  induction s with
  | push k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushBound]
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := size_update tm S k (f v :: S k) 1 (by simp)
    omega
  | peek k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushBound]
    exact ih _ _
  | pop k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushBound]
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := size_update tm S k (S k).tail 0 (by simp)
    omega
  | load a q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushBound]
    exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    cases hp : p v
    · simp only [Turing.TM2.stepAux, pushBound, hp, Bool.cond_false]
      omega
    · simp only [Turing.TM2.stepAux, pushBound, hp, Bool.cond_true]
      omega
  | goto l =>
    intro v S
    simp [Turing.TM2.stepAux, pushBound]
  | halt =>
    intro v S
    simp [Turing.TM2.stepAux, pushBound]

theorem step_size (tm : Turing.FinTM2) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m c = some c') :
    stkSize tm c'.stk ≤ stkSize tm c.stk + stepBound tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    have h1 := stepAux_size tm (tm.m l) v S
    have h2 : pushBound (tm.m l) ≤ stepBound tm := by
      unfold stepBound
      exact Finset.single_le_sum (f := fun i => pushBound (tm.m i))
          (fun i _ => Nat.zero_le _) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    show stkSize tm (Turing.TM2.stepAux (tm.m l) v S).stk ≤ stkSize tm S + stepBound tm
    omega

theorem iter_none (tm : Turing.FinTM2) : ∀ k : ℕ,
    (flip bind (Turing.TM2.step tm.m))^[k] (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ))
      = none := by
  intro k
  exact Function.iterate_fixed (f := flip bind (Turing.TM2.step tm.m)) rfl k

theorem iter_size (tm : Turing.FinTM2) (x : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some x) = some c →
      stkSize tm c.stk ≤ stkSize tm x.stk + n * stepBound tm := by
  intro n
  induction n with
  | zero =>
    intro c h
    simp at h
    subst h
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hn : (flip bind (Turing.TM2.step tm.m))^[n] (some x) with
    | none =>
      rw [hn] at h
      cases h
    | some c0 =>
      rw [hn] at h
      have h' : Turing.TM2.step tm.m c0 = some c := h
      have h1 := ih c0 hn
      have h2 := step_size tm c0 c h'
      calc stkSize tm c.stk ≤ stkSize tm c0.stk + stepBound tm := h2
        _ ≤ stkSize tm x.stk + n * stepBound tm + stepBound tm := Nat.add_le_add_right h1 _
        _ = stkSize tm x.stk + (n + 1) * stepBound tm := by ring

theorem iter_le (tm : Turing.FinTM2) (x y : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) (m : ℕ)
    (hm : (flip bind (Turing.TM2.step tm.m))^[m] (some x) = some y)
    (hy : Turing.TM2.step tm.m y = none) (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hc : (flip bind (Turing.TM2.step tm.m))^[n] (some x) = some c) : n ≤ m := by
  by_contra hlt
  obtain ⟨k, rfl⟩ : ∃ k, n = (k + 1) + m := ⟨n - m - 1, by omega⟩
  rw [Function.iterate_add_apply, hm, Function.iterate_add_apply,
    Function.iterate_one] at hc
  have h1 : flip bind (Turing.TM2.step tm.m) (some y) = none := hy
  rw [h1, iter_none] at hc
  cases hc

theorem initList_size (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) :
    stkSize tm (Turing.initList tm l).stk = l.length := by
  unfold stkSize
  rw [Finset.sum_eq_single tm.k₀]
  · first
    | (simp [Turing.initList]; done)
    | (simp only [Turing.initList]; rw [dif_pos rfl]; rfl)
  · intro k _ hk
    simp [Turing.initList, hk]
  · intro h
    exact absurd (@Finset.mem_univ tm.K tm.kFin tm.k₀) h

theorem main : Hypothesis → Result := by
  intro H f hf
  obtain ⟨T⟩ := H f hf
  refine ⟨T.toTM2ComputableAux,
    Polynomial.X + Polynomial.C (stepBound T.tm + 1) * T.time, ?_⟩
  intro a
  obtain ⟨⟨st, hev⟩, hst⟩ := T.outputsFun a
  have hm : (flip bind (Turing.TM2.step T.tm.m))^[st]
      (some (Turing.initList T.tm (a.map T.inputAlphabet.symm))) =
      some (Turing.haltList T.tm [T.outputAlphabet.symm (f a)]) := hev
  have hle : st ≤ T.time.eval a.length := hst
  have hp : (Polynomial.X + Polynomial.C (stepBound T.tm + 1) * T.time).eval a.length
      = a.length + (stepBound T.tm + 1) * T.time.eval a.length := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have e : (stepBound T.tm + 1) * T.time.eval a.length
      = stepBound T.tm * T.time.eval a.length + T.time.eval a.length := by ring
  have htime : T.time.eval a.length ≤
      (Polynomial.X + Polynomial.C (stepBound T.tm + 1) * T.time).eval a.length := by
    rw [hp]
    omega
  have hT : Turing.TM2OutputsInTime T.tm (a.map T.inputAlphabet.symm)
      (some [T.outputAlphabet.symm (f a)])
      ((Polynomial.X + Polynomial.C (stepBound T.tm + 1) * T.time).eval a.length) :=
    { steps := st, evals_in_steps := hm, steps_le_m := le_trans hle htime }
  refine ⟨⟨hT⟩, ?_⟩
  intro n c hc
  have hn := iter_le T.tm _ _ _ hm rfl n c hc
  have hs := iter_size T.tm (Turing.initList T.tm (a.map T.inputAlphabet.symm)) n c hc
  have hi := initList_size T.tm (a.map T.inputAlphabet.symm)
  rw [List.length_map] at hi
  rw [hi] at hs
  have h3 : n * stepBound T.tm ≤ T.time.eval a.length * stepBound T.tm :=
    Nat.mul_le_mul (le_trans hn hle) le_rfl
  have e2 : T.time.eval a.length * stepBound T.tm
      = stepBound T.tm * T.time.eval a.length := Nat.mul_comm _ _
  show stkSize T.tm c.stk ≤ _
  rw [hp]
  omega

theorem reverse : Result → Hypothesis := by
  intro R f hf
  obtain ⟨M, p, h⟩ := R f hf
  exact ⟨{ toTM2ComputableAux := M, time := p, outputsFun := fun a => (h a).1.some }⟩
