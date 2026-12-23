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
/-- Every problem decidable in polynomial space is decided by one machine that runs in
polynomial time and whose every reachable configuration uses polynomially many cells. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (T : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) (q : Polynomial ℕ),
      ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg T.tm.Γ T.tm.Λ T.tm.σ),
        (flip bind (Turing.TM2.step T.tm.m))^[n]
            (some (Turing.initList T.tm (a.map T.inputAlphabet.symm))) = some c →
          cfgSize T.tm c ≤ q.eval a.length

-- @@ Proof
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem sum_update_le {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (x : List (Γ k)) (d : ℕ)
    (h : x.length ≤ (S k).length + d) :
    ∑ j, (Function.update S k x j).length ≤ (∑ j, (S j).length) + d := by
  have hp : ∀ j, (Function.update S k x j).length ≤ (S j).length + (if j = k then d else 0) := by
    intro j
    by_cases hj : j = k
    · subst hj; simpa using h
    · simp [hj]
  calc ∑ j, (Function.update S k x j).length
      ≤ ∑ j, ((S j).length + (if j = k then d else 0)) :=
        Finset.sum_le_sum (fun j _ => hp j)
    _ = (∑ j, (S j).length) + d := by
        rw [Finset.sum_add_distrib]; simp

theorem stepAux_size {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ∑ j, ((Turing.TM2.stepAux q v S).stk j).length ≤ (∑ j, (S j).length) + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := sum_update_le S k (f v :: S k) 1 (by simp)
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | peek k f q ih =>
    simp only [Turing.TM2.stepAux, pushes]; exact ih _ _
  | pop k f q ih =>
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := sum_update_le S k (S k).tail 0 (by rw [List.length_tail]; omega)
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | load a q ih =>
    simp only [Turing.TM2.stepAux, pushes]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [Turing.TM2.stepAux, pushes]
  | halt => simp [Turing.TM2.stepAux, pushes]

def stepBound (tm : Turing.FinTM2) : ℕ :=
  ∑ l ∈ @Finset.univ tm.Λ tm.ΛFin, pushes (tm.m l)

theorem step_size (tm : Turing.FinTM2) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m c = some c') :
    cfgSize tm c' ≤ cfgSize tm c + stepBound tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none =>
    have h' : (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c' := h
    cases h'
  | some l =>
    have h' : some (Turing.TM2.stepAux (tm.m l) v S) = some c' := h
    cases h'
    have h1 := @stepAux_size tm.K tm.kDecidableEq tm.kFin tm.Γ tm.Λ tm.σ (tm.m l) v S
    have h2 : pushes (tm.m l) ≤ stepBound tm :=
      Finset.single_le_sum (f := fun l => pushes (tm.m l)) (s := @Finset.univ tm.Λ tm.ΛFin)
        (fun _ _ => Nat.zero_le _) (@Finset.mem_univ _ tm.ΛFin l)
    unfold cfgSize
    exact h1.trans (Nat.add_le_add_left h2 _)

theorem iter_size (tm : Turing.FinTM2) (c0 : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some c0) = some c →
        cfgSize tm c ≤ cfgSize tm c0 + stepBound tm * n := by
  intro n
  induction n with
  | zero =>
    intro c h
    have h' : some c0 = some c := h
    cases h'
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hn : (flip bind (Turing.TM2.step tm.m))^[n] (some c0) with
    | none =>
      rw [hn] at h
      have h' : (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c := h
      cases h'
    | some c1 =>
      rw [hn] at h
      have h1 := ih c1 hn
      have h2' : Turing.TM2.step tm.m c1 = some c := h
      have h2 := step_size tm c1 c h2'
      refine h2.trans ?_
      rw [mul_add_one, ← Nat.add_assoc]
      exact Nat.add_le_add_right h1 _

theorem iter_none (tm : Turing.FinTM2) : ∀ k : ℕ,
    (flip bind (Turing.TM2.step tm.m))^[k]
      (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = none := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem steps_le (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁))
    (m : ℕ) (E : Turing.TM2OutputsInTime tm l (some out) m) (n : ℕ)
    (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm l)) = some c) :
    n ≤ m := by
  have hs : (flip bind (Turing.TM2.step tm.m))^[E.steps] (some (Turing.initList tm l))
      = some (Turing.haltList tm out) := E.evals_in_steps
  have hm : E.steps ≤ m := E.steps_le_m
  by_contra hlt
  have hsucc : (flip bind (Turing.TM2.step tm.m))^[E.steps + 1]
      (some (Turing.initList tm l)) = none := by
    rw [Function.iterate_succ_apply', hs]; rfl
  obtain ⟨k, rfl⟩ : ∃ k, n = k + (E.steps + 1) := ⟨n - (E.steps + 1), by omega⟩
  rw [Function.iterate_add_apply, hsucc, iter_none] at h
  cases h

theorem init_size (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm l) = l.length := by
  have h1 : ∀ k, k ≠ tm.k₀ → (Turing.initList tm l).stk k = [] := by
    intro k hk
    simp [Turing.initList, hk]
  have h2 : ((Turing.initList tm l).stk tm.k₀).length = l.length := by
    simp only [Turing.initList]
    first
      | (rw [dif_pos rfl]; rfl)
      | rfl
      | simp
  unfold cfgSize
  exact (Finset.sum_eq_single_of_mem (s := @Finset.univ tm.K tm.kFin)
    (f := fun k => ((Turing.initList tm l).stk k).length) tm.k₀
    (@Finset.mem_univ _ tm.kFin _)
    (fun k _ hk => by simp [h1 k hk])).trans h2

theorem main : Hypothesis → Result := by
  intro H f hf
  obtain ⟨T⟩ := H f hf
  refine ⟨T, Polynomial.X + Polynomial.C (stepBound T.tm) * T.time, ?_⟩
  intro a n c hc
  have hn : n ≤ T.time.eval a.length := steps_le T.tm _ _ _ (T.outputsFun a) n c hc
  have hs := iter_size T.tm _ n c hc
  have h0 := init_size T.tm (a.map T.inputAlphabet.symm)
  rw [h0, List.length_map] at hs
  have key : cfgSize T.tm c ≤ a.length + stepBound T.tm * T.time.eval a.length :=
    hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)
  convert key using 1 <;> simp

theorem reverse : Result → Hypothesis := by
  intro R f hf
  obtain ⟨T, _, _⟩ := R f hf
  exact ⟨T⟩
