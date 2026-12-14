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
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (q.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ q.eval a.length

-- @@ Proof
def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

lemma sum_update_le {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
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
    _ = ∑ j, (S j).length + d := by
          simp [Finset.sum_add_distrib]

lemma stepAux_size {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)),
    ∑ k, ((Turing.TM2.stepAux q v S).stk k).length ≤ ∑ k, (S k).length + pushCount q := by
  induction q with
  | push k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushCount]
    have h1 := sum_update_le S k (f v :: S k) 1 (List.length_cons ..).le
    have h2 := ih v (Function.update S k (f v :: S k))
    omega
  | peek k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushCount]
    exact ih _ _
  | pop k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushCount]
    have h1 := sum_update_le S k (S k).tail 0 (by rw [List.length_tail]; omega)
    have h2 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    omega
  | load a q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushCount]
    exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [Turing.TM2.stepAux, pushCount]
    rcases hb : p v with _ | _
    · simp only [Bool.cond_false]
      have := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have := ih₁ v S
      omega
  | goto l =>
    intro v S
    simp [Turing.TM2.stepAux, pushCount]
  | halt =>
    intro v S
    simp [Turing.TM2.stepAux, pushCount]

def stepBound (tm : Turing.FinTM2) : ℕ :=
  ∑ l ∈ @Finset.univ tm.Λ tm.ΛFin, pushCount (tm.m l)

lemma pushCount_le (tm : Turing.FinTM2) (l : tm.Λ) : pushCount (tm.m l) ≤ stepBound tm :=
  Finset.single_le_sum (f := fun l => pushCount (tm.m l)) (fun _ _ => Nat.zero_le _)
    (@Finset.mem_univ _ tm.ΛFin l)

lemma step_size (tm : Turing.FinTM2) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m c = some c') : cfgSize tm c' ≤ cfgSize tm c + stepBound tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [Turing.TM2.step] at h
  · simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    unfold cfgSize
    have h1 := @stepAux_size tm.K _ tm.kFin tm.Γ tm.Λ tm.σ (tm.m l) v S
    have h2 := pushCount_le tm l
    dsimp only
    omega

lemma initList_size (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  unfold cfgSize
  rw [Finset.sum_eq_single tm.k₀]
  · simp [Turing.initList]
  · intro k _ hk
    simp [Turing.initList, hk]
  · intro h
    exact absurd (@Finset.mem_univ _ tm.kFin tm.k₀) h

lemma iter_size (tm : Turing.FinTM2) (c0 : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some c0) = some c →
        cfgSize tm c ≤ cfgSize tm c0 + n * stepBound tm := by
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
    rcases hc : (flip bind (Turing.TM2.step tm.m))^[n] (some c0) with _ | c'
    · rw [hc] at h
      have h0 : flip bind (Turing.TM2.step tm.m) none
          = (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) := rfl
      rw [h0] at h
      exact absurd h (by simp)
    · rw [hc] at h
      have h1 := ih c' hc
      have h2 := step_size tm c' c h
      rw [Nat.add_mul, Nat.one_mul]
      omega

lemma iter_le_of_halt {α : Type*} (g : α → Option α) (x : Option α) (k : ℕ) (z : α)
    (hk : (flip bind g)^[k] x = some z) (hg : g z = none) (n : ℕ) (c : α)
    (hn : (flip bind g)^[n] x = some c) : n ≤ k := by
  by_contra hlt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', hk] at hn
  have h1 : flip bind g (some z) = none := hg
  have h2 : (flip bind g)^[m] (none : Option α) = none :=
    Function.iterate_fixed (f := flip bind g) (x := none) rfl m
  rw [h1, h2] at hn
  exact absurd hn (by simp)

theorem main : Hypothesis → Result := by
  intro H f hf
  obtain ⟨T⟩ := H f hf
  refine ⟨T.toTM2ComputableAux,
    T.time + Polynomial.X + T.time * Polynomial.C (stepBound T.tm), fun a => ?_⟩
  obtain ⟨⟨steps, hsteps⟩, hle⟩ := T.outputsFun a
  have hle' : steps ≤
      (T.time + Polynomial.X + T.time * Polynomial.C (stepBound T.tm)).eval a.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hle (by rw [add_assoc]; exact Nat.le_add_right _ _)
  refine ⟨⟨?_⟩, ?_⟩
  · unfold Turing.TM2OutputsInTime
    exact ⟨⟨steps, hsteps⟩, hle'⟩
  intro n c hn
  have hnle : n ≤ steps :=
    iter_le_of_halt (Turing.TM2.step T.tm.m) _ steps _ hsteps rfl n c hn
  have hsz := iter_size T.tm _ n c hn
  have key : cfgSize T.tm c ≤
      (T.time + Polynomial.X + T.time * Polynomial.C (stepBound T.tm)).eval a.length :=
    calc cfgSize T.tm c ≤ a.length + n * stepBound T.tm := by
          simpa [initList_size] using hsz
      _ ≤ a.length + T.time.eval a.length * stepBound T.tm :=
          Nat.add_le_add_left (Nat.mul_le_mul (le_trans hnle hle) le_rfl) _
      _ ≤ (T.time + Polynomial.X + T.time * Polynomial.C (stepBound T.tm)).eval a.length := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          rw [add_assoc]
          exact Nat.le_add_left _ _
  exact key

theorem reverse : Result → Hypothesis := by
  intro R f hf
  obtain ⟨M, q, hM⟩ := R f hf
  exact ⟨{ toTM2ComputableAux := M, time := q,
           outputsFun := fun a => Classical.choice (hM a).1 }⟩
