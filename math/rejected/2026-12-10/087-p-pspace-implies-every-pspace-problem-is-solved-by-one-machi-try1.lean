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
/-- `f` is decided by one finite TM2 machine that halts within polynomial time and whose run
uses only polynomially many stack cells, both measured in the input length. -/
def InPTimeSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (t s : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (t.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ s.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPTimeSpace f

-- @@ Proof
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | Turing.TM2.Stmt.push _ _ q => pushes q + 1
  | Turing.TM2.Stmt.peek _ _ q => pushes q
  | Turing.TM2.Stmt.pop _ _ q => pushes q
  | Turing.TM2.Stmt.load _ q => pushes q
  | Turing.TM2.Stmt.branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | Turing.TM2.Stmt.goto _ => 0
  | Turing.TM2.Stmt.halt => 0

def stepBound (tm : Turing.FinTM2) : ℕ :=
  ∑ l ∈ @Finset.univ tm.Λ tm.ΛFin, pushes (tm.m l)

lemma sum_update_le {K : Type} [DecidableEq K] (hK : Fintype K) {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (L : List (Γ k)) (d : ℕ)
    (h : L.length ≤ (S k).length + d) :
    ∑ k' ∈ @Finset.univ K hK, (Function.update S k L k').length ≤
      ∑ k' ∈ @Finset.univ K hK, (S k').length + d := by
  have hpt : ∀ k', (Function.update S k L k').length ≤
      (S k').length + if k' = k then d else 0 := by
    intro k'
    by_cases hk : k' = k
    · subst hk
      simpa using h
    · simp [Function.update, hk]
  calc ∑ k' ∈ @Finset.univ K hK, (Function.update S k L k').length
      ≤ ∑ k' ∈ @Finset.univ K hK, ((S k').length + if k' = k then d else 0) :=
        Finset.sum_le_sum (fun k' _ => hpt k')
    _ = ∑ k' ∈ @Finset.univ K hK, (S k').length + d := by
        rw [Finset.sum_add_distrib]
        congr 1
        first
          | rw [Finset.sum_ite_eq', if_pos (@Finset.mem_univ K hK k)]
          | rw [Finset.sum_ite_eq, if_pos (@Finset.mem_univ K hK k)]

lemma stepAux_size {K : Type} [DecidableEq K] (hK : Fintype K) {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)),
    ∑ k ∈ @Finset.univ K hK, ((Turing.TM2.stepAux q v S).stk k).length ≤
      ∑ k ∈ @Finset.univ K hK, (S k).length + pushes q := by
  induction q with
  | push k f q ih =>
    intro v S
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := sum_update_le hK S k (f v :: S k) 1 (by simp)
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | peek k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ _
  | pop k f q ih =>
    intro v S
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := sum_update_le hK S k (S k).tail 0 (by rw [List.length_tail]; omega)
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | load a q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    simp only [Turing.TM2.stepAux, pushes]
    cases f v <;> simp only [cond_false, cond_true] <;> omega
  | goto f =>
    intro v S
    simp [Turing.TM2.stepAux, pushes]
  | halt =>
    intro v S
    simp [Turing.TM2.stepAux, pushes]

lemma step_size (tm : Turing.FinTM2) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m c = some c') :
    cfgSize tm c' ≤ cfgSize tm c + stepBound tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none =>
    have e : Turing.TM2.step tm.m ⟨none, v, S⟩ = none := rfl
    rw [e] at h
    cases h
  | some l =>
    have e : Turing.TM2.step tm.m ⟨some l, v, S⟩ =
        some (Turing.TM2.stepAux (tm.m l) v S) := rfl
    rw [e] at h
    injection h with h
    subst h
    unfold cfgSize
    have h1 := stepAux_size tm.kFin (tm.m l) v S
    have h2 : pushes (tm.m l) ≤ stepBound tm :=
      Finset.single_le_sum (f := fun l => pushes (tm.m l)) (fun _ _ => Nat.zero_le _)
        (@Finset.mem_univ tm.Λ tm.ΛFin l)
    exact le_trans h1 (Nat.add_le_add_left h2 _)

lemma iter_size (tm : Turing.FinTM2) (c₀ : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) (n : ℕ) :
    ∀ c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
    (flip bind (Turing.TM2.step tm.m))^[n] (some c₀) = some c →
      cfgSize tm c ≤ cfgSize tm c₀ + n * stepBound tm := by
  induction n with
  | zero =>
    intro c h
    have h' : some c₀ = some c := h
    injection h' with h''
    subst h''
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip bind (Turing.TM2.step tm.m))^[n] (some c₀) with
    | none =>
      rw [hc] at h
      have e : (flip bind (Turing.TM2.step tm.m)) none = none := rfl
      rw [e] at h
      cases h
    | some c₁ =>
      rw [hc] at h
      have h1 := ih c₁ hc
      have h' : Turing.TM2.step tm.m c₁ = some c := h
      have h2 := step_size tm c₁ c h'
      refine le_trans h2 ?_
      rw [add_mul, one_mul, ← add_assoc]
      exact Nat.add_le_add_right h1 _

lemma init_len (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm l).stk k).length = if k = tm.k₀ then l.length else 0 := by
  by_cases h : k = tm.k₀
  · subst h
    simp [Turing.initList]
  · simp [Turing.initList, h]

lemma init_size (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm l) = l.length := by
  unfold cfgSize
  rw [← Finset.add_sum_erase _ _ (@Finset.mem_univ tm.K tm.kFin tm.k₀)]
  have hz : ∑ x ∈ (@Finset.univ tm.K tm.kFin).erase tm.k₀,
      ((Turing.initList tm l).stk x).length = 0 :=
    Finset.sum_eq_zero (fun k hk => by rw [init_len, if_neg (Finset.ne_of_mem_erase hk)])
  rw [hz, init_len, if_pos rfl, Nat.add_zero]

lemma halted_bound (tm : Turing.FinTM2) (x : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ))
    (l : List (tm.Γ tm.k₁)) (m : ℕ)
    (h : (flip bind (Turing.TM2.step tm.m))^[m] x = some (Turing.haltList tm l))
    (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hc : (flip bind (Turing.TM2.step tm.m))^[n] x = some c) : n ≤ m := by
  by_contra hlt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + (m + 1) := ⟨n - (m + 1), by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', h] at hc
  have h2 : ∀ j : ℕ, (flip bind (Turing.TM2.step tm.m))^[j]
      (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = none :=
    fun j => Function.iterate_fixed rfl j
  change (flip bind (Turing.TM2.step tm.m))^[k]
    (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c at hc
  rw [h2] at hc
  cases hc

theorem main : Hypothesis → Result := by
  intro hyp f hf
  obtain ⟨P⟩ := hyp f hf
  refine ⟨P.toTM2ComputableAux, P.time,
    Polynomial.X + Polynomial.C (stepBound P.tm) * P.time,
    fun a => ⟨⟨P.outputsFun a⟩, ?_⟩⟩
  intro n c hc
  have hm := (P.outputsFun a).evals_in_steps
  have hle := (P.outputsFun a).steps_le_m
  have hn := halted_bound P.tm _ _ _ hm n c hc
  have hs := iter_size P.tm _ n c hc
  rw [init_size, List.length_map] at hs
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  calc cfgSize P.tm c ≤ a.length + n * stepBound P.tm := hs
    _ ≤ a.length + stepBound P.tm * P.time.eval a.length := by
      rw [Nat.mul_comm (stepBound P.tm)]
      exact Nat.add_le_add_left (Nat.mul_le_mul (le_trans hn hle) le_rfl) _

theorem reverse : Result → Hypothesis := by
  intro h f hf
  obtain ⟨M, t, s, hM⟩ := h f hf
  exact ⟨{ toTM2ComputableAux := M, time := t, outputsFun := fun a => (hM a).1.some }⟩
