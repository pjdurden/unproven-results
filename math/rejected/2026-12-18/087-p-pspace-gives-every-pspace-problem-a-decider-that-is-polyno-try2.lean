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
/-- `f` is decided by one finite TM2 machine that halts within polynomially many steps and
whose every configuration on its run uses polynomially many stack cells. -/
def InPTimeAndSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (t p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (t.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

/-- Every polynomial-space decision problem is decided by a machine that is simultaneously
polynomial-time and polynomial-space. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InPTimeAndSpace f

-- @@ Proof
/-- Number of `push` instructions in a TM2 statement. -/
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

/-- Total length of a family of stacks. -/
def stkSize {K : Type} [Fintype K] {Γ : K → Type} (S : ∀ k, List (Γ k)) : ℕ :=
  ∑ k, (S k).length

theorem stkSize_update {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (L : List (Γ k)) :
    stkSize (Function.update S k L) + (S k).length = stkSize S + L.length := by
  have h1 : (Function.update S k L k).length
      + ∑ x ∈ Finset.univ.erase k, (Function.update S k L x).length
      = ∑ x, (Function.update S k L x).length :=
    Finset.add_sum_erase Finset.univ (fun x => (Function.update S k L x).length)
      (Finset.mem_univ k)
  have h2 : (S k).length + ∑ x ∈ Finset.univ.erase k, (S x).length = ∑ x, (S x).length :=
    Finset.add_sum_erase Finset.univ (fun x => (S x).length) (Finset.mem_univ k)
  have h3 : ∑ x ∈ Finset.univ.erase k, (Function.update S k L x).length
      = ∑ x ∈ Finset.univ.erase k, (S x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [Function.update_self] at h1
  unfold stkSize
  omega

theorem stepAux_size {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)),
    stkSize (Turing.TM2.stepAux q v S).stk ≤ stkSize S + pushes q := by
  induction q with
  | push k f q ih =>
    intro v S
    have h := stkSize_update S k (f v :: S k)
    have h2 := ih v (Function.update S k (f v :: S k))
    simp only [Turing.TM2.stepAux, pushes]
    simp only [List.length_cons] at h
    omega
  | peek k f q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ _
  | pop k f q ih =>
    intro v S
    have h := stkSize_update S k (S k).tail
    have h2 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    simp only [Turing.TM2.stepAux, pushes]
    simp only [List.length_tail] at h
    omega
  | load a q ih =>
    intro v S
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    simp only [Turing.TM2.stepAux, pushes]
    cases hb : p v
    · simp only [Bool.cond_false]; omega
    · simp only [Bool.cond_true]; omega
  | goto l =>
    intro v S
    simp [Turing.TM2.stepAux, pushes]
  | halt =>
    intro v S
    simp [Turing.TM2.stepAux, pushes]

theorem step_size {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    [Fintype Λ] (M : Λ → Turing.TM2.Stmt Γ Λ σ) (c c' : Turing.TM2.Cfg Γ Λ σ)
    (h : Turing.TM2.step M c = some c') :
    stkSize c'.stk ≤ stkSize c.stk + ∑ l, pushes (M l) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    have h1 := stepAux_size (M l) v S
    have h2 : pushes (M l) ≤ ∑ l', pushes (M l') :=
      Finset.single_le_sum (f := fun l' => pushes (M l')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    show stkSize (Turing.TM2.stepAux (M l) v S).stk ≤ stkSize S + _
    omega

theorem iter_none {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (n : ℕ) :
    (flip bind (Turing.TM2.step M))^[n] (none : Option (Turing.TM2.Cfg Γ Λ σ)) = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem iter_size {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    [Fintype Λ] (M : Λ → Turing.TM2.Stmt Γ Λ σ) (c₀ : Turing.TM2.Cfg Γ Λ σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg Γ Λ σ),
      (flip bind (Turing.TM2.step M))^[n] (some c₀) = some c →
      stkSize c.stk ≤ stkSize c₀.stk + n * ∑ l, pushes (M l) := by
  intro n
  induction n with
  | zero =>
    intro c h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hn : (flip bind (Turing.TM2.step M))^[n] (some c₀) with
    | none =>
      rw [hn] at h
      have hh : (none : Option (Turing.TM2.Cfg Γ Λ σ)) = some c := h
      cases hh
    | some c₁ =>
      rw [hn] at h
      have h1 := ih c₁ hn
      have h' : Turing.TM2.step M c₁ = some c := h
      have h2 := step_size M c₁ c h'
      rw [Nat.add_mul, Nat.one_mul]
      nlinarith [h1, h2]

theorem halt_bound {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (c₀ ch : Turing.TM2.Cfg Γ Λ σ) (hch : ch.l = none)
    (s : ℕ) (hs : (flip bind (Turing.TM2.step M))^[s] (some c₀) = some ch) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg Γ Λ σ),
      (flip bind (Turing.TM2.step M))^[n] (some c₀) = some c → n ≤ s := by
  intro n c hc
  by_contra hlt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + (1 + s) := ⟨n - (1 + s), by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hs,
    Function.iterate_one] at hc
  have hh : flip bind (Turing.TM2.step M) (some ch) = none := by
    obtain ⟨l, v, S⟩ := ch
    change l = none at hch
    subst hch
    rfl
  rw [hh, iter_none] at hc
  cases hc

theorem initList_size (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  letI : Fintype tm.K := tm.kFin
  unfold cfgSize
  rw [Finset.sum_eq_single tm.k₀]
  · first
      | simp [Turing.initList]
      | (dsimp only [Turing.initList]; rw [dif_pos rfl]; rfl)
  · intro k _ hk
    simp [Turing.initList, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem main : Hypothesis → Result := by
  intro hyp f hf
  obtain ⟨M⟩ := hyp f hf
  refine ⟨M.toTM2ComputableAux, M.time,
    Polynomial.X + Polynomial.C (∑ l ∈ @Finset.univ M.tm.Λ M.tm.ΛFin, pushes (M.tm.m l))
      * M.time,
    fun a => ⟨⟨M.outputsFun a⟩, ?_⟩⟩
  intro n c hc
  obtain ⟨⟨steps, hs⟩, hle⟩ := M.outputsFun a
  have hs' : (flip bind (Turing.TM2.step M.tm.m))^[steps]
      (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) =
      some (Turing.haltList M.tm [M.outputAlphabet.symm (f a)]) := hs
  have hn : n ≤ steps :=
    halt_bound M.tm.m (Turing.initList M.tm (a.map M.inputAlphabet.symm))
      (Turing.haltList M.tm [M.outputAlphabet.symm (f a)]) rfl steps hs' n c hc
  have h1 := @iter_size M.tm.K M.tm.kFin _ M.tm.Γ M.tm.Λ M.tm.σ M.tm.ΛFin M.tm.m _ n c hc
  have h0 : @stkSize M.tm.K M.tm.kFin M.tm.Γ
      (Turing.initList M.tm (a.map M.inputAlphabet.symm)).stk
      = (a.map M.inputAlphabet.symm).length :=
    initList_size M.tm (a.map M.inputAlphabet.symm)
  rw [h0, List.length_map] at h1
  have h3 : n * (∑ l ∈ @Finset.univ M.tm.Λ M.tm.ΛFin, pushes (M.tm.m l)) ≤
      M.time.eval a.length * (∑ l ∈ @Finset.univ M.tm.Λ M.tm.ΛFin, pushes (M.tm.m l)) :=
    Nat.mul_le_mul (hn.trans hle) le_rfl
  show @stkSize M.tm.K M.tm.kFin M.tm.Γ c.stk ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  nlinarith [h1, h3]
