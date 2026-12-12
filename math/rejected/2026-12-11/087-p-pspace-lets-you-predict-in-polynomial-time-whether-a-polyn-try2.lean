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
/-- `M` halts on every input `a` with output `[f a]`, and every configuration of its run
uses at most `p (|a|)` stack cells. -/
def PolySpaceRun (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (f : List Bool → Bool) : Prop :=
  ∀ a : List Bool,
    Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
      (some [M.outputAlphabet.symm (f a)])) ∧
    ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      (flip bind (Turing.TM2.step M.tm.m))^[n]
          (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
        cfgSize M.tm c ≤ p.eval a.length

/-- For every polynomial-space halting machine there is a polynomial-time decider that tells,
on each input, whether the machine halts after an odd number of steps. -/
def Result : Prop :=
  ∀ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ) (f : List Bool → Bool),
    PolySpaceRun M p f →
      ∃ g : List Bool → Bool, InP g ∧
        ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
          (flip bind (Turing.TM2.step M.tm.m))^[n]
              (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
            c.l = none → (g a = true ↔ Odd n)

-- @@ Proof
def par : ℕ → Bool
  | 0 => false
  | n + 1 => !par n

theorem par_iff : ∀ n : ℕ, par n = true ↔ Odd n
  | 0 => by decide
  | n + 1 => by
    have ih := par_iff n
    show (!par n) = true ↔ Odd (n + 1)
    rw [Nat.odd_add_one, ← ih]
    cases par n <;> simp

def haltChain {K : Type} {Γ : K → Type} {Λ σ : Type} (k₁ : K) (enc : Bool → Γ k₁) (s₀ : σ) :
    Turing.TM2.Stmt Γ Λ (σ × Bool) :=
  Turing.TM2.Stmt.pop k₁ (fun v _ => v)
    (Turing.TM2.Stmt.push k₁ (fun v => enc v.2)
      (Turing.TM2.Stmt.load (fun _ => (s₀, false)) Turing.TM2.Stmt.halt))

def liftStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (k₁ : K) (enc : Bool → Γ k₁) (s₀ : σ) :
    Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ (σ × Bool)
  | .push k f q => .push k (fun v => f v.1) (liftStmt k₁ enc s₀ q)
  | .peek k f q => .peek k (fun v o => (f v.1 o, v.2)) (liftStmt k₁ enc s₀ q)
  | .pop k f q => .pop k (fun v o => (f v.1 o, v.2)) (liftStmt k₁ enc s₀ q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt k₁ enc s₀ q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt k₁ enc s₀ q₁) (liftStmt k₁ enc s₀ q₂)
  | .goto f => .goto (fun v => f v.1)
  | .halt => haltChain k₁ enc s₀

def liftCfg {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k₁ : K)
    (enc : Bool → Γ k₁) (s₀ : σ) (b : Bool) :
    Turing.TM2.Cfg Γ Λ σ → Turing.TM2.Cfg Γ Λ (σ × Bool)
  | ⟨none, v, S⟩ => Turing.TM2.stepAux (haltChain k₁ enc s₀) (v, b) S
  | ⟨some l, v, S⟩ => ⟨some l, (v, b), S⟩

theorem stepAux_liftStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k₁ : K)
    (enc : Bool → Γ k₁) (s₀ : σ) (b : Bool) :
    ∀ (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)),
      Turing.TM2.stepAux (liftStmt k₁ enc s₀ q) (v, b) S =
        liftCfg k₁ enc s₀ b (Turing.TM2.stepAux q v S) := by
  intro q
  induction q with
  | push k f q ih =>
    intro v S
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    intro v S
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    intro v S
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    intro v S
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    show cond (f v) (Turing.TM2.stepAux (liftStmt k₁ enc s₀ q₁) (v, b) S)
        (Turing.TM2.stepAux (liftStmt k₁ enc s₀ q₂) (v, b) S) =
      liftCfg k₁ enc s₀ b (cond (f v) (Turing.TM2.stepAux q₁ v S) (Turing.TM2.stepAux q₂ v S))
    cases hb : f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

def parityTM (M : Turing.TM2ComputableAux Bool Bool) : Turing.FinTM2 where
  K := M.tm.K
  kDecidableEq := M.tm.kDecidableEq
  kFin := M.tm.kFin
  k₀ := M.tm.k₀
  k₁ := M.tm.k₁
  Γ := M.tm.Γ
  Λ := M.tm.Λ
  main := M.tm.main
  ΛFin := M.tm.ΛFin
  σ := M.tm.σ × Bool
  initialState := (M.tm.initialState, false)
  σFin := by letI := M.tm.σFin; infer_instance
  Γk₀Fin := M.tm.Γk₀Fin
  m := fun l => Turing.TM2.Stmt.load (fun v => (v.1, !v.2))
    (liftStmt M.tm.k₁ M.outputAlphabet.symm M.tm.initialState (M.tm.m l))

def parityAux (M : Turing.TM2ComputableAux Bool Bool) : Turing.TM2ComputableAux Bool Bool where
  tm := parityTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

theorem parity_step (M : Turing.TM2ComputableAux Bool Bool) (b : Bool)
    (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :
    Turing.TM2.step (parityTM M).m
        (liftCfg M.tm.k₁ M.outputAlphabet.symm M.tm.initialState b c) =
      Option.map (liftCfg M.tm.k₁ M.outputAlphabet.symm M.tm.initialState (!b))
        (Turing.TM2.step M.tm.m c) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
    exact congrArg some
      (stepAux_liftStmt M.tm.k₁ M.outputAlphabet.symm M.tm.initialState (!b) (M.tm.m l) v S)

theorem parity_bind (M : Turing.TM2ComputableAux Bool Bool) (b : Bool)
    (X : Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ)) :
    flip bind (Turing.TM2.step (parityTM M).m)
        (Option.map (liftCfg M.tm.k₁ M.outputAlphabet.symm M.tm.initialState b) X) =
      Option.map (liftCfg M.tm.k₁ M.outputAlphabet.symm M.tm.initialState (!b))
        (flip bind (Turing.TM2.step M.tm.m) X) := by
  cases X with
  | none => rfl
  | some c => exact parity_step M b c

theorem parity_iter (M : Turing.TM2ComputableAux Bool Bool) (input : List (M.tm.Γ M.tm.k₀)) :
    ∀ n : ℕ, (flip bind (Turing.TM2.step (parityTM M).m))^[n]
        (some (Turing.initList (parityTM M) input)) =
      Option.map (liftCfg M.tm.k₁ M.outputAlphabet.symm M.tm.initialState (par n))
        ((flip bind (Turing.TM2.step M.tm.m))^[n] (some (Turing.initList M.tm input))) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact parity_bind M (par n) _

theorem cfg_ext {K : Type} {Γ : K → Type} {Λ σ : Type} (c d : Turing.TM2.Cfg Γ Λ σ)
    (h1 : c.l = d.l) (h2 : c.var = d.var) (h3 : c.stk = d.stk) : c = d := by
  cases c
  cases d
  simp only [Turing.TM2.Cfg.mk.injEq]
  exact ⟨h1, h2, h3⟩

theorem haltList_stk_self (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₁)) :
    (Turing.haltList tm s).stk tm.k₁ = s := by
  simp [Turing.haltList]

theorem haltList_stk_ne (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K)
    (h : k ≠ tm.k₁) : (Turing.haltList tm s).stk k = [] := by
  simp [Turing.haltList, h]

theorem lift_halt (M : Turing.TM2ComputableAux Bool Bool) (b : Bool) (x : M.tm.Γ M.tm.k₁) :
    liftCfg M.tm.k₁ M.outputAlphabet.symm M.tm.initialState b (Turing.haltList M.tm [x]) =
      Turing.haltList (parityTM M) [M.outputAlphabet.symm b] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext k
    show Function.update
        (Function.update (Turing.haltList M.tm [x]).stk M.tm.k₁
          ((Turing.haltList M.tm [x]).stk M.tm.k₁).tail) M.tm.k₁
        (M.outputAlphabet.symm b :: Function.update (Turing.haltList M.tm [x]).stk M.tm.k₁
          ((Turing.haltList M.tm [x]).stk M.tm.k₁).tail M.tm.k₁) k =
      (Turing.haltList (parityTM M) [M.outputAlphabet.symm b]).stk k
    by_cases h : k = M.tm.k₁
    · subst h
      have e1 : (Turing.haltList (parityTM M) [M.outputAlphabet.symm b]).stk M.tm.k₁ =
          [M.outputAlphabet.symm b] := haltList_stk_self (parityTM M) _
      have e2 : (Turing.haltList M.tm [x]).stk M.tm.k₁ = [x] := haltList_stk_self M.tm _
      rw [e1]
      simp [e2]
    · have e1 : (Turing.haltList (parityTM M) [M.outputAlphabet.symm b]).stk k = [] :=
        haltList_stk_ne (parityTM M) _ k h
      have e2 : (Turing.haltList M.tm [x]).stk k = [] := haltList_stk_ne M.tm _ k h
      rw [e1]
      simp [h, e2]
      try rfl

theorem sum_indicator_le {K : Type} [DecidableEq K] (s : Finset K) (k₁ : K) :
    ∑ k ∈ s, (if k = k₁ then 1 else 0 : ℕ) ≤ 1 := by
  simp only [Finset.sum_ite_eq']
  split_ifs <;> omega

theorem sum_len_lift {K : Type} [DecidableEq K] (s : Finset K) {Γ : K → Type} {Λ σ : Type}
    (k₁ : K) (enc : Bool → Γ k₁) (s₀ : σ) (b : Bool) (d : Turing.TM2.Cfg Γ Λ σ) :
    ∑ k ∈ s, ((liftCfg k₁ enc s₀ b d).stk k).length ≤ ∑ k ∈ s, (d.stk k).length + 1 := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | some l =>
    show ∑ k ∈ s, (S k).length ≤ ∑ k ∈ s, (S k).length + 1
    exact Nat.le_add_right _ _
  | none =>
    have hpt : ∀ k ∈ s,
        ((liftCfg k₁ enc s₀ b (⟨none, v, S⟩ : Turing.TM2.Cfg Γ Λ σ)).stk k).length ≤
          (S k).length + (if k = k₁ then 1 else 0) := by
      intro k _
      show (Function.update (Function.update S k₁ (S k₁).tail) k₁
          (enc b :: Function.update S k₁ (S k₁).tail k₁) k).length ≤ _
      by_cases h : k = k₁
      · subst h
        simp
      · simp [h]
    calc ∑ k ∈ s, ((liftCfg k₁ enc s₀ b (⟨none, v, S⟩ : Turing.TM2.Cfg Γ Λ σ)).stk k).length
        ≤ ∑ k ∈ s, ((S k).length + (if k = k₁ then 1 else 0)) := Finset.sum_le_sum hpt
      _ = ∑ k ∈ s, (S k).length + ∑ k ∈ s, (if k = k₁ then 1 else 0) :=
          Finset.sum_add_distrib
      _ ≤ ∑ k ∈ s, (S k).length + 1 := Nat.add_le_add_left (sum_indicator_le s k₁) _

theorem map_eq_some_cases {α β : Type} {f : α → β} {x : Option α} {y : β}
    (h : Option.map f x = some y) : ∃ d, x = some d ∧ f d = y := by
  cases x with
  | none => simp at h
  | some d => exact ⟨d, rfl, Option.some.inj h⟩

theorem iter_after_none {α : Type} (g : α → Option α) :
    ∀ k : ℕ, (flip bind g)^[k] none = none
  | 0 => rfl
  | k + 1 => by
    show (flip bind g)^[k] (flip bind g none) = none
    exact iter_after_none g k

theorem step_halted {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → Turing.TM2.Stmt Γ Λ σ) (c : Turing.TM2.Cfg Γ Λ σ) (h : c.l = none) :
    Turing.TM2.step m c = none := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => simp at h

theorem halt_unique {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → Turing.TM2.Stmt Γ Λ σ) (x : Option (Turing.TM2.Cfg Γ Λ σ))
    {n n' : ℕ} {c c' : Turing.TM2.Cfg Γ Λ σ}
    (h : (flip bind (Turing.TM2.step m))^[n] x = some c) (hc : c.l = none)
    (h' : (flip bind (Turing.TM2.step m))^[n'] x = some c') : n' ≤ n := by
  by_contra hlt
  obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 + n := ⟨n' - (n + 1), by omega⟩
  rw [Function.iterate_add_apply, h] at h'
  have hs : flip bind (Turing.TM2.step m) (some c) = none := step_halted m c hc
  have h0 : (flip bind (Turing.TM2.step m))^[k + 1] (some c) = none := by
    show (flip bind (Turing.TM2.step m))^[k] (flip bind (Turing.TM2.step m) (some c)) = none
    rw [hs]
    exact iter_after_none _ k
  rw [h0] at h'
  simp at h'

theorem main : Hypothesis → Result := by
  intro H
  have H' : ∀ f : List Bool → Bool, InPSPACE f → InP f := H
  unfold Result
  intro M p f hM
  have hO : ∀ a : List Bool, ∃ n : ℕ,
      (flip bind (Turing.TM2.step M.tm.m))^[n]
          (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) =
        some (Turing.haltList M.tm [M.outputAlphabet.symm (f a)]) := by
    intro a
    obtain ⟨e⟩ := (hM a).1
    exact ⟨e.steps, e.evals_in_steps⟩
  choose N hN using hO
  have hg : InPSPACE (fun a => par (N a)) := by
    unfold InPSPACE
    refine ⟨parityAux M, p + 1, fun a => ⟨?_, ?_⟩⟩
    · refine ⟨?_⟩
      unfold Turing.TM2Outputs
      refine ⟨N a, ?_⟩
      have h1 := parity_iter M (a.map M.inputAlphabet.symm) (N a)
      rw [hN a] at h1
      exact h1.trans (congrArg some (lift_halt M (par (N a)) (M.outputAlphabet.symm (f a))))
    · intro n c hc
      have hc' := (parity_iter M (a.map M.inputAlphabet.symm) n).symm.trans hc
      obtain ⟨d, hX, hcd⟩ := map_eq_some_cases hc'
      subst hcd
      have h1 : cfgSize (parityAux M).tm
          (liftCfg M.tm.k₁ M.outputAlphabet.symm M.tm.initialState (par n) d) ≤
            cfgSize M.tm d + 1 :=
        sum_len_lift (@Finset.univ M.tm.K M.tm.kFin) M.tm.k₁ M.outputAlphabet.symm
          M.tm.initialState (par n) d
      have h2 := (hM a).2 n d hX
      calc _ ≤ cfgSize M.tm d + 1 := h1
        _ ≤ p.eval a.length + 1 := Nat.add_le_add_right h2 1
        _ = (p + 1).eval a.length := by simp
  refine ⟨fun a => par (N a), H' _ hg, ?_⟩
  intro a n c hc hl
  have e1 : N a ≤ n := halt_unique M.tm.m _ hc hl (hN a)
  have e2 : n ≤ N a := halt_unique M.tm.m _ (hN a) rfl hc
  show par (N a) = true ↔ Odd n
  rw [le_antisymm e1 e2]
  exact par_iff n
