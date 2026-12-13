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
open Turing

/-- The run of `tm` on input `s` is in a halted configuration (no current label) after
exactly `n` steps. -/
def HaltsAt (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (n : ℕ) : Prop :=
  ∃ c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
    (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm s)) = some c ∧
      c.l = none

open Classical in
/-- The running time of `tm` on input `s`: the step at which it halts (0 if it never halts). -/
def runTime (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) : ℕ :=
  if h : ∃ n, HaltsAt tm s n then Classical.choose h else 0

/-- `isOdd n` is `true` exactly when `n` is odd. -/
def isOdd : ℕ → Bool
  | 0 => false
  | n + 1 => !isOdd n

/-- For every polynomial-space TM2 decider `M`, the parity of its running time is
decidable in polynomial time. -/
def Result : Prop :=
  ∀ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ) (f : List Bool → Bool),
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)])) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length) →
    InP (fun a => isOdd (runTime M.tm (a.map M.inputAlphabet.symm)))

-- @@ Proof
open Turing

theorem iter_none {α : Type*} (f : α → Option α) :
    ∀ k : ℕ, (flip bind f)^[k] (none : Option α) = none
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', iter_none f k]
      rfl

theorem after_halt {α : Type*} (f : α → Option α) (x : Option α) (n : ℕ) (c : α)
    (hc : (flip bind f)^[n] x = some c) (hf : f c = none) (k : ℕ) :
    (flip bind f)^[k + (n + 1)] x = none := by
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', hc]
  show (flip bind f)^[k] (f c) = none
  rw [hf]
  exact iter_none f k

theorem halt_step_none (tm : FinTM2) (e : TM2.Cfg tm.Γ tm.Λ tm.σ) (he : e.l = none) :
    TM2.step tm.m e = none := by
  rcases e with ⟨_ | q, v, S⟩
  · rfl
  · exact absurd he (by simp)

theorem haltsAt_unique (tm : FinTM2) (s : List (tm.Γ tm.k₀)) {n m : ℕ}
    (hn : HaltsAt tm s n) (hm : HaltsAt tm s m) : n = m := by
  obtain ⟨c, hc, hcl⟩ := hn
  obtain ⟨d, hd, hdl⟩ := hm
  rcases lt_trichotomy n m with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k, m = k + (n + 1) := ⟨m - (n + 1), by omega⟩
    rw [hk, after_halt _ _ n c hc (halt_step_none tm c hcl) k] at hd
    exact absurd hd (by simp)
  · exact h
  · obtain ⟨k, hk⟩ : ∃ k, n = k + (m + 1) := ⟨n - (m + 1), by omega⟩
    rw [hk, after_halt _ _ m d hd (halt_step_none tm d hdl) k] at hc
    exact absurd hc (by simp)

theorem runTime_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (T : ℕ) (hT : HaltsAt tm s T) :
    runTime tm s = T := by
  have h : ∃ n, HaltsAt tm s n := ⟨T, hT⟩
  unfold runTime
  rw [dif_pos h]
  exact haltsAt_unique tm s (Classical.choose_spec h) hT

/-- Translate an instruction to the parity-tracking machine. -/
def trStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt tm.Γ (Option tm.Λ) (tm.σ × Bool)
  | TM2.Stmt.push k f q => TM2.Stmt.push k (fun v => f v.1) (trStmt tm q)
  | TM2.Stmt.peek k f q => TM2.Stmt.peek k (fun v o => (f v.1 o, v.2)) (trStmt tm q)
  | TM2.Stmt.pop k f q => TM2.Stmt.pop k (fun v o => (f v.1 o, v.2)) (trStmt tm q)
  | TM2.Stmt.load a q => TM2.Stmt.load (fun v => (a v.1, v.2)) (trStmt tm q)
  | TM2.Stmt.branch p q₁ q₂ =>
      TM2.Stmt.branch (fun v => p v.1) (trStmt tm q₁) (trStmt tm q₂)
  | TM2.Stmt.goto l => TM2.Stmt.goto (fun v => some (l v.1))
  | TM2.Stmt.halt => TM2.Stmt.goto (fun _ => none)

def liftCfg (tm : FinTM2) (b : Bool) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    TM2.Cfg tm.Γ (Option tm.Λ) (tm.σ × Bool) :=
  ⟨some c.l, (c.var, b), c.stk⟩

theorem stepAux_tr (tm : FinTM2) (s : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    ∀ (v : tm.σ) (b : Bool) (S : ∀ k, List (tm.Γ k)),
      TM2.stepAux (trStmt tm s) (v, b) S = liftCfg tm b (TM2.stepAux s v S) := by
  induction s with
  | push k f q ih =>
    intro v b S
    exact ih v b (Function.update S k (f v :: S k))
  | peek k f q ih =>
    intro v b S
    exact ih (f v (S k).head?) b S
  | pop k f q ih =>
    intro v b S
    exact ih (f v (S k).head?) b (Function.update S k (S k).tail)
  | load a q ih =>
    intro v b S
    exact ih (a v) b S
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v b S
    show cond (p v) (TM2.stepAux (trStmt tm q₁) (v, b) S)
        (TM2.stepAux (trStmt tm q₂) (v, b) S) =
      liftCfg tm b (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S))
    cases p v
    · exact ih₂ v b S
    · exact ih₁ v b S
  | goto l =>
    intro v b S
    rfl
  | halt =>
    intro v b S
    rfl

/-- The parity-tracking machine built from `M`. -/
def parityTM (M : TM2ComputableAux Bool Bool) : FinTM2 where
  K := M.tm.K
  kDecidableEq := M.tm.kDecidableEq
  kFin := M.tm.kFin
  k₀ := M.tm.k₀
  k₁ := M.tm.k₁
  Γ := M.tm.Γ
  Λ := Option M.tm.Λ
  main := some M.tm.main
  ΛFin := by haveI := M.tm.ΛFin; infer_instance
  σ := M.tm.σ × Bool
  initialState := (M.tm.initialState, false)
  σFin := by haveI := M.tm.σFin; infer_instance
  Γk₀Fin := M.tm.Γk₀Fin
  m := fun q => match q with
    | some q => TM2.Stmt.load (fun v => (v.1, !v.2)) (trStmt M.tm (M.tm.m q))
    | none => TM2.Stmt.pop M.tm.k₁ (fun v _ => v)
        (TM2.Stmt.push M.tm.k₁ (fun v => M.outputAlphabet.symm v.2)
          (TM2.Stmt.load (fun _ => (M.tm.initialState, false)) TM2.Stmt.halt))

def parityAux (M : TM2ComputableAux Bool Bool) : TM2ComputableAux Bool Bool where
  tm := parityTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

theorem step_lift (M : TM2ComputableAux Bool Bool) (b : Bool)
    (c c' : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) (h : TM2.step M.tm.m c = some c') :
    TM2.step (parityTM M).m (liftCfg M.tm b c) = some (liftCfg M.tm (!b) c') := by
  rcases c with ⟨_ | q, v, S⟩
  · exact absurd (show (none : Option (TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ)) = some c' from h)
      (by simp)
  · have h' : some (TM2.stepAux (M.tm.m q) v S) = some c' := h
    cases h'
    exact congrArg some (stepAux_tr M.tm (M.tm.m q) v (!b) S)

theorem iter_lift (M : TM2ComputableAux Bool Bool) (c0 : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (n : ℕ) (c : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      (flip bind (TM2.step M.tm.m))^[n] (some c0) = some c →
      (flip bind (TM2.step (parityTM M).m))^[n] (some (liftCfg M.tm false c0)) =
        some (liftCfg M.tm (isOdd n) c) := by
  intro n
  induction n with
  | zero =>
    intro c h
    have h' : some c0 = some c := h
    cases h'
    rfl
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    rcases hn : (flip bind (TM2.step M.tm.m))^[n] (some c0) with _ | c1
    · rw [hn] at h
      exact absurd (show (none : Option (TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ)) = some c from h)
        (by simp)
    · rw [hn] at h
      have h2 : TM2.step M.tm.m c1 = some c := h
      rw [Function.iterate_succ_apply', ih c1 hn]
      exact step_lift M (isOdd n) c1 c h2

theorem haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    TM2.Cfg.stk (haltList tm s) tm.k₁ = s := by
  exact dif_pos rfl

theorem haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K) (hk : k ≠ tm.k₁) :
    TM2.Cfg.stk (haltList tm s) k = [] := by
  exact dif_neg hk

theorem halt_stk_swap (tm : FinTM2) (x e : tm.Γ tm.k₁) :
    Function.update
        (Function.update (TM2.Cfg.stk (haltList tm [x])) tm.k₁
          (TM2.Cfg.stk (haltList tm [x]) tm.k₁).tail) tm.k₁
        (e :: Function.update (TM2.Cfg.stk (haltList tm [x])) tm.k₁
          (TM2.Cfg.stk (haltList tm [x]) tm.k₁).tail tm.k₁)
      = TM2.Cfg.stk (haltList tm [e]) := by
  funext k
  rcases eq_or_ne k tm.k₁ with rfl | hk
  · simp [haltList_stk_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk, haltList_stk_ne tm _ k hk,
      haltList_stk_ne tm _ k hk]

theorem post_step (M : TM2ComputableAux Bool Bool) (b : Bool) (x : M.tm.Γ M.tm.k₁) :
    TM2.step (parityTM M).m (liftCfg M.tm b (haltList M.tm [x])) =
      some (haltList (parityTM M) [M.outputAlphabet.symm b]) :=
  congrArg (fun S => some (⟨none, (M.tm.initialState, false), S⟩ :
      TM2.Cfg M.tm.Γ (Option M.tm.Λ) (M.tm.σ × Bool)))
    (halt_stk_swap M.tm x (M.outputAlphabet.symm b))

theorem cfgSize_lift (M : TM2ComputableAux Bool Bool) (b : Bool)
    (c : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :
    cfgSize (parityTM M) (liftCfg M.tm b c) = cfgSize M.tm c := rfl

theorem cfgSize_halt (M : TM2ComputableAux Bool Bool) (e x : M.tm.Γ M.tm.k₁) :
    cfgSize (parityTM M) (haltList (parityTM M) [e]) = cfgSize M.tm (haltList M.tm [x]) := by
  show ∑ k ∈ @Finset.univ M.tm.K M.tm.kFin, (TM2.Cfg.stk (haltList M.tm [e]) k).length =
    ∑ k ∈ @Finset.univ M.tm.K M.tm.kFin, (TM2.Cfg.stk (haltList M.tm [x]) k).length
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rcases eq_or_ne k M.tm.k₁ with rfl | hk
  · simp [haltList_stk_self]
  · rw [haltList_stk_ne _ _ _ hk, haltList_stk_ne _ _ _ hk]

theorem parity_pspace (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (f : List Bool → Bool)
    (hM : ∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)])) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length) :
    InPSPACE (fun a => isOdd (runTime M.tm (a.map M.inputAlphabet.symm))) := by
  unfold InPSPACE
  refine ⟨parityAux M, p, fun a => ?_⟩
  obtain ⟨⟨ho⟩, hsp⟩ := hM a
  unfold TM2Outputs at ho
  obtain ⟨T, hT0⟩ := ho
  have hT : (flip bind (TM2.step M.tm.m))^[T]
      (some (initList M.tm (a.map M.inputAlphabet.symm))) =
        some (haltList M.tm [M.outputAlphabet.symm (f a)]) := hT0
  have hrt : runTime M.tm (a.map M.inputAlphabet.symm) = T :=
    runTime_eq M.tm _ T (by unfold HaltsAt; exact ⟨_, hT, rfl⟩)
  have h1 : ∀ n ≤ T, ∃ c, (flip bind (TM2.step M.tm.m))^[n]
      (some (initList M.tm (a.map M.inputAlphabet.symm))) = some c := by
    intro n hn
    rcases h : (flip bind (TM2.step M.tm.m))^[n]
        (some (initList M.tm (a.map M.inputAlphabet.symm))) with _ | c
    · exfalso
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
      have e : (flip bind (TM2.step M.tm.m))^[T]
          (some (initList M.tm (a.map M.inputAlphabet.symm))) = none := by
        rw [hk, Nat.add_comm n k, Function.iterate_add_apply, h, iter_none]
      exact absurd (hT.symm.trans e) (by simp)
    · exact ⟨c, rfl⟩
  have h2 : (flip bind (TM2.step (parityTM M).m))^[T + 1]
      (some (liftCfg M.tm false (initList M.tm (a.map M.inputAlphabet.symm)))) =
        some (haltList (parityTM M) [M.outputAlphabet.symm (isOdd T)]) := by
    rw [Function.iterate_succ_apply', iter_lift M _ T _ hT]
    exact post_step M (isOdd T) _
  have h3 : ∀ k, (flip bind (TM2.step (parityTM M).m))^[k + (T + 1 + 1)]
      (some (liftCfg M.tm false (initList M.tm (a.map M.inputAlphabet.symm)))) = none :=
    fun k => after_halt _ _ (T + 1) _ h2 rfl k
  refine ⟨⟨?_⟩, ?_⟩
  · unfold TM2Outputs
    refine ⟨T + 1, ?_⟩
    show (flip bind (TM2.step (parityTM M).m))^[T + 1]
        (some (liftCfg M.tm false (initList M.tm (a.map M.inputAlphabet.symm)))) =
      some (haltList (parityTM M)
        [M.outputAlphabet.symm (isOdd (runTime M.tm (a.map M.inputAlphabet.symm)))])
    rw [hrt]
    exact h2
  · intro n c hc
    by_cases hle : n ≤ T
    · obtain ⟨c1, hc1⟩ := h1 n hle
      have e' := Option.some.inj ((iter_lift M _ n c1 hc1).symm.trans hc)
      rw [← e']
      exact (cfgSize_lift M _ c1).trans_le (hsp n c1 hc1)
    · by_cases heq : n = T + 1
      · subst heq
        have e' := Option.some.inj (h2.symm.trans hc)
        rw [← e']
        exact (cfgSize_halt M (M.outputAlphabet.symm (isOdd T))
          (M.outputAlphabet.symm (f a))).trans_le (hsp T _ hT)
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + (T + 1 + 1) := ⟨n - (T + 1 + 1), by omega⟩
        exact absurd ((h3 k).symm.trans hc) (by simp)

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro M p f hM
  exact H _ (parity_pspace M p f hM)
