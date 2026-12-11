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
/-- The configuration of the finite TM2 machine `tm` after `n` steps on input `s`
(`none` once the machine has halted and is stepped again). -/
def runCfg (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (n : ℕ) :
    Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :=
  (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm s))

/-- The list of program labels (instructions) executed during the first `n` steps on input `s`. -/
def labelTrace (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) : ℕ → List tm.Λ
  | 0 => []
  | n + 1 => labelTrace tm s n ++ ((runCfg tm s n).bind (fun c => c.l)).toList

/-- For every finite TM2 machine that halts on every input with a one-symbol output while using
polynomially many stack cells, and every finite automaton reading program labels, the predicate
"the automaton accepts the instruction trace of the run on `a`" is decidable in polynomial time. -/
def Result : Prop :=
  ∀ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    (∀ a : List Bool,
      (∃ b : Bool, Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
          (some [M.outputAlphabet.symm b]))) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        runCfg M.tm (a.map M.inputAlphabet.symm) n = some c →
          cfgSize M.tm c ≤ p.eval a.length) →
    ∀ (S : Type) [Fintype S] (δ : S → M.tm.Λ → S) (s₀ : S) (acc : S → Bool)
      (g : List Bool → Bool),
      (∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        runCfg M.tm (a.map M.inputAlphabet.symm) n = some c → c.l = none →
          g a = acc ((labelTrace M.tm (a.map M.inputAlphabet.symm) n).foldl δ s₀)) →
      InP g

-- @@ Proof
section Instr

variable {K : Type} {Γ : K → Type} {Λ σ S : Type}

/-- Instrumented statement: an automaton state rides along with the machine state, reads each
label jumped to, and at halting the output symbol is replaced by `out` of the automaton state. -/
def trStmt (δ : S → Λ → S) (dI : S) (k₁ : K) (out : S → Γ k₁) :
    Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ (σ × S)
  | .push k f q => .push k (fun x => f x.1) (trStmt δ dI k₁ out q)
  | .peek k f q => .peek k (fun x o => (f x.1 o, x.2)) (trStmt δ dI k₁ out q)
  | .pop k f q => .pop k (fun x o => (f x.1 o, x.2)) (trStmt δ dI k₁ out q)
  | .load a q => .load (fun x => (a x.1, x.2)) (trStmt δ dI k₁ out q)
  | .branch f q₁ q₂ =>
      .branch (fun x => f x.1) (trStmt δ dI k₁ out q₁) (trStmt δ dI k₁ out q₂)
  | .goto f => .load (fun x => (x.1, δ x.2 (f x.1))) (.goto (fun x => f x.1))
  | .halt =>
      .pop k₁ (fun x _ => x) (.push k₁ (fun x => out x.2) (.load (fun x => (x.1, dI)) .halt))

variable [DecidableEq K]

def trCfg (δ : S → Λ → S) (dI : S) (k₁ : K) (out : S → Γ k₁) (d : S)
    (c : Turing.TM2.Cfg Γ Λ σ) : Turing.TM2.Cfg Γ Λ (σ × S) :=
  match c.l with
  | some q => ⟨some q, (c.var, δ d q), c.stk⟩
  | none => ⟨none, (c.var, dI), Function.update c.stk k₁ (out d :: (c.stk k₁).tail)⟩

theorem stepAux_tr (δ : S → Λ → S) (dI : S) (k₁ : K) (out : S → Γ k₁)
    (Q : Turing.TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (d : S) (T : ∀ k, List (Γ k)),
      Turing.TM2.stepAux (trStmt δ dI k₁ out Q) (v, d) T =
        trCfg δ dI k₁ out d (Turing.TM2.stepAux Q v T) := by
  induction Q with
  | push k f q ih =>
    intro v d T
    exact ih v d (Function.update T k (f v :: T k))
  | peek k f q ih =>
    intro v d T
    exact ih (f v (T k).head?) d T
  | pop k f q ih =>
    intro v d T
    exact ih (f v (T k).head?) d (Function.update T k (T k).tail)
  | load a q ih =>
    intro v d T
    exact ih (a v) d T
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v d T
    cases h : f v
    · simp [trStmt, Turing.TM2.stepAux, h, ih₁, ih₂]
    · simp [trStmt, Turing.TM2.stepAux, h, ih₁, ih₂]
  | goto f =>
    intro v d T
    rfl
  | halt =>
    intro v d T
    simp [trStmt, Turing.TM2.stepAux, trCfg]

theorem run_tr (m : Λ → Turing.TM2.Stmt Γ Λ σ) (δ : S → Λ → S) (dI : S) (k₁ : K)
    (out : S → Γ k₁) (c₀ : Turing.TM2.Cfg Γ Λ σ) (D : ℕ → S)
    (hD : ∀ (n : ℕ) (c : Turing.TM2.Cfg Γ Λ σ) (q : Λ),
      (flip bind (Turing.TM2.step m))^[n] (some c₀) = some c →
      c.l = some q → D (n + 1) = δ (D n) q) :
    ∀ n : ℕ,
      (flip bind (Turing.TM2.step (fun q => trStmt δ dI k₁ out (m q))))^[n]
          (some (trCfg δ dI k₁ out (D 0) c₀)) =
        Option.map (trCfg δ dI k₁ out (D n)) ((flip bind (Turing.TM2.step m))^[n] (some c₀)) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases hn : (flip bind (Turing.TM2.step m))^[n] (some c₀) with
    | none => rfl
    | some c =>
      obtain ⟨l, v, T⟩ := c
      cases l with
      | none => rfl
      | some q =>
        have hq : D (n + 1) = δ (D n) q := hD n _ q hn rfl
        show some (Turing.TM2.stepAux (trStmt δ dI k₁ out (m q)) (v, δ (D n) q) T) =
          some (trCfg δ dI k₁ out (D (n + 1)) (Turing.TM2.stepAux (m q) v T))
        rw [hq, stepAux_tr]

theorem length_update_le (T : ∀ k, List (Γ k)) (k₁ : K) (z : Γ k₁) (k : K) :
    (Function.update T k₁ (z :: (T k₁).tail) k).length ≤ (T k).length + 1 := by
  by_cases h : k = k₁
  · subst h
    simp
  · simp [h]

theorem sum_trCfg_le [Fintype K] (δ : S → Λ → S) (dI : S) (k₁ : K) (out : S → Γ k₁) (d : S)
    (c : Turing.TM2.Cfg Γ Λ σ) :
    ∑ k, ((trCfg δ dI k₁ out d c).stk k).length ≤ ∑ k, (c.stk k).length + Fintype.card K := by
  obtain ⟨l, v, T⟩ := c
  cases l with
  | some q =>
    show ∑ k, (T k).length ≤ ∑ k, (T k).length + Fintype.card K
    exact Nat.le_add_right _ _
  | none =>
    show ∑ k, (Function.update T k₁ (out d :: (T k₁).tail) k).length ≤
      ∑ k, (T k).length + Fintype.card K
    calc ∑ k, (Function.update T k₁ (out d :: (T k₁).tail) k).length
        ≤ ∑ k, ((T k).length + 1) :=
          Finset.sum_le_sum (fun k _ => length_update_le T k₁ (out d) k)
      _ = ∑ k, (T k).length + Fintype.card K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end Instr

theorem map_eq_some_aux {α β : Type} (f : α → β) (x : Option α) (y : β)
    (h : Option.map f x = some y) : ∃ c, x = some c ∧ f c = y := by
  cases x with
  | none => simp at h
  | some c => exact ⟨c, rfl, Option.some.inj h⟩

/-- The instrumented machine. -/
def instrTM (tm : Turing.FinTM2) {S : Type} [Fintype S] (δ : S → tm.Λ → S) (s₀ : S)
    (out : S → tm.Γ tm.k₁) : Turing.FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := tm.Γ
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ × S
  initialState := (tm.initialState, δ s₀ tm.main)
  σFin := by letI := tm.σFin; infer_instance
  Γk₀Fin := tm.Γk₀Fin
  m := fun q => trStmt δ (δ s₀ tm.main) tm.k₁ out (tm.m q)

def outF (M : Turing.TM2ComputableAux Bool Bool) {S : Type} (acc : S → Bool) (d : S) :
    M.tm.Γ M.tm.k₁ :=
  M.outputAlphabet.symm (acc d)

def autoState (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) {S : Type} (δ : S → tm.Λ → S)
    (s₀ : S) (n : ℕ) : S :=
  (labelTrace tm s n).foldl δ s₀

theorem trace_step (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) {S : Type}
    (δ : S → tm.Λ → S) (s₀ : S) (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) (q : tm.Λ)
    (hc : (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm s)) = some c)
    (hq : c.l = some q) :
    autoState tm s δ s₀ (n + 1) = δ (autoState tm s δ s₀ n) q := by
  have hc' : runCfg tm s n = some c := hc
  simp [autoState, labelTrace, hc', hq]

theorem update_haltList (tm : Turing.FinTM2) (y z : tm.Γ tm.k₁) :
    Function.update (Turing.TM2.Cfg.stk (Turing.haltList tm [y])) tm.k₁
        (z :: (Turing.TM2.Cfg.stk (Turing.haltList tm [y]) tm.k₁).tail) =
      Turing.TM2.Cfg.stk (Turing.haltList tm [z]) := by
  funext k
  by_cases h : k = tm.k₁
  · subst h
    simp [Turing.haltList]
  · simp [Turing.haltList, h]

theorem halt_tr (tm : Turing.FinTM2) {S : Type} [Fintype S] (δ : S → tm.Λ → S) (s₀ : S)
    (out : S → tm.Γ tm.k₁) (d : S) (y : tm.Γ tm.k₁) :
    trCfg δ (δ s₀ tm.main) tm.k₁ out d (Turing.haltList tm [y]) =
      (Turing.haltList (instrTM tm δ s₀ out) [out d] : Turing.TM2.Cfg tm.Γ tm.Λ (tm.σ × S)) := by
  show (⟨none, (tm.initialState, δ s₀ tm.main),
      Function.update (Turing.TM2.Cfg.stk (Turing.haltList tm [y])) tm.k₁
        (out d :: (Turing.TM2.Cfg.stk (Turing.haltList tm [y]) tm.k₁).tail)⟩ :
      Turing.TM2.Cfg tm.Γ tm.Λ (tm.σ × S)) =
    ⟨none, (tm.initialState, δ s₀ tm.main), Turing.TM2.Cfg.stk (Turing.haltList tm [out d])⟩
  rw [update_haltList]

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro M p hM S _ δ s₀ acc g hg
  refine hyp g ?_
  unfold InPSPACE
  refine ⟨⟨instrTM M.tm δ s₀ (outF M acc), M.inputAlphabet, M.outputAlphabet⟩,
    p + Polynomial.C (@Fintype.card M.tm.K M.tm.kFin), fun a => ?_⟩
  obtain ⟨⟨b, ⟨ev⟩⟩, hsp⟩ := hM a
  unfold Turing.TM2Outputs at ev
  have hD : ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) (q : M.tm.Λ),
      (flip bind (Turing.TM2.step M.tm.m))^[n]
          (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
      c.l = some q →
      autoState M.tm (a.map M.inputAlphabet.symm) δ s₀ (n + 1) =
        δ (autoState M.tm (a.map M.inputAlphabet.symm) δ s₀ n) q :=
    fun n c q hc hq => trace_step M.tm _ δ s₀ n c q hc hq
  have E := run_tr M.tm.m δ (δ s₀ M.tm.main) M.tm.k₁ (outF M acc)
    (Turing.initList M.tm (a.map M.inputAlphabet.symm))
    (autoState M.tm (a.map M.inputAlphabet.symm) δ s₀) hD
  refine ⟨?_, ?_⟩
  · have hT : (flip bind (Turing.TM2.step M.tm.m))^[ev.1]
        (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) =
        some (Turing.haltList M.tm [M.outputAlphabet.symm b]) := ev.2
    have hga : g a =
        acc (autoState M.tm (a.map M.inputAlphabet.symm) δ s₀ ev.1) :=
      hg a ev.1 _ hT rfl
    refine ⟨?_⟩
    unfold Turing.TM2Outputs
    refine ⟨ev.1, ?_⟩
    rw [hga]
    exact ((E ev.1).trans
      (congrArg (Option.map (trCfg δ (δ s₀ M.tm.main) M.tm.k₁ (outF M acc)
        (autoState M.tm (a.map M.inputAlphabet.symm) δ s₀ ev.1))) hT)).trans
      (congrArg some (halt_tr M.tm δ s₀ (outF M acc)
        (autoState M.tm (a.map M.inputAlphabet.symm) δ s₀ ev.1)
        (M.outputAlphabet.symm b)))
  · intro n c' hc'
    have E2 := (E n).symm.trans hc'
    obtain ⟨c, hc, hcc⟩ := map_eq_some_aux _ _ _ E2
    subst hcc
    have hp := hsp n c hc
    letI : Fintype M.tm.K := M.tm.kFin
    have hs := sum_trCfg_le δ (δ s₀ M.tm.main) M.tm.k₁ (outF M acc)
      (autoState M.tm (a.map M.inputAlphabet.symm) δ s₀ n) c
    rw [Polynomial.eval_add, Polynomial.eval_C]
    exact le_trans hs (Nat.add_le_add_right hp _)
