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
/-- The configuration after `n` steps of `M` on input `a` (or `none` after halting). -/
def iterCfg (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) (n : ℕ) :
    Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
  (flip bind (Turing.TM2.step M.tm.m))^[n]
    (some (Turing.initList M.tm (a.map M.inputAlphabet.symm)))

/-- One automaton move: on a running configuration, read its label and internal state. -/
def monStep (tm : Turing.FinTM2) {Q : Type} (δ : Q → tm.Λ → tm.σ → Q) (q : Q)
    (c : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) : Q :=
  match c with
  | some ⟨some l, v, _⟩ => δ q l v
  | _ => q

/-- State of the watching automaton after it has read the first `n` steps of the run. -/
def traceState (M : Turing.TM2ComputableAux Bool Bool) {Q : Type}
    (δ : Q → M.tm.Λ → M.tm.σ → Q) (q₀ : Q) (a : List Bool) : ℕ → Q
  | 0 => q₀
  | n + 1 => monStep M.tm δ (traceState M δ q₀ a n) (iterCfg M a n)

/-- For every polynomial-space decision machine and every finite automaton reading its
control trace (label and internal state at each step), the automaton's verdict at
halting time is decidable in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)])) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        iterCfg M a n = some c → cfgSize M.tm c ≤ p.eval a.length) →
    ∀ (Q : Type) [Fintype Q] (δ : Q → M.tm.Λ → M.tm.σ → Q) (q₀ : Q) (acc : Q → Bool),
      ∃ g : List Bool → Bool, InP g ∧
        ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
          iterCfg M a n = some c → c.l = none → g a = acc (traceState M δ q₀ a n)

-- @@ Proof
theorem iter_comm {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n] (f x) = f (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iterCfg_succ (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) (n : ℕ) :
    iterCfg M a (n + 1) = (iterCfg M a n).bind (Turing.TM2.step M.tm.m) :=
  iter_comm (flip bind (Turing.TM2.step M.tm.m)) n
    (some (Turing.initList M.tm (a.map M.inputAlphabet.symm)))

def liftStmt (tm : Turing.FinTM2) (Q : Type) (q₀ : Q) (out : Q → tm.Γ tm.k₁) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ → Turing.TM2.Stmt tm.Γ tm.Λ (tm.σ × Q)
  | .push k f S => .push k (fun s => f s.1) (liftStmt tm Q q₀ out S)
  | .peek k f S => .peek k (fun s g => (f s.1 g, s.2)) (liftStmt tm Q q₀ out S)
  | .pop k f S => .pop k (fun s g => (f s.1 g, s.2)) (liftStmt tm Q q₀ out S)
  | .load f S => .load (fun s => (f s.1, s.2)) (liftStmt tm Q q₀ out S)
  | .branch p S₁ S₂ =>
      .branch (fun s => p s.1) (liftStmt tm Q q₀ out S₁) (liftStmt tm Q q₀ out S₂)
  | .goto l => .goto (fun s => l s.1)
  | .halt =>
      .pop tm.k₁ (fun s _ => s)
        (.push tm.k₁ (fun s => out s.2) (.load (fun s => (s.1, q₀)) .halt))

def liftCfg (tm : Turing.FinTM2) {Q : Type} (q₀ : Q) (out : Q → tm.Γ tm.k₁) (q : Q)
    (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) : Turing.TM2.Cfg tm.Γ tm.Λ (tm.σ × Q) :=
  match c.l with
  | some l => ⟨some l, (c.var, q), c.stk⟩
  | none => ⟨none, (c.var, q₀), Function.update c.stk tm.k₁ (out q :: (c.stk tm.k₁).tail)⟩

def monTM (tm : Turing.FinTM2) (Q : Type) [Fintype Q] (δ : Q → tm.Λ → tm.σ → Q) (q₀ : Q)
    (out : Q → tm.Γ tm.k₁) : Turing.FinTM2 :=
  { tm with
    σ := tm.σ × Q
    initialState := (tm.initialState, q₀)
    σFin := by haveI := tm.σFin; infer_instance
    m := fun l => Turing.TM2.Stmt.load (fun s => (s.1, δ s.2 l s.1))
      (liftStmt tm Q q₀ out (tm.m l)) }

def monAux (M : Turing.TM2ComputableAux Bool Bool) (Q : Type) [Fintype Q]
    (δ : Q → M.tm.Λ → M.tm.σ → Q) (q₀ : Q) (out : Q → M.tm.Γ M.tm.k₁) :
    Turing.TM2ComputableAux Bool Bool where
  tm := monTM M.tm Q δ q₀ out
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

theorem stepAux_lift (tm : Turing.FinTM2) (Q : Type) (q₀ : Q) (out : Q → tm.Γ tm.k₁)
    (S : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (stk : ∀ k, List (tm.Γ k)) (q : Q) :
    Turing.TM2.stepAux (liftStmt tm Q q₀ out S) (v, q) stk =
      liftCfg tm q₀ out q (Turing.TM2.stepAux S v stk) := by
  induction S generalizing v stk with
  | push k f S ih => exact ih v (Function.update stk k (f v :: stk k))
  | peek k f S ih => exact ih (f v (stk k).head?) stk
  | pop k f S ih => exact ih (f v (stk k).head?) (Function.update stk k (stk k).tail)
  | load f S ih => exact ih (f v) stk
  | branch p S₁ S₂ ih₁ ih₂ =>
    show cond (p v) _ _ = liftCfg tm q₀ out q (cond (p v) _ _)
    cases p v
    · exact ih₂ v stk
    · exact ih₁ v stk
  | goto l => rfl
  | halt =>
    show (⟨none, (v, q₀), Function.update (Function.update stk tm.k₁ (stk tm.k₁).tail) tm.k₁
        (out q :: Function.update stk tm.k₁ (stk tm.k₁).tail tm.k₁)⟩ :
          Turing.TM2.Cfg tm.Γ tm.Λ (tm.σ × Q)) =
        ⟨none, (v, q₀), Function.update stk tm.k₁ (out q :: (stk tm.k₁).tail)⟩
    simp [Function.update_idem]

theorem sim (M : Turing.TM2ComputableAux Bool Bool) (Q : Type) [Fintype Q]
    (δ : Q → M.tm.Λ → M.tm.σ → Q) (q₀ : Q) (out : Q → M.tm.Γ M.tm.k₁) (a : List Bool)
    (n : ℕ) :
    iterCfg (monAux M Q δ q₀ out) a n =
      (iterCfg M a n).map (liftCfg M.tm q₀ out (traceState M δ q₀ a n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterCfg_succ (monAux M Q δ q₀ out) a n, iterCfg_succ M a n, ih]
    show _ = Option.map (liftCfg M.tm q₀ out
      (monStep M.tm δ (traceState M δ q₀ a n) (iterCfg M a n))) _
    generalize traceState M δ q₀ a n = q
    generalize iterCfg M a n = o
    rcases o with _ | ⟨_ | l, v, S⟩
    · rfl
    · rfl
    · exact congrArg some (stepAux_lift M.tm Q q₀ out (M.tm.m l) v S (δ q l v))

theorem sum_update_le (tm : Turing.FinTM2) (S : ∀ k, List (tm.Γ k))
    (L : List (tm.Γ tm.k₁)) (hL : L.length ≤ (S tm.k₁).length + 1) :
    ∑ k ∈ @Finset.univ tm.K tm.kFin, (Function.update S tm.k₁ L k).length ≤
      ∑ k ∈ @Finset.univ tm.K tm.kFin, (S k).length + 1 := by
  have h : ∀ k ∈ @Finset.univ tm.K tm.kFin,
      (Function.update S tm.k₁ L k).length ≤ (S k).length + (if k = tm.k₁ then 1 else 0) := by
    intro k _
    by_cases hk : k = tm.k₁
    · subst hk
      simpa using hL
    · rw [Function.update_of_ne hk]
      simp [hk]
  calc ∑ k ∈ @Finset.univ tm.K tm.kFin, (Function.update S tm.k₁ L k).length
      ≤ ∑ k ∈ @Finset.univ tm.K tm.kFin, ((S k).length + (if k = tm.k₁ then 1 else 0)) :=
        Finset.sum_le_sum h
    _ = ∑ k ∈ @Finset.univ tm.K tm.kFin, (S k).length + 1 := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp

theorem cfgSize_liftCfg (tm : Turing.FinTM2) (Q : Type) [Fintype Q]
    (δ : Q → tm.Λ → tm.σ → Q) (q₀ : Q) (out : Q → tm.Γ tm.k₁) (q : Q)
    (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    cfgSize (monTM tm Q δ q₀ out) (liftCfg tm q₀ out q c) ≤ cfgSize tm c + 1 := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none =>
    exact sum_update_le tm S (out q :: (S tm.k₁).tail)
      (by simp only [List.length_cons, List.length_tail]; omega)
  | some l => exact Nat.le_succ _

theorem haltList_stk_self (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₁)) :
    Turing.TM2.Cfg.stk (Turing.haltList tm s) tm.k₁ = s := by
  simp [Turing.haltList]

theorem haltList_stk_ne (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K)
    (h : k ≠ tm.k₁) : Turing.TM2.Cfg.stk (Turing.haltList tm s) k = [] := by
  simp [Turing.haltList, h]

theorem liftCfg_haltList (tm : Turing.FinTM2) (Q : Type) [Fintype Q]
    (δ : Q → tm.Λ → tm.σ → Q) (q₀ : Q) (out : Q → tm.Γ tm.k₁) (q : Q) (x : tm.Γ tm.k₁) :
    liftCfg tm q₀ out q (Turing.haltList tm [x]) =
      Turing.haltList (monTM tm Q δ q₀ out) [out q] := by
  have hstk : ∀ k, Function.update (Turing.TM2.Cfg.stk (Turing.haltList tm [x])) tm.k₁
      (out q :: (Turing.TM2.Cfg.stk (Turing.haltList tm [x]) tm.k₁).tail) k =
        Turing.TM2.Cfg.stk (Turing.haltList (monTM tm Q δ q₀ out) [out q]) k := by
    intro k
    by_cases hk : k = tm.k₁
    · subst hk
      rw [Function.update_self]
      rw [haltList_stk_self tm [x]]
      exact (haltList_stk_self (monTM tm Q δ q₀ out) [out q]).symm
    · rw [Function.update_of_ne hk, haltList_stk_ne tm [x] k hk]
      exact (haltList_stk_ne (monTM tm Q δ q₀ out) [out q] k hk).symm
  exact congrArg
    (fun S => (⟨none, (tm.initialState, q₀), S⟩ : Turing.TM2.Cfg tm.Γ tm.Λ (tm.σ × Q)))
    (funext hstk)

theorem iterCfg_after_halt (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) {n : ℕ}
    {c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ} (hn : iterCfg M a n = some c)
    (hc : c.l = none) : ∀ k, iterCfg M a (n + k + 1) = none := by
  intro k
  induction k with
  | zero =>
    show iterCfg M a (n + 1) = none
    rw [iterCfg_succ, hn]
    obtain ⟨l, v, S⟩ := c
    change l = none at hc
    subst hc
    rfl
  | succ k ih =>
    show iterCfg M a (n + k + 1 + 1) = none
    rw [iterCfg_succ, ih]
    rfl

theorem halt_unique (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) {n m : ℕ}
    {c c' : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ}
    (hn : iterCfg M a n = some c) (hc : c.l = none)
    (hm : iterCfg M a m = some c') (hc' : c'.l = none) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
    rw [iterCfg_after_halt M a hn hc k] at hm
    cases hm
  · exact h
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
    rw [iterCfg_after_halt M a hm hc' k] at hn
    cases hn

theorem main : Hypothesis → Result := by
  intro H f M p hM Q _ δ q₀ acc
  let out : Q → M.tm.Γ M.tm.k₁ := fun q => M.outputAlphabet.symm (acc q)
  let N : List Bool → ℕ := fun a => (Classical.choice (hM a).1).1
  have hN : ∀ a, iterCfg M a (N a) =
      some (Turing.haltList M.tm [M.outputAlphabet.symm (f a)]) :=
    fun a => (Classical.choice (hM a).1).2
  let g : List Bool → Bool := fun a => acc (traceState M δ q₀ a (N a))
  have hP : InPSPACE g := by
    unfold InPSPACE
    refine ⟨monAux M Q δ q₀ out, p + 1, fun a => ⟨?_, ?_⟩⟩
    · have h1 : iterCfg (monAux M Q δ q₀ out) a (N a) =
          some (Turing.haltList (monTM M.tm Q δ q₀ out)
            [out (traceState M δ q₀ a (N a))]) := by
        rw [sim, hN a]
        exact congrArg some (liftCfg_haltList M.tm Q δ q₀ out
          (traceState M δ q₀ a (N a)) (M.outputAlphabet.symm (f a)))
      exact ⟨⟨N a, h1⟩⟩
    · intro n c hc
      change iterCfg (monAux M Q δ q₀ out) a n = some c at hc
      rw [sim] at hc
      obtain ⟨c₀, hc₀, rfl⟩ : ∃ c₀, iterCfg M a n = some c₀ ∧
          liftCfg M.tm q₀ out (traceState M δ q₀ a n) c₀ = c := by
        revert hc
        cases iterCfg M a n with
        | none => intro hc; simp at hc
        | some c₀ => intro hc; exact ⟨c₀, rfl, Option.some.inj hc⟩
      have h2 := (hM a).2 n c₀ hc₀
      have h3 := cfgSize_liftCfg M.tm Q δ q₀ out (traceState M δ q₀ a n) c₀
      rw [Polynomial.eval_add, Polynomial.eval_one]
      exact le_trans h3 (Nat.add_le_add_right h2 1)
  refine ⟨g, H g hP, ?_⟩
  intro a n c hn hc
  have := halt_unique M a hn hc (hN a) rfl
  subst this
  rfl
