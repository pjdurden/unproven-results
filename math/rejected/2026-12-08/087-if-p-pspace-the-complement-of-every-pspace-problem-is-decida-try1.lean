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
/-- The complement of every polynomial-space decision problem is decidable in polynomial time
(coPSPACE ⊆ P). -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP (fun a => !f a)

-- @@ Proof
/-- Boolean negation as an equivalence. -/
def boolNotEquiv : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun b => by cases b <;> rfl

/-- The same machine, with its output symbol read through Boolean negation. -/
def negAux (M : Turing.TM2ComputableAux Bool Bool) : Turing.TM2ComputableAux Bool Bool where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet.trans boolNotEquiv

theorem negAux_symm (M : Turing.TM2ComputableAux Bool Bool) (b : Bool) :
    (M.outputAlphabet.trans boolNotEquiv).symm (!b) = M.outputAlphabet.symm b := by
  cases b <;> rfl

/-- PSPACE is closed under complement: reuse the same machine, reinterpreting its output
symbol through Boolean negation. -/
theorem inPSPACE_not {f : List Bool → Bool} (h : InPSPACE f) :
    InPSPACE (fun a => !f a) := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨negAux M, p, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := hM a
  refine ⟨?_, h2⟩
  show Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
    (some [(M.outputAlphabet.trans boolNotEquiv).symm (!f a)]))
  rw [negAux_symm M (f a)]
  exact h1

theorem main : Hypothesis → Result := fun h f hf => h _ (inPSPACE_not hf)

theorem reverse : Result → Hypothesis := by
  intro h f hf
  have h2 : InP (fun a => !(!f a)) := h _ (inPSPACE_not hf)
  have e : (fun a => !(!f a)) = f := funext fun a => Bool.not_not (f a)
  rw [e] at h2
  exact h2
