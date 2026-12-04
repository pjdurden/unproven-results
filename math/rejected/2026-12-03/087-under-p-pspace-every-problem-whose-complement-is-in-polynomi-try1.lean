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
/-- coPSPACE ⊆ P: any decision problem whose complement is decidable in polynomial space
is decidable in polynomial time. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE (fun a => !f a) → InP f

-- @@ Proof
/-- Bit flip as an equivalence of `Bool`. -/
def flipBit : Bool ≃ Bool :=
  ⟨not, not, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩

/-- Polynomial space is closed under complement: relabel the output symbol by a bit flip. -/
theorem inPSPACE_neg {f g : List Bool → Bool} (hg : ∀ a, g a = !f a)
    (h : InPSPACE f) : InPSPACE g := by
  obtain ⟨M, p, hM⟩ := h
  have hflip : ∀ b : Bool,
      (M.outputAlphabet.trans flipBit).symm (!b) = M.outputAlphabet.symm b := by
    intro b
    cases b <;> first | rfl | simp [flipBit, Equiv.symm_trans_apply]
  refine ⟨⟨M.tm, M.inputAlphabet, M.outputAlphabet.trans flipBit⟩, p,
    fun a => ⟨?_, (hM a).2⟩⟩
  show Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
    (some [(M.outputAlphabet.trans flipBit).symm (g a)]))
  rw [hg a, hflip]
  exact (hM a).1

theorem main : Hypothesis → Result := by
  intro H f hf
  exact H f (inPSPACE_neg (g := f) (f := fun a => !f a) (fun a => by simp) hf)

theorem reverse : Result → Hypothesis := by
  intro R f hf
  exact R f (inPSPACE_neg (g := fun a => !f a) (f := f) (fun a => rfl) hf)
