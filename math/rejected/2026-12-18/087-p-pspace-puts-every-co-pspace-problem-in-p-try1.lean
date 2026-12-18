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
/-- Every decision problem whose complement is decidable in polynomial space is decidable
in polynomial time (coPSPACE is contained in P). -/
def Result : Prop :=
  ∀ g : List Bool → Bool, InPSPACE (fun a => !g a) → InP g

-- @@ Proof
/-- Boolean negation as a self-equivalence of `Bool`. -/
def flipB : Bool ≃ Bool :=
  ⟨not, not, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩

/-- PSPACE is closed under complement: reinterpret the output symbol through negation. -/
theorem inPSPACE_compl (f : List Bool → Bool) (h : InPSPACE f) :
    InPSPACE (fun a => !f a) := by
  unfold InPSPACE at h ⊢
  obtain ⟨M, p, hM⟩ := h
  refine ⟨⟨M.tm, M.inputAlphabet, M.outputAlphabet.trans flipB⟩, p, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := hM a
  have hout : (M.outputAlphabet.trans flipB).symm (!f a) = M.outputAlphabet.symm (f a) := by
    first
      | (rw [Equiv.symm_trans_apply]; congr 1; cases f a <;> rfl)
      | (show M.outputAlphabet.symm (flipB.symm (!f a)) = M.outputAlphabet.symm (f a)
         congr 1
         cases f a <;> rfl)
      | (simp [flipB, Equiv.symm_trans_apply])
  refine ⟨?_, h2⟩
  show Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
      (some [(M.outputAlphabet.trans flipB).symm (!f a)]))
  rw [hout]
  exact h1

theorem main : Hypothesis → Result := by
  intro hyp g h
  have h2 := inPSPACE_compl _ h
  have e : (fun a : List Bool => !(!g a)) = g := by
    funext a
    cases g a <;> rfl
  apply hyp
  first
    | (rw [← e]; exact h2)
    | (simpa using h2)

theorem reverse : Result → Hypothesis := by
  intro r f hf
  exact r f (inPSPACE_compl f hf)
