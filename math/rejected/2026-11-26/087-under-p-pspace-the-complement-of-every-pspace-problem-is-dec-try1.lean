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
/-- Every problem decidable in polynomial space has a complement decidable in polynomial time. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP (fun a => !f a)

-- @@ Proof
/-- Boolean negation as a self-equivalence of `Bool`. -/
def notEquiv : Bool ≃ Bool :=
  ⟨fun b => !b, fun b => !b, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩

theorem not_not' (b : Bool) : (!!b) = b := by cases b <;> rfl

/-- Relabel the output alphabet of a polynomial-time decider to decide the complement. -/
def flipOut {f : List Bool → Bool}
    (h : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b])
      (fun a => !f a) where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet.trans notEquiv
  time := h.time
  outputsFun a := by
    have hout := h.outputsFun a
    rw [← not_not' (f a)] at hout
    exact hout

theorem inP_not {f : List Bool → Bool} (hf : InP f) : InP (fun a => !f a) :=
  ⟨flipOut hf.some⟩

theorem inPSPACE_not {f : List Bool → Bool} (hf : InPSPACE f) :
    InPSPACE (fun a => !f a) := by
  obtain ⟨M, p, hM⟩ := hf
  refine ⟨{ M with outputAlphabet := M.outputAlphabet.trans notEquiv }, p, fun a => ?_⟩
  obtain ⟨⟨hout⟩, hsp⟩ := hM a
  refine ⟨⟨?_⟩, hsp⟩
  rw [← not_not' (f a)] at hout
  exact hout

theorem main : Hypothesis → Result := by
  intro hyp f hf
  exact inP_not (hyp f hf)

theorem reverse : Result → Hypothesis := by
  intro hR f hf
  have h1 : InP (fun a => !!f a) := hR (fun a => !f a) (inPSPACE_not hf)
  have e : (fun a => !!f a) = f := funext fun a => not_not' (f a)
  rw [e] at h1
  exact h1
