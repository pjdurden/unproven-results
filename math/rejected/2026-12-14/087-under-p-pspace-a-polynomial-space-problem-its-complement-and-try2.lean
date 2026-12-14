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
/-- Boolean negation as a self-equivalence of `Bool`. -/
def notEquiv : Bool ≃ Bool := ⟨not, not, fun b => Bool.not_not b, fun b => Bool.not_not b⟩

def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    InP f ∧ InP (fun a => !f a) ∧ InP (fun a => f (a.map not)) ∧
      InP (fun a => !f (a.map not))

-- @@ Proof
theorem compl_pspace {f : List Bool → Bool} (h : InPSPACE f) :
    InPSPACE (fun a => !f a) := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet,
            outputAlphabet := M.outputAlphabet.trans notEquiv }, p, fun a => ?_⟩
  have e : (M.outputAlphabet.trans notEquiv).symm (!f a) = M.outputAlphabet.symm (f a) := by
    show M.outputAlphabet.symm (!(!f a)) = M.outputAlphabet.symm (f a)
    rw [Bool.not_not]
  obtain ⟨h1, h2⟩ := hM a
  refine ⟨?_, h2⟩
  show Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
    (some [(M.outputAlphabet.trans notEquiv).symm (!f a)]))
  rw [e]
  exact h1

theorem flip_pspace {f : List Bool → Bool} (h : InPSPACE f) :
    InPSPACE (fun a => f (a.map not)) := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet.trans notEquiv,
            outputAlphabet := M.outputAlphabet }, p, fun a => ?_⟩
  have e : a.map (M.inputAlphabet.trans notEquiv).symm
      = (a.map not).map M.inputAlphabet.symm := by
    rw [List.map_map]
    rfl
  obtain ⟨h1, h2⟩ := hM (a.map not)
  rw [List.length_map] at h2
  refine ⟨?_, ?_⟩
  · show Nonempty (Turing.TM2Outputs M.tm (a.map (M.inputAlphabet.trans notEquiv).symm)
      (some [M.outputAlphabet.symm (f (a.map not))]))
    rw [e]
    exact h1
  · intro n c hc
    apply h2 n c
    rw [← e]
    exact hc

theorem main : Hypothesis → Result := by
  intro H f hf
  exact ⟨H _ hf, H _ (compl_pspace hf), H _ (flip_pspace hf),
    H _ (compl_pspace (flip_pspace hf))⟩
