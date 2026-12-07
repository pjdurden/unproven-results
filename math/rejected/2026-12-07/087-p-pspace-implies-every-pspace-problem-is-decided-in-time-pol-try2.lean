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
/-- Every PSPACE problem has a TM2 decider whose running time on input `a` is bounded by a
polynomial in the total stack size of its starting configuration. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ),
      ∀ a : List Bool,
        Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
          (some [M.outputAlphabet.symm (f a)])
          (q.eval (cfgSize M.tm (Turing.initList M.tm (a.map M.inputAlphabet.symm)))))

-- @@ Proof
theorem cfgSize_initList (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  unfold cfgSize
  rw [Finset.sum_eq_single tm.k₀]
  · simp [Turing.initList]
  · intro k _ hk
    simp [Turing.initList, hk]
  · intro h
    exact absurd (@Finset.mem_univ tm.K tm.kFin tm.k₀) h

theorem main : Hypothesis → Result := by
  intro h f hf
  obtain ⟨M⟩ := h f hf
  refine ⟨M.toTM2ComputableAux, M.time, fun a => ?_⟩
  rw [cfgSize_initList, List.length_map]
  exact ⟨M.outputsFun a⟩
