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
/-- The complement of `f` evaluated on the bitwise-negated input is decidable in polynomial
time, for every polynomial-space problem `f`. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP (fun a => !f (a.map not))

-- @@ Proof
def flipEquiv : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun b => by cases b <;> rfl

theorem pspace_flip (f : List Bool → Bool) (hf : InPSPACE f) :
    InPSPACE (fun a => !f (a.map not)) := by
  obtain ⟨M, p, hM⟩ := hf
  refine ⟨{ tm := M.tm,
            inputAlphabet := M.inputAlphabet.trans flipEquiv,
            outputAlphabet := M.outputAlphabet.trans flipEquiv }, p, ?_⟩
  intro a
  have hin : a.map (M.inputAlphabet.trans flipEquiv).symm
      = (a.map not).map M.inputAlphabet.symm := by
    rw [List.map_map] <;> rfl
  have hout : (M.outputAlphabet.trans flipEquiv).symm (!f (a.map not))
      = M.outputAlphabet.symm (f (a.map not)) := by
    show M.outputAlphabet.symm (!(!f (a.map not))) = _
    rw [Bool.not_not]
  obtain ⟨h1, h2⟩ := hM (a.map not)
  refine ⟨?_, ?_⟩
  · have h1' := h1
    rw [← hin, ← hout] at h1'
    exact h1'
  · intro n c hc
    have hc' : (flip bind (Turing.TM2.step M.tm.m))^[n]
        (some (Turing.initList M.tm ((a.map not).map M.inputAlphabet.symm))) = some c := by
      rw [← hin]
      exact hc
    have h3 := h2 n c hc'
    rw [List.length_map] at h3
    exact h3

theorem main : Hypothesis → Result := by
  intro hH f hf
  exact hH _ (pspace_flip f hf)

theorem hl : ∀ l : List Bool, (l.map not).map not = l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (!(!x)) :: (xs.map not).map not = x :: xs
    rw [ih, Bool.not_not]

theorem reverse : Result → Hypothesis := by
  intro hR f hf
  have h : InP (fun a => !(!f ((a.map not).map not))) := hR _ (pspace_flip f hf)
  have e2 : (fun a : List Bool => !(!f ((a.map not).map not))) = f := by
    funext a
    rw [hl, Bool.not_not]
  rw [e2] at h
  exact h
