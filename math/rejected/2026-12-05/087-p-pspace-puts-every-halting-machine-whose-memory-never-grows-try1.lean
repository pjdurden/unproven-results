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
/-- No single step of the machine increases the total number of stack cells. -/
def StepNonGrowing (tm : Turing.FinTM2) : Prop :=
  ∀ c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
    Turing.TM2.step tm.m c = some c' → cfgSize tm c' ≤ cfgSize tm c

/-- Every Boolean function computed by a halting finite TM2 machine whose steps never
increase its total stack length is computable in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool),
    StepNonGrowing M.tm →
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    InP f

-- @@ Proof
theorem iter_le (tm : Turing.FinTM2) (h : StepNonGrowing tm)
    (c0 : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some c0) = some c →
        cfgSize tm c ≤ cfgSize tm c0 := by
  intro n
  induction n with
  | zero =>
    intro c hc
    have h0 : some c0 = some c := hc
    obtain rfl := Option.some.inj h0
    exact le_rfl
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply'] at hc
    cases hd : (flip bind (Turing.TM2.step tm.m))^[n] (some c0) with
    | none =>
      rw [hd] at hc
      have h2 : (flip bind (Turing.TM2.step tm.m))
          (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = none := rfl
      rw [h2] at hc
      cases hc
    | some d =>
      rw [hd] at hc
      have hs : Turing.TM2.step tm.m d = some c := hc
      exact le_trans (h d c hs) (ih d hd)

theorem initList_size (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  unfold cfgSize
  rw [Finset.sum_eq_single tm.k₀]
  · simp only [Turing.initList]
    first
    | rfl
    | (rw [dif_pos rfl]; rfl)
    | (split <;> first | rfl | (rename_i h; exact absurd rfl h))
    | simp
  · intro k _ hk
    simp only [Turing.initList]
    first
    | (split <;> first | rfl | (rename_i h; exact absurd h hk))
    | (rw [dif_neg hk]; rfl)
    | simp [hk]
  · intro h
    first
    | exact absurd (@Finset.mem_univ tm.K tm.kFin tm.k₀) h
    | (letI := tm.kFin; exact absurd (Finset.mem_univ _) h)

theorem main : Hypothesis → Result := by
  intro H f M hng hout
  apply H f
  refine ⟨M, Polynomial.X, fun a => ⟨hout a, ?_⟩⟩
  intro n c hc
  have h1 := iter_le M.tm hng _ n c hc
  rw [initList_size, List.length_map] at h1
  rw [Polynomial.eval_X]
  exact h1
