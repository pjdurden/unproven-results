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
/-- A TM2 machine is non-growing if no single step, from any configuration, increases the
total number of stack cells in use. -/
def NonGrowing (tm : Turing.FinTM2) : Prop :=
  ∀ c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
    Turing.TM2.step tm.m c = some c' → cfgSize tm c' ≤ cfgSize tm c

/-- Every decision problem decided by a halting non-growing stack machine (a deterministic
linear-bounded machine) is decidable in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool),
    NonGrowing M.tm →
    (∀ a : List Bool, Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    InP f

-- @@ Proof
theorem initList_stk_len (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm s).stk k).length = if k = tm.k₀ then s.length else 0 := by
  first
    | (change (dite (k = tm.k₀) _ (fun _ => ([] : List (tm.Γ k)))).length = _)
    | (simp only [Turing.initList])
    | (unfold Turing.initList; dsimp only)
  split_ifs with h
  · subst h
    first | rfl | simp
  · rfl

theorem initList_stk_self (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    ((Turing.initList tm s).stk tm.k₀).length = s.length := by
  rw [initList_stk_len, if_pos rfl]

theorem initList_stk_ne (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (b : tm.K)
    (hb : b ≠ tm.k₀) : ((Turing.initList tm s).stk b).length = 0 := by
  rw [initList_stk_len, if_neg hb]

theorem cfgSize_initList (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  unfold cfgSize
  calc ∑ k ∈ @Finset.univ tm.K tm.kFin, ((Turing.initList tm s).stk k).length
      = ((Turing.initList tm s).stk tm.k₀).length :=
        Finset.sum_eq_single_of_mem tm.k₀ (@Finset.mem_univ tm.K tm.kFin tm.k₀)
          (fun b _ hb => initList_stk_ne tm s b hb)
    _ = s.length := initList_stk_self tm s

theorem size_along_run (tm : Turing.FinTM2) (hmono : NonGrowing tm)
    (c₀ : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some c₀) = some c →
        cfgSize tm c ≤ cfgSize tm c₀ := by
  intro n
  induction n with
  | zero =>
    intro c h
    have h' : some c₀ = some c := h
    cases h'
    exact le_refl _
  | succ n ih =>
    intro c h
    have h2 : flip bind (Turing.TM2.step tm.m)
        ((flip bind (Turing.TM2.step tm.m))^[n] (some c₀)) = some c := by
      rw [Function.iterate_succ_apply'] at h
      exact h
    rcases Option.eq_none_or_eq_some
        ((flip bind (Turing.TM2.step tm.m))^[n] (some c₀)) with hx | ⟨c₁, hx⟩
    · rw [hx] at h2
      have h3 : (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c := h2
      exact absurd h3 (Option.some_ne_none c).symm
    · rw [hx] at h2
      have h3 : Turing.TM2.step tm.m c₁ = some c := h2
      exact le_trans (hmono c₁ c h3) (ih c₁ hx)

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro f M hng hout
  have hps : InPSPACE f := by
    unfold InPSPACE
    refine ⟨M, Polynomial.X, fun a => ⟨hout a, ?_⟩⟩
    intro n c hc
    have h1 := size_along_run M.tm hng _ n c hc
    rw [cfgSize_initList, List.length_map] at h1
    rw [Polynomial.eval_X]
    exact h1
  exact hyp f hps
