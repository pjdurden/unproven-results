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
/-- If a finite TM2 machine halts on every input with the right output, and uses
`O(p(n))` stack cells on all inputs of length at least `N` (no bound on shorter inputs),
then the function it computes is in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (K N : ℕ),
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    (∀ a : List Bool, N ≤ a.length →
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ K * p.eval a.length) →
    InP f

-- @@ Proof
theorem run_bounded (M : Turing.TM2ComputableAux Bool Bool) (l : List (M.tm.Γ M.tm.k₀))
    (o : List (M.tm.Γ M.tm.k₁))
    (h : Turing.TM2Outputs M.tm l (some o)) :
    ∃ B : ℕ, ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      (flip bind (Turing.TM2.step M.tm.m))^[n] (some (Turing.initList M.tm l)) = some c →
        cfgSize M.tm c ≤ B := by
  obtain ⟨k, hk⟩ := h
  set F := flip bind (Turing.TM2.step M.tm.m) with hF
  have hk' : F^[k] (some (Turing.initList M.tm l)) = some (Turing.haltList M.tm o) := hk
  have h1 : F^[1 + k] (some (Turing.initList M.tm l)) = none := by
    rw [Function.iterate_add_apply, hk', Function.iterate_one]
    rfl
  have hstep : ∀ j : ℕ, F^[j] (F^[1 + k] (some (Turing.initList M.tm l))) = none := by
    intro j
    rw [h1]
    exact Function.iterate_fixed rfl j
  refine ⟨∑ i ∈ Finset.range (k + 1),
    (F^[i] (some (Turing.initList M.tm l))).elim 0 (cfgSize M.tm), ?_⟩
  intro n c hc
  have hn : n < k + 1 := by
    by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, n = j + (1 + k) := ⟨n - (k + 1), by omega⟩
    rw [hj, Function.iterate_add_apply, hstep j] at hc
    cases hc
  calc cfgSize M.tm c
      = (F^[n] (some (Turing.initList M.tm l))).elim 0 (cfgSize M.tm) := by
        rw [hc]; rfl
    _ ≤ _ := Finset.single_le_sum
        (f := fun i => (F^[i] (some (Turing.initList M.tm l))).elim 0 (cfgSize M.tm))
        (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hn)

theorem bound_short (g : List Bool → ℕ) (N : ℕ) :
    ∃ D : ℕ, ∀ a : List Bool, a.length ≤ N → g a ≤ D := by
  induction N generalizing g with
  | zero =>
    refine ⟨g [], fun a ha => ?_⟩
    cases a with
    | nil => exact le_rfl
    | cons x t => simp at ha
  | succ N ih =>
    obtain ⟨C1, h1⟩ := ih (fun a => g (true :: a))
    obtain ⟨C2, h2⟩ := ih (fun a => g (false :: a))
    refine ⟨g [] + C1 + C2, fun a ha => ?_⟩
    cases a with
    | nil => omega
    | cons x t =>
      have ht : t.length ≤ N := by
        simp only [List.length_cons] at ha
        omega
      cases x with
      | true =>
        have h : g (true :: t) ≤ C1 := h1 t ht
        omega
      | false =>
        have h : g (false :: t) ≤ C2 := h2 t ht
        omega

theorem main : Hypothesis → Result := by
  intro hyp f M p K N hhalt hspace
  have hrun : ∀ a : List Bool, ∃ B : ℕ, ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      (flip bind (Turing.TM2.step M.tm.m))^[n]
          (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
        cfgSize M.tm c ≤ B := fun a => run_bounded M _ _ (hhalt a).some
  choose g hg using hrun
  obtain ⟨D, hD⟩ := bound_short g N
  have hps : InPSPACE f := by
    unfold InPSPACE
    refine ⟨M, Polynomial.C K * p + Polynomial.C D, fun a => ⟨hhalt a, fun n c hc => ?_⟩⟩
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
    by_cases ha : N ≤ a.length
    · have h1 := hspace a ha n c hc
      exact le_trans h1 (Nat.le_add_right _ _)
    · have h1 := hg a n c hc
      have h2 := hD a (by omega)
      exact le_trans h1 (le_trans h2 (Nat.le_add_left _ _))
  exact hyp f hps

theorem reverse : Result → Hypothesis := by
  intro hR f hf
  obtain ⟨M, p, h⟩ := hf
  exact hR f M p 1 0 (fun a => (h a).1)
    (fun a _ n c hc => by rw [one_mul]; exact (h a).2 n c hc)
