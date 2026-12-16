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
/-- The set of configurations the machine underlying `M` ever enters while running on the
binary input `a`. -/
def reachedCfgs (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) :
    Set (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
  {c | ∃ n : ℕ, (flip bind (Turing.TM2.step M.tm.m))^[n]
      (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c}

/-- Every polynomial-space decision problem is decided by a single machine whose reachable
configuration set, on every input, is finite and of polynomially bounded size. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ),
      ∀ a : List Bool,
        Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
            (some [M.outputAlphabet.symm (f a)])) ∧
          (reachedCfgs M a).Finite ∧ (reachedCfgs M a).ncard ≤ q.eval a.length

-- @@ Proof
/-- Iterating the step function from a dead run keeps it dead. -/
lemma iterate_none {σ : Type*} (g : σ → Option σ) :
    ∀ n : ℕ, (flip bind g)^[n] (none : Option σ) = none := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [flip]

/-- If the run reaches, in `S` steps, a configuration `b` on which the machine halts, then
every later iterate is `none`. -/
lemma iterate_eq_none_of_lt {σ : Type*} (g : σ → Option σ) (a b : σ) (S : ℕ)
    (hS : (flip bind g)^[S] (some a) = some b) (hb : g b = none) {n : ℕ} (hn : S < n) :
    (flip bind g)^[n] (some a) = none := by
  have h1 : (flip bind g)^[S + 1] (some a) = none := by
    rw [Function.iterate_succ_apply', hS]
    simpa [flip] using hb
  obtain ⟨k, rfl⟩ : ∃ k, n = k + (S + 1) := ⟨n - (S + 1), by omega⟩
  rw [Function.iterate_add_apply, h1, iterate_none]

/-- A deterministic run that halts after `S` steps enters at most `S + 1` configurations. -/
lemma reach_le {σ : Type*} (g : σ → Option σ) (a b : σ) (S : ℕ)
    (hS : (flip bind g)^[S] (some a) = some b) (hb : g b = none) :
    {c : σ | ∃ n : ℕ, (flip bind g)^[n] (some a) = some c}.Finite ∧
      {c : σ | ∃ n : ℕ, (flip bind g)^[n] (some a) = some c}.ncard ≤ S + 1 := by
  have hsub : (some '' {c : σ | ∃ n : ℕ, (flip bind g)^[n] (some a) = some c}) ⊆
      (fun n : ℕ => (flip bind g)^[n] (some a)) '' (Set.Iic S) := by
    rintro _ ⟨c, ⟨n, hn⟩, rfl⟩
    rcases Nat.lt_or_ge S n with h | h
    · rw [iterate_eq_none_of_lt g a b S hS hb h] at hn
      exact absurd hn.symm (Option.some_ne_none c)
    · exact ⟨n, h, hn⟩
  have hIic : (Set.Iic S).Finite := Set.finite_Iic S
  have himg : ((fun n : ℕ => (flip bind g)^[n] (some a)) '' (Set.Iic S)).Finite := hIic.image _
  have hfin' := himg.subset hsub
  have hfin : {c : σ | ∃ n : ℕ, (flip bind g)^[n] (some a) = some c}.Finite :=
    Set.Finite.of_finite_image hfin' (Option.some_injective σ).injOn
  refine ⟨hfin, ?_⟩
  calc {c : σ | ∃ n : ℕ, (flip bind g)^[n] (some a) = some c}.ncard
      = (some '' {c : σ | ∃ n : ℕ, (flip bind g)^[n] (some a) = some c}).ncard :=
        (Set.ncard_image_of_injective _ (Option.some_injective σ)).symm
    _ ≤ ((fun n : ℕ => (flip bind g)^[n] (some a)) '' (Set.Iic S)).ncard :=
        Set.ncard_le_ncard hsub himg
    _ ≤ (Set.Iic S).ncard := Set.ncard_image_le hIic
    _ = S + 1 := by
        first
          | rw [← Finset.coe_Iic, Set.ncard_coe_Finset, Nat.card_Iic]
          | simp

/-- A halting configuration carries no label, so the machine takes no further step. -/
lemma step_haltList (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₁)) :
    Turing.TM2.step tm.m (Turing.haltList tm l) = none := rfl

theorem main : Hypothesis → Result := by
  intro H f hf
  obtain ⟨M⟩ := H f hf
  refine ⟨M.toTM2ComputableAux, M.time + 1, fun a => ?_⟩
  obtain ⟨⟨S, hrun⟩, hle⟩ := M.outputsFun a
  have hS : S ≤ M.time.eval a.length := by
    first
      | exact hle
      | simpa using hle
  have hout : Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
      (some [M.outputAlphabet.symm (f a)])) := ⟨(M.outputsFun a).toTM2Outputs⟩
  obtain ⟨hfin, hcard⟩ := reach_le (Turing.TM2.step M.tm.m) _ _ _ hrun
      (step_haltList M.tm [M.outputAlphabet.symm (f a)])
  have hfin' : (reachedCfgs M.toTM2ComputableAux a).Finite := hfin
  have hcard' : (reachedCfgs M.toTM2ComputableAux a).ncard ≤ S + 1 := hcard
  refine ⟨hout, hfin', ?_⟩
  have heval : (M.time + 1).eval a.length = M.time.eval a.length + 1 := by simp
  first
    | · rw [heval]; omega
    | · simp only [Polynomial.eval_add, Polynomial.eval_one]; omega
