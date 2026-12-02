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
/-- The configuration of the machine of `M` after `n` steps on input `a`
(`none` once the machine has halted). -/
def runCfg (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) (n : ℕ) :
    Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
  (flip bind (Turing.TM2.step M.tm.m))^[n]
    (some (Turing.initList M.tm (a.map M.inputAlphabet.symm)))

/-- Every problem decided by a halting TM2 machine whose space is `O(n^k)` asymptotically
(at most `C * n^k` cells on every input of length `n ≥ N`, nothing required on shorter
inputs, no time bound at all) is decided in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool) (C k N : ℕ),
    (∀ a : List Bool, Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    (∀ a : List Bool, N ≤ a.length →
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        runCfg M a n = some c → cfgSize M.tm c ≤ C * a.length ^ k) →
    InP f

-- @@ Proof
theorem iter_succ_apply {α : Type*} (g : α → α) :
    ∀ (n : ℕ) (x : α), g^[n + 1] x = g (g^[n] x)
  | 0, _ => rfl
  | n + 1, x => iter_succ_apply g n (g x)

theorem iter_add {α : Type*} (g : α → α) (j : ℕ) :
    ∀ (n : ℕ) (x : α), g^[j + n] x = g^[j] (g^[n] x)
  | 0, _ => rfl
  | n + 1, x => iter_add g j n (g x)

theorem iter_none {α : Type*} (g : α → Option α) :
    ∀ j : ℕ, (flip bind g)^[j] (none : Option α) = none
  | 0 => rfl
  | j + 1 => iter_none g j

theorem run_le_steps (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) (s : ℕ)
    (l : List (M.tm.Γ M.tm.k₁))
    (hs : runCfg M a s = some (Turing.haltList M.tm l)) (n : ℕ)
    (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) (hc : runCfg M a n = some c) : n ≤ s := by
  by_contra hlt
  obtain ⟨j, rfl⟩ : ∃ j, n = j + (s + 1) := ⟨n - (s + 1), by omega⟩
  have e1 : runCfg M a (j + (s + 1)) = (flip bind (Turing.TM2.step M.tm.m))^[j]
      (flip bind (Turing.TM2.step M.tm.m) (runCfg M a s)) := by
    unfold runCfg
    rw [iter_add, iter_succ_apply]
  have h1 : runCfg M a (j + (s + 1)) = none := by
    rw [e1, hs]
    exact iter_none (Turing.TM2.step M.tm.m) j
  rw [h1] at hc
  cases hc

theorem exists_space_bound (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool)
    (l : List (M.tm.Γ M.tm.k₁))
    (h : Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm) (some l))) :
    ∃ B : ℕ, ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      runCfg M a n = some c → cfgSize M.tm c ≤ B := by
  obtain ⟨hh⟩ := h
  obtain ⟨s, hs⟩ := hh
  have hs' : runCfg M a s = some (Turing.haltList M.tm l) := hs
  refine ⟨(Finset.range (s + 1)).sup
    (fun n => ((runCfg M a n).map (cfgSize M.tm)).getD 0), ?_⟩
  intro n c hc
  have hn : n ≤ s := run_le_steps M a s l hs' n c hc
  have key : cfgSize M.tm c = ((runCfg M a n).map (cfgSize M.tm)).getD 0 := by
    simp [hc]
  rw [key]
  exact Finset.le_sup (f := fun n => ((runCfg M a n).map (cfgSize M.tm)).getD 0)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

theorem bdd_on_length (F : List Bool → ℕ) :
    ∀ m : ℕ, ∃ D, ∀ a : List Bool, a.length = m → F a ≤ D := by
  intro m
  induction m generalizing F with
  | zero =>
    refine ⟨F [], fun a ha => ?_⟩
    cases a with
    | nil => exact le_refl _
    | cons b a' =>
      have : (b :: a').length = a'.length + 1 := rfl
      omega
  | succ m ih =>
    obtain ⟨D0, h0⟩ := ih (fun a => F (false :: a))
    obtain ⟨D1, h1⟩ := ih (fun a => F (true :: a))
    refine ⟨max D0 D1, fun a ha => ?_⟩
    cases a with
    | nil =>
      have : ([] : List Bool).length = 0 := rfl
      omega
    | cons b a' =>
      have hl : (b :: a').length = a'.length + 1 := rfl
      have ha' : a'.length = m := by omega
      cases b with
      | false => exact le_trans (h0 a' ha') (le_max_left _ _)
      | true => exact le_trans (h1 a' ha') (le_max_right _ _)

theorem bdd_on_short (F : List Bool → ℕ) :
    ∀ N : ℕ, ∃ D, ∀ a : List Bool, a.length < N → F a ≤ D := by
  intro N
  induction N with
  | zero => exact ⟨0, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨D1, h1⟩ := ih
    obtain ⟨D2, h2⟩ := bdd_on_length F N
    refine ⟨max D1 D2, fun a ha => ?_⟩
    by_cases h : a.length < N
    · exact le_trans (h1 a h) (le_max_left _ _)
    · exact le_trans (h2 a (by omega)) (le_max_right _ _)

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro f M C k N hout hsp
  apply hyp f
  choose B hB using fun a => exists_space_bound M a _ (hout a)
  obtain ⟨D, hD⟩ := bdd_on_short B N
  unfold InPSPACE
  refine ⟨M, Polynomial.C C * Polynomial.X ^ k + Polynomial.C D, fun a => ⟨hout a, ?_⟩⟩
  intro n c hc
  have hev : (Polynomial.C C * Polynomial.X ^ k + Polynomial.C D : Polynomial ℕ).eval
      a.length = C * a.length ^ k + D := by
    simp
  refine le_trans ?_ (le_of_eq hev.symm)
  by_cases h : N ≤ a.length
  · exact le_trans (hsp a h n c hc) (Nat.le_add_right _ _)
  · exact le_trans (le_trans (hB a n c hc) (hD a (by omega))) (Nat.le_add_left _ _)
