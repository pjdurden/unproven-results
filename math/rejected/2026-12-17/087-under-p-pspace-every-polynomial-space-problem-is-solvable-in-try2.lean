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
/-- `f` is decided by one finite TM2 machine which, for some polynomial `q`, halts with
output `[f a]` within `q(|a|)` steps, and every configuration along its run uses at most
`q(|a|)` stack cells: simultaneous polynomial time and polynomial space. -/
def InPTISP (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (q.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ q.eval a.length

/-- Every polynomial-space decision problem is solvable in simultaneous polynomial time
and polynomial space. -/
def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPTISP f

-- @@ Proof
/-- Total length of a family of stacks. -/
def tot {K : Type*} [Fintype K] {Γ : K → Type*} (S : ∀ k, List (Γ k)) : ℕ :=
  ∑ k, (S k).length

theorem tot_update {K : Type*} [Fintype K] [DecidableEq K] {Γ : K → Type*}
    (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    tot (Function.update S k l) + (S k).length = tot S + l.length := by
  unfold tot
  have e1 := Finset.add_sum_erase Finset.univ
    (fun x => (Function.update S k l x).length) (Finset.mem_univ k)
  have e2 := Finset.add_sum_erase Finset.univ (fun x => (S x).length) (Finset.mem_univ k)
  have hrest : ∑ x ∈ Finset.univ.erase k, (Function.update S k l x).length
      = ∑ x ∈ Finset.univ.erase k, (S x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxk : x ≠ k := Finset.ne_of_mem_erase hx
    simp [hxk]
  have hk : (Function.update S k l k).length = l.length := by simp
  omega

/-- Number of pushes along the longest path of a statement tree. -/
def pushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_tot {K : Type*} [Fintype K] [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    tot (Turing.TM2.stepAux q v S).stk ≤ tot S + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := tot_update S k (f v :: S k)
    have h3 : (f v :: S k).length = (S k).length + 1 := rfl
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | peek k f q ih =>
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ _
  | pop k f q ih =>
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := tot_update S k (S k).tail
    have h3 : (S k).tail.length = (S k).length - 1 := by simp
    simp only [Turing.TM2.stepAux, pushes]
    omega
  | load a q ih =>
    simp only [Turing.TM2.stepAux, pushes]
    exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    have h3 := le_max_left (pushes q₁) (pushes q₂)
    have h4 := le_max_right (pushes q₁) (pushes q₂)
    simp only [Turing.TM2.stepAux, pushes]
    cases p v <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  | goto l =>
    simp [Turing.TM2.stepAux, pushes]
  | halt =>
    simp [Turing.TM2.stepAux, pushes]

/-- A bound on the growth of total stack length in one step of the machine. -/
def pushBound (tm : Turing.FinTM2) : ℕ :=
  @Finset.sum tm.Λ ℕ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pushes (tm.m l))

theorem step_bound (tm : Turing.FinTM2) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m c = some c') :
    cfgSize tm c' ≤ cfgSize tm c + pushBound tm := by
  letI : Fintype tm.K := tm.kFin
  rcases c with ⟨_ | l, v, S⟩
  · simp [Turing.TM2.step] at h
  · simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    have h1 := stepAux_tot (tm.m l) v S
    have h2 : pushes (tm.m l) ≤ pushBound tm :=
      Finset.single_le_sum (f := fun l => pushes (tm.m l))
        (s := @Finset.univ tm.Λ tm.ΛFin) (fun _ _ => Nat.zero_le _)
        (@Finset.mem_univ _ tm.ΛFin l)
    have e1 : cfgSize tm (Turing.TM2.stepAux (tm.m l) v S)
        = tot (Turing.TM2.stepAux (tm.m l) v S).stk := rfl
    have e2 : cfgSize tm ⟨some l, v, S⟩ = tot S := rfl
    rw [e1, e2]
    omega

theorem cfgSize_init (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  unfold cfgSize
  rw [Finset.sum_eq_single tm.k₀]
  · simp [Turing.initList]
  · intro b _ hb
    simp [Turing.initList, hb]
  · intro h
    exact absurd (@Finset.mem_univ _ tm.kFin tm.k₀) h

theorem iter_bound {α : Type*} (g : α → Option α) (w : α → ℕ) (D : ℕ)
    (hg : ∀ c c', g c = some c' → w c' ≤ w c + D) (x : α) (n : ℕ) :
    ∀ c, (flip bind g)^[n] (some x) = some c → w c ≤ w x + n * D := by
  induction n with
  | zero =>
    intro c h
    have hx : x = c := by simpa using h
    subst hx
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip bind g)^[n] (some x) with
    | none =>
      rw [hc] at h
      have h' : (none : Option α) = some c := h
      cases h'
    | some c₀ =>
      rw [hc] at h
      have h' : g c₀ = some c := h
      have h1 := ih c₀ hc
      have h2 := hg c₀ c h'
      have e : (n + 1) * D = n * D + D := by ring
      rw [e]
      omega

theorem iter_none {α : Type*} (g : α → Option α) (x : Option α) (m : ℕ)
    (hm : (flip bind g)^[m + 1] x = none) (n : ℕ) (c : α)
    (h : (flip bind g)^[n] x = some c) : n ≤ m := by
  by_contra hlt
  have hlt' : m < n := not_le.mp hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt'
  rw [show m + k + 1 = k + (m + 1) by omega, Function.iterate_add_apply, hm,
    Function.iterate_fixed (show flip bind g (none : Option α) = none from rfl)] at h
  cases h

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result InPTISP
  intro f hf
  obtain ⟨P⟩ := hyp f hf
  refine ⟨P.toTM2ComputableAux,
    Polynomial.X + P.time * Polynomial.C (pushBound P.tm + 1), fun a => ?_⟩
  obtain ⟨⟨s, hs_eval⟩, hs⟩ := P.outputsFun a
  have hs' : s ≤ P.time.eval a.length := hs
  have hq : (Polynomial.X + P.time * Polynomial.C (pushBound P.tm + 1)).eval a.length
      = a.length + P.time.eval a.length * pushBound P.tm + P.time.eval a.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring
  have hle : P.time.eval a.length
      ≤ (Polynomial.X + P.time * Polynomial.C (pushBound P.tm + 1)).eval a.length := by
    rw [hq]
    omega
  have Hout : Turing.TM2OutputsInTime P.tm (a.map P.inputAlphabet.symm)
      (some [P.outputAlphabet.symm (f a)])
      ((Polynomial.X + P.time * Polynomial.C (pushBound P.tm + 1)).eval a.length) := by
    unfold Turing.TM2OutputsInTime
    exact ⟨⟨s, hs_eval⟩, le_trans hs' hle⟩
  refine ⟨⟨Hout⟩, ?_⟩
  intro n c hc
  have hev : (flip bind (Turing.TM2.step P.tm.m))^[s]
      (some (Turing.initList P.tm (a.map P.inputAlphabet.symm))) =
      some (Turing.haltList P.tm [P.outputAlphabet.symm (f a)]) := hs_eval
  have hm : (flip bind (Turing.TM2.step P.tm.m))^[s + 1]
      (some (Turing.initList P.tm (a.map P.inputAlphabet.symm))) = none := by
    rw [Function.iterate_succ_apply', hev]
    rfl
  have hn := iter_none _ _ _ hm n c hc
  have hb := iter_bound (Turing.TM2.step P.tm.m) (cfgSize P.tm) (pushBound P.tm)
    (step_bound P.tm) _ n c hc
  rw [cfgSize_init, List.length_map] at hb
  have hnD : n * pushBound P.tm ≤ P.time.eval a.length * pushBound P.tm :=
    Nat.mul_le_mul (le_trans hn hs') le_rfl
  rw [hq]
  omega

theorem reverse : Result → Hypothesis := by
  intro hr
  unfold Hypothesis
  intro f hf
  obtain ⟨M, q, h⟩ := hr f hf
  show Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (fun b : Bool => [b]) f)
  exact ⟨{ toTM2ComputableAux := M, time := q, outputsFun := fun a => (h a).1.some }⟩
