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
/-- `f` is decided by a single polynomial-time TM2 machine whose run, on every input, contains
no configuration past its time bound and never uses more than polynomially many stack cells. -/
def InPTimeAndSpace (f : List Bool → Bool) : Prop :=
  ∃ (P : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f)
    (q : Polynomial ℕ),
    ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg P.tm.Γ P.tm.Λ P.tm.σ),
      (flip bind (Turing.TM2.step P.tm.m))^[n]
          (some (Turing.initList P.tm (a.map P.inputAlphabet.invFun))) = some c →
        n ≤ P.time.eval a.length ∧ cfgSize P.tm c ≤ q.eval a.length

/-- Every polynomial-space decision problem is decided by one machine that is simultaneously
polynomial-time and polynomial-space. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InPTimeAndSpace f

-- @@ Proof
theorem iter_none {α : Type*} (g : α → Option α) (k : ℕ) :
    (flip bind g)^[k] (none : Option α) = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem le_of_halt {α : Type*} (g : α → Option α) (x : Option α) (s : ℕ) (y : α)
    (hs : (flip bind g)^[s] x = some y) (hh : g y = none) (n : ℕ) (c : α)
    (hn : (flip bind g)^[n] x = some c) : n ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + s := ⟨n - (s + 1), by omega⟩
  rw [Function.iterate_add_apply, hs, Function.iterate_succ_apply] at hn
  have h1 : (flip bind g) (some y) = none := hh
  rw [h1, iter_none] at hn
  cases hn

def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | Turing.TM2.Stmt.push _ _ q => pushCount q + 1
  | Turing.TM2.Stmt.peek _ _ q => pushCount q
  | Turing.TM2.Stmt.pop _ _ q => pushCount q
  | Turing.TM2.Stmt.load _ q => pushCount q
  | Turing.TM2.Stmt.branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | Turing.TM2.Stmt.goto _ => 0
  | Turing.TM2.Stmt.halt => 0

theorem sum_update_le {K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    (S : ∀ k, List (Γ k)) (k : K) (L : List (Γ k)) (d : ℕ)
    (hL : L.length ≤ (S k).length + d) :
    ∑ j, (Function.update S k L j).length ≤ ∑ j, (S j).length + d := by
  calc ∑ j, (Function.update S k L j).length
      ≤ ∑ j, ((S j).length + (if j = k then d else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = k
        · subst hj
          simpa using hL
        · simp [Function.update, hj]
    _ = ∑ j, (S j).length + d := by
        rw [Finset.sum_add_distrib]
        simp

theorem stepAux_size {K : Type*} [DecidableEq K] [hK : Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ∑ j, ((Turing.TM2.stepAux q v S).stk j).length ≤ ∑ j, (S j).length + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := sum_update_le S k (f v :: S k) 1 (by simp)
    omega
  | peek k f q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    exact ih _ _
  | pop k f q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := sum_update_le S k (S k).tail 0 (by rw [List.length_tail]; omega)
    omega
  | load a q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, pushCount]
    cases hb : p v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto l =>
    simp [Turing.TM2.stepAux, pushCount]
  | halt =>
    simp [Turing.TM2.stepAux, pushCount]

def machC (tm : Turing.FinTM2) : ℕ :=
  ∑ l ∈ @Finset.univ tm.Λ tm.ΛFin, pushCount (tm.m l)

theorem pushCount_le_machC (tm : Turing.FinTM2) (l : tm.Λ) :
    pushCount (tm.m l) ≤ machC tm := by
  unfold machC
  exact Finset.single_le_sum (f := fun l => pushCount (tm.m l))
    (fun _ _ => Nat.zero_le _) (@Finset.mem_univ _ tm.ΛFin l)

theorem step_size (tm : Turing.FinTM2) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m c = some c') :
    cfgSize tm c' ≤ cfgSize tm c + machC tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    have h1 := stepAux_size (hK := tm.kFin) (tm.m l) v S
    have h2 := pushCount_le_machC tm l
    simp only [cfgSize]
    omega

theorem initList_stk_len (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm s).stk k).length = if k = tm.k₀ then s.length else 0 := by
  simp only [Turing.initList]
  split_ifs with hk
  · subst hk
    rfl
  · rfl

theorem cfgSize_initList (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  unfold cfgSize
  simp [initList_stk_len]

theorem iter_size (tm : Turing.FinTM2) (x : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some x) = some c →
        cfgSize tm c ≤ cfgSize tm x + n * machC tm := by
  intro n
  induction n with
  | zero =>
    intro c h
    rw [Function.iterate_zero_apply] at h
    cases h
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip bind (Turing.TM2.step tm.m))^[n] (some x) with
    | none =>
      rw [hc] at h
      have h0 : flip bind (Turing.TM2.step tm.m)
          (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = none := rfl
      rw [h0] at h
      cases h
    | some c' =>
      rw [hc] at h
      have h' : Turing.TM2.step tm.m c' = some c := h
      have h1 := ih c' hc
      have h2 := step_size tm c' c h'
      have h3 : (n + 1) * machC tm = n * machC tm + machC tm := by ring
      omega

theorem main : Hypothesis → Result := by
  intro hyp f hf
  have hP : InP f := hyp f hf
  unfold InP at hP
  obtain ⟨P⟩ := hP
  refine ⟨P, Polynomial.X + P.time * Polynomial.C (machC P.tm), ?_⟩
  intro a n c hn
  have hs : (flip bind (Turing.TM2.step P.tm.m))^[(P.outputsFun a).steps]
      (some (Turing.initList P.tm (a.map P.inputAlphabet.invFun))) =
      some (Turing.haltList P.tm [P.outputAlphabet.invFun (f a)]) :=
    (P.outputsFun a).evals_in_steps
  have hle : (P.outputsFun a).steps ≤ P.time.eval a.length := (P.outputsFun a).steps_le_m
  have hhalt : Turing.TM2.step P.tm.m
      (Turing.haltList P.tm [P.outputAlphabet.invFun (f a)]) = none := rfl
  have hn1 := le_of_halt _ _ _ _ hs hhalt n c hn
  refine ⟨hn1.trans hle, ?_⟩
  have hsz := iter_size P.tm _ n c hn
  rw [cfgSize_initList, List.length_map] at hsz
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact le_trans hsz (Nat.add_le_add_left (Nat.mul_le_mul (hn1.trans hle) le_rfl) _)

theorem reverse : Result → Hypothesis := by
  intro h f hf
  obtain ⟨P, _, _⟩ := h f hf
  exact ⟨P⟩
