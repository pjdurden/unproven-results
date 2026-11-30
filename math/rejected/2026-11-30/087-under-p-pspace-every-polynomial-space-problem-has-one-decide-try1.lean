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
/-- `f` has a single TM2 decider and a single polynomial `p` bounding both its running time
and the stack space of every configuration on its run. -/
def InPolyTimeAndSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (p.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPolyTimeAndSpace f

-- @@ Proof
def stkSize {K : Type} [fK : Fintype K] {Γ : K → Type} (S : ∀ k, List (Γ k)) : ℕ :=
  ∑ k, (S k).length

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

theorem stkSize_update_le {K : Type} [dK : DecidableEq K] [fK : Fintype K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (x : List (Γ k)) (d : ℕ)
    (hx : x.length ≤ (S k).length + d) :
    stkSize (Function.update S k x) ≤ stkSize S + d := by
  unfold stkSize
  have hpt : ∀ j, (Function.update S k x j).length ≤ (S j).length + (if j = k then d else 0) := by
    intro j
    by_cases h : j = k
    · subst h
      simpa using hx
    · simp [h]
  calc ∑ j, (Function.update S k x j).length
      ≤ ∑ j, ((S j).length + (if j = k then d else 0)) :=
        Finset.sum_le_sum (fun j _ => hpt j)
    _ = ∑ j, (S j).length + d := by
        rw [Finset.sum_add_distrib]
        simp

theorem stepAux_size {K : Type} [dK : DecidableEq K] [fK : Fintype K] {Γ : K → Type}
    {Λ σ : Type} (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stkSize (Turing.TM2.stepAux q v S).stk ≤ stkSize S + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := stkSize_update_le S k (f v :: S k) 1 (by simp only [List.length_cons]; omega)
    simp only [Turing.TM2.stepAux, pushCount]
    omega
  | peek k f q ih =>
    have h1 := ih (f v (S k).head?) S
    simp only [Turing.TM2.stepAux, pushCount]
    omega
  | pop k f q ih =>
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := stkSize_update_le S k (S k).tail 0 (by simp only [List.length_tail]; omega)
    simp only [Turing.TM2.stepAux, pushCount]
    omega
  | load a q ih =>
    have h1 := ih (a v) S
    simp only [Turing.TM2.stepAux, pushCount]
    omega
  | branch p q₁ q₂ ih₁ ih₂ =>
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    have m1 : pushCount q₁ ≤ max (pushCount q₁) (pushCount q₂) := le_max_left _ _
    have m2 : pushCount q₂ ≤ max (pushCount q₁) (pushCount q₂) := le_max_right _ _
    show stkSize (cond (p v) (Turing.TM2.stepAux q₁ v S) (Turing.TM2.stepAux q₂ v S)).stk
      ≤ stkSize S + max (pushCount q₁) (pushCount q₂)
    cases p v
    · exact le_trans h2 (by omega)
    · exact le_trans h1 (by omega)
  | goto l =>
    simp only [Turing.TM2.stepAux, pushCount]
    omega
  | halt =>
    simp only [Turing.TM2.stepAux, pushCount]
    omega

theorem run_size (tm : Turing.FinTM2) (B : ℕ) (hB : ∀ l, pushCount (tm.m l) ≤ B)
    (c0 : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) (n : ℕ) :
    ∀ c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
      (flip bind (Turing.TM2.step tm.m))^[n] (some c0) = some c →
        cfgSize tm c ≤ cfgSize tm c0 + n * B := by
  induction n with
  | zero =>
    intro c hc
    have e : c0 = c := Option.some.inj hc
    subst e
    omega
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply'] at hc
    rcases h' : (flip bind (Turing.TM2.step tm.m))^[n] (some c0) with _ | c'
    · have hs : (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c := by
        rw [h'] at hc; exact hc
      cases hs
    · rw [h'] at hc
      have hc' := ih c' h'
      obtain ⟨l, v, S⟩ := c'
      cases l with
      | none =>
        have hs : (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c := hc
        cases hs
      | some l =>
        have hs : some (Turing.TM2.stepAux (tm.m l) v S) = some c := hc
        have e := Option.some.inj hs
        subst e
        have h1 := stepAux_size (fK := tm.kFin) (tm.m l) v S
        have h2 := hB l
        have e3 : (n + 1) * B = n * B + B := Nat.succ_mul n B
        change stkSize (fK := tm.kFin) S ≤ _ at hc'
        change stkSize (fK := tm.kFin) (Turing.TM2.stepAux (tm.m l) v S).stk ≤ _
        omega

theorem initList_stk_len (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm s).stk k).length ≤ if k = tm.k₀ then s.length else 0 := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [Turing.initList]
  · simp [Turing.initList, hk]

theorem initList_size (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) ≤ s.length := by
  unfold cfgSize
  calc ∑ k ∈ @Finset.univ tm.K tm.kFin, ((Turing.initList tm s).stk k).length
      ≤ ∑ k ∈ @Finset.univ tm.K tm.kFin, (if k = tm.k₀ then s.length else 0) :=
        Finset.sum_le_sum (fun k _ => initList_stk_len tm s k)
    _ = s.length := by simp

theorem iterate_none {α : Type} (g : α → Option α) (n : ℕ) :
    (flip bind g)^[n] (none : Option α) = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    try rfl

theorem after_halt {α : Type} (g : α → Option α) (x0 : Option α) (y : α)
    (hy : g y = none) (s : ℕ)
    (hrun : (flip bind g)^[s] x0 = some y)
    (n : ℕ) (hn : s < n) :
    (flip bind g)^[n] x0 = none := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + s := ⟨n - s - 1, by omega⟩
  rw [Function.iterate_add_apply, hrun, Function.iterate_add_apply]
  have h1 : (flip bind g)^[1] (some y) = none := hy
  rw [h1]
  exact iterate_none g j

def outputsInTime_mono {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {l' : Option (List (tm.Γ tm.k₁))} {m m' : ℕ}
    (r : Turing.TM2OutputsInTime tm l l' m) (hm : m ≤ m') :
    Turing.TM2OutputsInTime tm l l' m' := by
  unfold Turing.TM2OutputsInTime at r ⊢
  exact ⟨r.toEvalsTo, le_trans r.steps_le_m hm⟩

theorem outputsInTime_run {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {m : ℕ}
    (r : Turing.TM2OutputsInTime tm l (some out) m) :
    ∃ s ≤ m, (flip bind (Turing.TM2.step tm.m))^[s] (some (Turing.initList tm l)) =
      some (Turing.haltList tm out) := by
  unfold Turing.TM2OutputsInTime at r
  exact ⟨r.steps, r.steps_le_m, r.evals_in_steps⟩

theorem main : Hypothesis → Result := by
  intro hyp f hf
  obtain ⟨h⟩ := hyp f hf
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ l, pushCount (h.tm.m l) ≤ B :=
    ⟨_, fun l => Finset.le_sup (f := fun l => pushCount (h.tm.m l))
      (@Finset.mem_univ _ h.tm.ΛFin l)⟩
  refine ⟨h.toTM2ComputableAux, h.time + Polynomial.X + Polynomial.C B * h.time,
    fun a => ⟨?_, ?_⟩⟩
  · exact ⟨outputsInTime_mono (h.outputsFun a) (by
      simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      first
        | omega
        | exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  · intro n c hc
    obtain ⟨s, hsm, hrun⟩ := outputsInTime_run (h.outputsFun a)
    have hrun' : (flip bind (Turing.TM2.step h.tm.m))^[s]
        (some (Turing.initList h.tm (a.map h.inputAlphabet.symm))) =
        some (Turing.haltList h.tm [h.outputAlphabet.symm (f a)]) := hrun
    have hsm' : s ≤ Polynomial.eval a.length h.time := hsm
    have hns : n ≤ s := by
      by_contra hlt
      have hgt : s < n := by omega
      have hnone := after_halt (Turing.TM2.step h.tm.m) _
        (Turing.haltList h.tm [h.outputAlphabet.symm (f a)]) rfl s hrun' n hgt
      rw [hnone] at hc
      cases hc
    have hsz := run_size h.tm B hB _ n c hc
    have hinit := initList_size h.tm (a.map h.inputAlphabet.symm)
    rw [List.length_map] at hinit
    have hm : n * B ≤ Polynomial.eval a.length h.time * B :=
      Nat.mul_le_mul (le_trans hns hsm') (le_refl B)
    have hcomm : Polynomial.eval a.length h.time * B = B * Polynomial.eval a.length h.time :=
      Nat.mul_comm _ _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

theorem reverse : Result → Hypothesis := by
  intro hR f hf
  obtain ⟨M, p, hM⟩ := hR f hf
  exact ⟨{ toTM2ComputableAux := M, time := p, outputsFun := fun a => (hM a).1.some }⟩
