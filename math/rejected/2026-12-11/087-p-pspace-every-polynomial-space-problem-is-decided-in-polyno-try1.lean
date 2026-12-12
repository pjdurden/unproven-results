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
/-- `f` is decided by one finite TM2 machine that halts within polynomial time and whose
whole run uses only polynomially many stack cells. -/
def InTimeSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (t s : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (t.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ s.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InTimeSpace f

-- @@ Proof
/-- Number of push instructions along the longest branch of a TM2 statement. -/
def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | Turing.TM2.Stmt.push _ _ q => pushCount q + 1
  | Turing.TM2.Stmt.peek _ _ q => pushCount q
  | Turing.TM2.Stmt.pop _ _ q => pushCount q
  | Turing.TM2.Stmt.load _ q => pushCount q
  | Turing.TM2.Stmt.branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | Turing.TM2.Stmt.goto _ => 0
  | Turing.TM2.Stmt.halt => 0

def pushBound (tm : Turing.FinTM2) : ℕ :=
  ∑ l ∈ @Finset.univ tm.Λ tm.ΛFin, pushCount (tm.m l)

def stepGrowth (tm : Turing.FinTM2) : ℕ :=
  (@Finset.univ tm.K tm.kFin).card * pushBound tm

theorem stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((Turing.TM2.stepAux q v S).stk j).length ≤ (S j).length + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    rcases eq_or_ne j k with rfl | h
    · rw [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k f q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    exact ih _ _
  | pop k f q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    rcases eq_or_ne j k with rfl | h
    · rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | load a q ih =>
    simp only [Turing.TM2.stepAux, pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, pushCount]
    cases hb : f v
    · exact le_trans (ih₂ v S) (Nat.add_le_add le_rfl (le_max_right _ _))
    · exact le_trans (ih₁ v S) (Nat.add_le_add le_rfl (le_max_left _ _))
  | goto f => simp [Turing.TM2.stepAux, pushCount]
  | halt => simp [Turing.TM2.stepAux, pushCount]

theorem cfgSize_stepAux (tm : Turing.FinTM2) (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) :
    cfgSize tm (Turing.TM2.stepAux q v S) ≤
      (∑ k ∈ @Finset.univ tm.K tm.kFin, (S k).length) +
        (@Finset.univ tm.K tm.kFin).card * pushCount q := by
  unfold cfgSize
  calc ∑ k ∈ @Finset.univ tm.K tm.kFin, ((Turing.TM2.stepAux q v S).stk k).length
      ≤ ∑ k ∈ @Finset.univ tm.K tm.kFin, ((S k).length + pushCount q) :=
        Finset.sum_le_sum fun k _ => stepAux_len q v S k
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

theorem cfgSize_step (tm : Turing.FinTM2) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : Turing.TM2.step tm.m c = some c') :
    cfgSize tm c' ≤ cfgSize tm c + stepGrowth tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    refine (cfgSize_stepAux tm (tm.m l) v S).trans ?_
    unfold stepGrowth
    have hl : pushCount (tm.m l) ≤ pushBound tm :=
      Finset.single_le_sum (f := fun l => pushCount (tm.m l)) (fun _ _ => Nat.zero_le _)
        (@Finset.mem_univ _ tm.ΛFin l)
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul le_rfl hl)

theorem cfgSize_iter (tm : Turing.FinTM2) (c₀ : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ∀ (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some c₀) = some c →
        cfgSize tm c ≤ cfgSize tm c₀ + n * stepGrowth tm := by
  intro n
  induction n with
  | zero =>
    intro c h
    simp at h
    subst h
    simp
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip bind (Turing.TM2.step tm.m))^[n] (some c₀) with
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
      have h2 := cfgSize_step tm c' c h'
      have e : (n + 1) * stepGrowth tm = n * stepGrowth tm + stepGrowth tm :=
        Nat.succ_mul n (stepGrowth tm)
      rw [e]
      omega

theorem initList_stk_self (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    ((Turing.initList tm s).stk tm.k₀).length = s.length := by
  simp [Turing.initList]

theorem initList_stk_ne (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K)
    (hk : k ≠ tm.k₀) : ((Turing.initList tm s).stk k).length = 0 := by
  simp [Turing.initList, hk]

theorem cfgSize_initList (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    cfgSize tm (Turing.initList tm s) = s.length := by
  unfold cfgSize
  rw [Finset.sum_eq_single tm.k₀]
  · exact initList_stk_self tm s
  · intro k _ hk
    exact initList_stk_ne tm s k hk
  · intro h
    exact absurd (@Finset.mem_univ _ tm.kFin tm.k₀) h

theorem iter_none (tm : Turing.FinTM2) (d : ℕ) :
    (flip bind (Turing.TM2.step tm.m))^[d]
      (none : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) = none :=
  Function.iterate_fixed rfl d

theorem iter_le_of_halt (tm : Turing.FinTM2) (x : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ))
    (s : ℕ) (hc : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) (hh : hc.l = none)
    (hs : (flip bind (Turing.TM2.step tm.m))^[s] x = some hc)
    (n : ℕ) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hn : (flip bind (Turing.TM2.step tm.m))^[n] x = some c) : n ≤ s := by
  by_contra hlt
  obtain ⟨d, rfl⟩ : ∃ d, n = d + (1 + s) := ⟨n - s - 1, by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hs] at hn
  have h1 : (flip bind (Turing.TM2.step tm.m))^[1] (some hc) = none := by
    obtain ⟨l, v, S⟩ := hc
    simp only at hh
    subst hh
    rfl
  rw [h1, iter_none] at hn
  cases hn

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro f hf
  obtain ⟨P⟩ := hyp f hf
  unfold InTimeSpace
  refine ⟨P.toTM2ComputableAux, P.time,
    Polynomial.X + Polynomial.C (stepGrowth P.tm) * P.time, fun a => ?_⟩
  have hout : Turing.TM2OutputsInTime P.tm (a.map P.inputAlphabet.symm)
      (some [P.outputAlphabet.symm (f a)]) (P.time.eval a.length) := P.outputsFun a
  refine ⟨⟨hout⟩, ?_⟩
  intro n c hc
  obtain ⟨⟨st, hst⟩, hle⟩ := hout
  have hn : n ≤ P.time.eval a.length :=
    le_trans (iter_le_of_halt P.tm (some (Turing.initList P.tm (a.map P.inputAlphabet.symm)))
      st (Turing.haltList P.tm [P.outputAlphabet.symm (f a)]) rfl hst n c hc) hle
  have hsz := cfgSize_iter P.tm _ n c hc
  rw [cfgSize_initList, List.length_map] at hsz
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  have hmul : n * stepGrowth P.tm ≤ stepGrowth P.tm * P.time.eval a.length := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul le_rfl hn
  exact le_trans hsz (Nat.add_le_add le_rfl hmul)

theorem reverse : Result → Hypothesis := by
  intro h
  unfold Hypothesis
  intro f hf
  obtain ⟨M, t, s, hM⟩ := h f hf
  unfold InP
  exact Nonempty.intro
    { toTM2ComputableAux := M, time := t, outputsFun := fun a => (hM a).1.some }
