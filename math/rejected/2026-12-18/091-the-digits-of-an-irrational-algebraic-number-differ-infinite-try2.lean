-- @@ Hyp
/-- A digit sequence `d : ℕ → Fin b` can be computed in real time: a multi-stack
machine (Mathlib's `Turing.TM2`, with finitely many stacks, finite stack alphabets,
finitely many labels and a finite internal state) runs from the start configuration,
where every stack is empty. It never halts, and right after step `n + 1` its
internal state shows the `n`-th digit. So it prints exactly one digit per step. -/
def RealTimeComputableSeq (b : ℕ) (d : ℕ → Fin b) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (Γ : K → Type) (_ : ∀ k, Fintype (Γ k))
    (Λ : Type) (_ : Fintype Λ) (σ : Type) (_ : Fintype σ)
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (q₀ : Λ) (v₀ : σ) (out : σ → Fin b)
    (c : ℕ → Turing.TM2.Cfg Γ Λ σ),
      c 0 = ⟨some q₀, v₀, fun _ => []⟩ ∧
      ∀ n, Turing.TM2.step M (c n) = some (c (n + 1)) ∧ out (c (n + 1)).var = d n

/-- A real number `x` can be computed in real time in base `b` if some base-`b`
expansion of its fractional part has a digit sequence that can be computed in
real time. -/
def RealTimeComputableReal (b : ℕ) (x : ℝ) : Prop :=
  ∃ d : ℕ → Fin b, RealTimeComputableSeq b d ∧
    HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x)

/-- Hartmanis–Stearns conjecture: every real number that can be computed in real
time in some base `b ≥ 2` is either rational or transcendental. -/
def Hypothesis : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x →
    (∃ q : ℚ, x = (q : ℝ)) ∨ Transcendental ℚ x

-- @@ Stmt
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, Irrational x → IsAlgebraic ℚ x →
    ∀ d : ℕ → Fin b,
      HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x) →
    ∀ m : ℕ, ∀ e : ℕ → Fin m, RealTimeComputableSeq m e →
    ∀ φ : Fin m → Fin b, ∀ N : ℕ, ∃ n, N ≤ n ∧ d n ≠ φ (e n)

-- @@ Proof
def hsLiftStmt {K : Type} {Γ : K → Type} {Λ σ C : Type} :
    Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ (σ × C)
  | .push k f q => .push k (fun v => f v.1) (hsLiftStmt q)
  | .peek k f q => .peek k (fun v a => (f v.1 a, v.2)) (hsLiftStmt q)
  | .pop k f q => .pop k (fun v a => (f v.1 a, v.2)) (hsLiftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (hsLiftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (hsLiftStmt q₁) (hsLiftStmt q₂)
  | .goto f => .goto (fun v => f v.1)
  | .halt => .halt

abbrev hsLiftCfg {K : Type} {Γ : K → Type} {Λ σ C : Type}
    (c : Turing.TM2.Cfg Γ Λ σ) (x : C) : Turing.TM2.Cfg Γ Λ (σ × C) :=
  ⟨c.l, (c.var, x), c.stk⟩

def hsLiftMachine {K : Type} {Γ : K → Type} {Λ σ C : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (g : C → C) : Λ → Turing.TM2.Stmt Γ Λ (σ × C) :=
  fun l => .load (fun v => (v.1, g v.2)) (hsLiftStmt (M l))

theorem hsStepAux_lift {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ C : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (x : C) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (hsLiftStmt (C := C) q) (v, x) S =
      ⟨(Turing.TM2.stepAux q v S).l, ((Turing.TM2.stepAux q v S).var, x),
        (Turing.TM2.stepAux q v S).stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
    first
    | (simp only [hsLiftStmt, Turing.TM2.stepAux]; exact ih _ _)
    | exact ih _ _
    | simp [hsLiftStmt, ih]
  | peek k f q ih =>
    first
    | (simp only [hsLiftStmt, Turing.TM2.stepAux]; exact ih _ _)
    | exact ih _ _
    | simp [hsLiftStmt, ih]
  | pop k f q ih =>
    first
    | (simp only [hsLiftStmt, Turing.TM2.stepAux]; exact ih _ _)
    | exact ih _ _
    | simp [hsLiftStmt, ih]
  | load a q ih =>
    first
    | (simp only [hsLiftStmt, Turing.TM2.stepAux]; exact ih _ _)
    | exact ih _ _
    | simp [hsLiftStmt, ih]
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases h : f v
    · first
      | (simp only [hsLiftStmt, Turing.TM2.stepAux, h, cond_false]; exact ih₂ _ _)
      | simp [hsLiftStmt, h, ih₂]
    · first
      | (simp only [hsLiftStmt, Turing.TM2.stepAux, h, cond_true]; exact ih₁ _ _)
      | simp [hsLiftStmt, h, ih₁]
  | goto f =>
    first
    | rfl
    | simp [hsLiftStmt]
  | halt =>
    first
    | rfl
    | simp [hsLiftStmt]

theorem hsStep_lift {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ C : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (g : C → C) (c c' : Turing.TM2.Cfg Γ Λ σ) (x : C)
    (h : Turing.TM2.step M c = some c') :
    Turing.TM2.step (hsLiftMachine M g) (hsLiftCfg c x) = some (hsLiftCfg c' (g x)) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none =>
    first
    | (simp [Turing.TM2.step] at h)
    | exact Option.noConfusion h
  | some l =>
    simp only [Turing.TM2.step, Option.some.injEq] at h
    subst h
    show some (Turing.TM2.stepAux (hsLiftStmt (C := C) (M l)) (v, g x) S) =
      some (hsLiftCfg (Turing.TM2.stepAux (M l) v S) (g x))
    rw [hsStepAux_lift]

def hsCtr (N n : ℕ) : Fin (N + 2) :=
  ⟨if n ≤ N + 1 then n else N + 1, by split <;> omega⟩

def hsCtrStep (N : ℕ) (i : Fin (N + 2)) : Fin (N + 2) := hsCtr N (i.val + 1)

theorem hsCtr_val (N n : ℕ) : (hsCtr N n).val = if n ≤ N + 1 then n else N + 1 := rfl

theorem hsCtr_succ (N n : ℕ) : hsCtr N (n + 1) = hsCtrStep N (hsCtr N n) := by
  apply Fin.ext
  simp only [hsCtrStep, hsCtr_val]
  split_ifs <;> omega

theorem rt_of_eventually_eq {b m : ℕ} {d : ℕ → Fin b} {e : ℕ → Fin m}
    (he : RealTimeComputableSeq m e) (φ : Fin m → Fin b) (N : ℕ)
    (hde : ∀ n, N ≤ n → d n = φ (e n)) : RealTimeComputableSeq b d := by
  obtain ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ, iσ, M, q₀, v₀, out, c, hc0, hc⟩ := he
  refine ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ × Fin (N + 2), inferInstance,
    hsLiftMachine M (hsCtrStep N), q₀, (v₀, hsCtr N 0),
    fun p => if p.2.val ≤ N then d (p.2.val - 1) else φ (out p.1),
    fun n => hsLiftCfg (c n) (hsCtr N n), ?_, ?_⟩
  · show hsLiftCfg (c 0) (hsCtr N 0) = ⟨some q₀, (v₀, hsCtr N 0), fun _ => []⟩
    rw [hc0]
  · intro n
    obtain ⟨hs, ho⟩ := hc n
    refine ⟨?_, ?_⟩
    · show Turing.TM2.step (hsLiftMachine M (hsCtrStep N)) (hsLiftCfg (c n) (hsCtr N n)) =
        some (hsLiftCfg (c (n + 1)) (hsCtr N (n + 1)))
      rw [hsCtr_succ N n]
      exact hsStep_lift M (hsCtrStep N) (c n) (c (n + 1)) (hsCtr N n) hs
    · have hv := hsCtr_val N (n + 1)
      show (if (hsCtr N (n + 1)).val ≤ N then d ((hsCtr N (n + 1)).val - 1)
        else φ (out (c (n + 1)).var)) = d n
      by_cases hn : n < N
      · have h1 : (hsCtr N (n + 1)).val = n + 1 := by
          rw [hv]; split_ifs <;> omega
        rw [h1, if_pos (show n + 1 ≤ N by omega)]
        simp
      · have h1 : ¬ (hsCtr N (n + 1)).val ≤ N := by
          rw [hv]; split_ifs <;> omega
        rw [if_neg h1, ho, hde n (by omega)]

theorem main : Hypothesis → Result := by
  intro hH b hb x hirr halg d hd m e he φ N
  by_contra hcon
  push_neg at hcon
  have hrt : RealTimeComputableSeq b d := rt_of_eventually_eq he φ N hcon
  rcases hH b hb x ⟨d, hrt, hd⟩ with ⟨q, hq⟩ | htr
  · exact hirr ⟨q, hq.symm⟩
  · exact htr halg
