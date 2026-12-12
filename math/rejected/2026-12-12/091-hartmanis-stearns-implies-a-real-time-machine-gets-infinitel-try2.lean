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
  ∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α →
    ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ e : ℕ → Fin b,
      HasSum (fun n => ((e n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract α) →
    ∀ N : ℕ, ∃ n, N ≤ n ∧ d n ≠ e n

-- @@ Proof
def liftStmt {K : Type} {Γ : K → Type} {Λ σ A : Type} :
    Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ (σ × A)
  | .push k f q => .push k (fun p => f p.1) (liftStmt q)
  | .peek k f q => .peek k (fun p o => (f p.1 o, p.2)) (liftStmt q)
  | .pop k f q => .pop k (fun p o => (f p.1 o, p.2)) (liftStmt q)
  | .load f q => .load (fun p => (f p.1, p.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun p => f p.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun p => f p.1)
  | .halt => .halt

def liftCfg {K : Type} {Γ : K → Type} {Λ σ A : Type} (a : A)
    (c : Turing.TM2.Cfg Γ Λ σ) : Turing.TM2.Cfg Γ Λ (σ × A) :=
  ⟨c.l, (c.var, a), c.stk⟩

theorem stepAux_lift {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ A : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (a : A) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      Turing.TM2.stepAux (liftStmt q) (v, a) S = liftCfg a (Turing.TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
      intro v S
      simp only [liftStmt, Turing.TM2.stepAux]
      exact ih _ _
  | peek k f q ih =>
      intro v S
      simp only [liftStmt, Turing.TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      intro v S
      simp only [liftStmt, Turing.TM2.stepAux]
      exact ih _ _
  | load f q ih =>
      intro v S
      simp only [liftStmt, Turing.TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      intro v S
      cases h : f v <;> simp [liftStmt, Turing.TM2.stepAux, h, ih₁, ih₂]
  | goto f =>
      intro v S
      rfl
  | halt =>
      intro v S
      rfl

def augM {K : Type} {Γ : K → Type} {Λ σ A : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (upd : σ → A → A) (q : Λ) :
    Turing.TM2.Stmt Γ Λ (σ × A) :=
  Turing.TM2.Stmt.load (fun p => (p.1, upd p.1 p.2)) (liftStmt (M q))

theorem step_aug {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ A : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (upd : σ → A → A)
    (c c' : Turing.TM2.Cfg Γ Λ σ) (a : A) (h : Turing.TM2.step M c = some c') :
    Turing.TM2.step (augM M upd) (liftCfg a c) = some (liftCfg (upd c.var a) c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    have h' : Turing.TM2.stepAux (M l) v S = c' := Option.some.inj h
    subst h'
    exact congrArg some (stepAux_lift (M l) (upd v a) v S)

def ctr (N n : ℕ) : Fin (N + 2) := ⟨min n (N + 1), by omega⟩

def ctrUpd (N : ℕ) (x : Fin (N + 2)) : Fin (N + 2) := ⟨min (x.val + 1) (N + 1), by omega⟩

theorem ctr_succ (N n : ℕ) : ctrUpd N (ctr N n) = ctr N (n + 1) := by
  apply Fin.ext
  show min (min n (N + 1) + 1) (N + 1) = min (n + 1) (N + 1)
  omega

theorem rt_patch {b : ℕ} (d : ℕ → Fin b) (hd : RealTimeComputableSeq b d) (N : ℕ)
    (e : ℕ → Fin b) :
    RealTimeComputableSeq b (fun n => if n < N then e n else d n) := by
  obtain ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ, iσ, M, q₀, v₀, out, c, h0, hs⟩ := hd
  refine ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ × Fin (N + 2), inferInstance,
    augM M (fun (_ : σ) (x : Fin (N + 2)) => ctrUpd N x), q₀, (v₀, ctr N 0),
    (fun p => if p.2.val ≤ N then e (p.2.val - 1) else out p.1),
    (fun n => liftCfg (ctr N n) (c n)), ?_, ?_⟩
  · show liftCfg (ctr N 0) (c 0) = _
    rw [h0]
    rfl
  · intro n
    obtain ⟨h1, h2⟩ := hs n
    refine ⟨?_, ?_⟩
    · show Turing.TM2.step (augM M (fun (_ : σ) (x : Fin (N + 2)) => ctrUpd N x))
          (liftCfg (ctr N n) (c n)) = some (liftCfg (ctr N (n + 1)) (c (n + 1)))
      rw [← ctr_succ N n]
      exact step_aug M _ (c n) (c (n + 1)) (ctr N n) h1
    · show (if (ctr N (n + 1)).val ≤ N then e ((ctr N (n + 1)).val - 1)
          else out (c (n + 1)).var) = (if n < N then e n else d n)
      have hv : (ctr N (n + 1)).val = min (n + 1) (N + 1) := rfl
      rw [hv]
      by_cases hn : n < N
      · rw [if_pos (by omega), if_pos hn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hn, h2]

theorem main : Hypothesis → Result := by
  intro H b hb α halg hirr d hd e he N
  by_contra hcon
  push_neg at hcon
  have key : (fun n => if n < N then e n else d n) = e := by
    funext n
    by_cases h : n < N
    · rw [if_pos h]
    · rw [if_neg h]
      exact hcon n (by omega)
  have hrt := rt_patch d hd N e
  rw [key] at hrt
  rcases H b hb α ⟨e, hrt, he⟩ with ⟨q, hq⟩ | ht
  · exact hirr (Set.mem_range.mpr ⟨q, hq.symm⟩)
  · exact absurd halg ht

theorem reverse : Result → Hypothesis := by
  intro hR b hb x hx
  obtain ⟨d, hd, hs⟩ := hx
  by_cases hq : ∃ q : ℚ, x = (q : ℝ)
  · exact Or.inl hq
  · right
    intro halg
    have hirr : Irrational x := by
      intro h
      obtain ⟨q, hq'⟩ := Set.mem_range.mp h
      exact hq ⟨q, hq'.symm⟩
    obtain ⟨n, -, hn⟩ := hR b hb x halg hirr d hd d hs 0
    exact hn rfl
