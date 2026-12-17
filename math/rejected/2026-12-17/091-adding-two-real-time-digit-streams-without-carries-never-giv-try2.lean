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
/-- The real number whose base-`c` digits are `d`. -/
def baseVal (c : ℕ) (d : ℕ → Fin c) : ℝ :=
  ∑' n, ((d n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)

/-- If two digit streams are each printed in real time and can be added position by
position without carries, the sum of the two numbers they define is rational or
transcendental. -/
def Result : Prop :=
  ∀ c : ℕ, 2 ≤ c → ∀ d e : ℕ → Fin c,
    RealTimeComputableSeq c d → RealTimeComputableSeq c e →
    (∀ n, (d n : ℕ) + (e n : ℕ) < c) →
    (∃ q : ℚ, baseVal c d + baseVal c e = (q : ℝ)) ∨
      Transcendental ℚ (baseVal c d + baseVal c e)

-- @@ Proof
variable {K1 K2 : Type} {Γ1 : K1 → Type} {Γ2 : K2 → Type} {Λ1 Λ2 σ1 σ2 : Type}

def mergeStk (S1 : ∀ k, List (Γ1 k)) (S2 : ∀ k, List (Γ2 k)) :
    ∀ k : K1 ⊕ K2, List (Sum.elim Γ1 Γ2 k)
  | Sum.inl a => S1 a
  | Sum.inr b => S2 b

def pairL (o1 : Option Λ1) (o2 : Option Λ2) : Option (Λ1 × Λ2) :=
  o1.bind (fun a => o2.map (fun b => (a, b)))

def comb (a1 : Turing.TM2.Cfg Γ1 Λ1 σ1) (a2 : Turing.TM2.Cfg Γ2 Λ2 σ2) :
    Turing.TM2.Cfg (Sum.elim Γ1 Γ2) (Λ1 × Λ2) (σ1 × σ2) :=
  ⟨pairL a1.l a2.l, (a1.var, a2.var), mergeStk a1.stk a2.stk⟩

def liftR (g : σ1 → Λ1) :
    Turing.TM2.Stmt Γ2 Λ2 σ2 → Turing.TM2.Stmt (Sum.elim Γ1 Γ2) (Λ1 × Λ2) (σ1 × σ2)
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (liftR g q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftR g q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftR g q)
  | .load a q => .load (fun v => (v.1, a v.2)) (liftR g q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (liftR g q₁) (liftR g q₂)
  | .goto h => .goto (fun v => (g v.1, h v.2))
  | .halt => .halt

def liftL (s2 : Turing.TM2.Stmt Γ2 Λ2 σ2) :
    Turing.TM2.Stmt Γ1 Λ1 σ1 → Turing.TM2.Stmt (Sum.elim Γ1 Γ2) (Λ1 × Λ2) (σ1 × σ2)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftL s2 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftL s2 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftL s2 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftL s2 q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (liftL s2 q₁) (liftL s2 q₂)
  | .goto g => liftR g s2
  | .halt => .halt

theorem upd_self' {α : Type} [DecidableEq α] {β : α → Type} (f : ∀ a, β a) (a : α)
    (v : β a) : Function.update f a v a = v := by
  simp

theorem upd_ne' {α : Type} [DecidableEq α] {β : α → Type} (f : ∀ a, β a) {a a' : α}
    (h : a ≠ a') (v : β a') : Function.update f a' v a = f a := by
  simp [h]

theorem merge_update_inr [DecidableEq K1] [DecidableEq K2]
    (S1 : ∀ k, List (Γ1 k)) (S2 : ∀ k, List (Γ2 k)) (k : K2) (x : List (Γ2 k)) :
    Function.update (mergeStk S1 S2) (Sum.inr k) x = mergeStk S1 (Function.update S2 k x) := by
  funext j
  cases j with
  | inl a =>
    exact upd_ne' (mergeStk S1 S2) (show (Sum.inl a : K1 ⊕ K2) ≠ Sum.inr k by simp) x
  | inr b =>
    by_cases h : b = k
    · subst h
      first
        | exact (upd_self' (β := fun j : K1 ⊕ K2 => List (Sum.elim Γ1 Γ2 j))
            (mergeStk S1 S2) (Sum.inr b) x).trans (upd_self' S2 b x).symm
        | simp [mergeStk]
    · exact (upd_ne' (mergeStk S1 S2)
        (show (Sum.inr b : K1 ⊕ K2) ≠ Sum.inr k from fun e => h (Sum.inr_injective e)) x).trans
        (upd_ne' S2 h x).symm

theorem merge_update_inl [DecidableEq K1] [DecidableEq K2]
    (S1 : ∀ k, List (Γ1 k)) (S2 : ∀ k, List (Γ2 k)) (k : K1) (x : List (Γ1 k)) :
    Function.update (mergeStk S1 S2) (Sum.inl k) x = mergeStk (Function.update S1 k x) S2 := by
  funext j
  cases j with
  | inl a =>
    by_cases h : a = k
    · subst h
      first
        | exact (upd_self' (β := fun j : K1 ⊕ K2 => List (Sum.elim Γ1 Γ2 j))
            (mergeStk S1 S2) (Sum.inl a) x).trans (upd_self' S1 a x).symm
        | simp [mergeStk]
    · exact (upd_ne' (mergeStk S1 S2)
        (show (Sum.inl a : K1 ⊕ K2) ≠ Sum.inl k from fun e => h (Sum.inl_injective e)) x).trans
        (upd_ne' S1 h x).symm
  | inr b =>
    exact upd_ne' (mergeStk S1 S2) (show (Sum.inr b : K1 ⊕ K2) ≠ Sum.inl k by simp) x

theorem liftR_spec [DecidableEq K1] [DecidableEq K2] (g : σ1 → Λ1) (v1 : σ1)
    (S1 : ∀ k, List (Γ1 k)) :
    ∀ (s2 : Turing.TM2.Stmt Γ2 Λ2 σ2) (v2 : σ2) (S2 : ∀ k, List (Γ2 k)),
      Turing.TM2.stepAux (liftR (Γ1 := Γ1) g s2) (v1, v2) (mergeStk S1 S2) =
        ⟨(Turing.TM2.stepAux s2 v2 S2).l.map (fun l => (g v1, l)),
          (v1, (Turing.TM2.stepAux s2 v2 S2).var),
          mergeStk S1 (Turing.TM2.stepAux s2 v2 S2).stk⟩ := by
  intro s2
  induction s2 with
  | push k f q ih =>
    intro v2 S2
    exact (congrArg (Turing.TM2.stepAux (liftR (Γ1 := Γ1) g q) (v1, v2))
      (merge_update_inr S1 S2 k (f v2 :: S2 k))).trans
      (ih v2 (Function.update S2 k (f v2 :: S2 k)))
  | peek k f q ih =>
    intro v2 S2
    exact ih (f v2 (S2 k).head?) S2
  | pop k f q ih =>
    intro v2 S2
    exact (congrArg (Turing.TM2.stepAux (liftR (Γ1 := Γ1) g q) (v1, f v2 (S2 k).head?))
      (merge_update_inr S1 S2 k (S2 k).tail)).trans
      (ih (f v2 (S2 k).head?) (Function.update S2 k (S2 k).tail))
  | load a q ih =>
    intro v2 S2
    exact ih (a v2) S2
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v2 S2
    have e1 : Turing.TM2.stepAux (liftR (Γ1 := Γ1) g (Turing.TM2.Stmt.branch p q₁ q₂))
        (v1, v2) (mergeStk S1 S2)
        = cond (p v2) (Turing.TM2.stepAux (liftR (Γ1 := Γ1) g q₁) (v1, v2) (mergeStk S1 S2))
          (Turing.TM2.stepAux (liftR (Γ1 := Γ1) g q₂) (v1, v2) (mergeStk S1 S2)) := rfl
    have e2 : Turing.TM2.stepAux (Turing.TM2.Stmt.branch p q₁ q₂) v2 S2
        = cond (p v2) (Turing.TM2.stepAux q₁ v2 S2) (Turing.TM2.stepAux q₂ v2 S2) := rfl
    rw [e1, e2]
    cases p v2
    · exact ih₂ v2 S2
    · exact ih₁ v2 S2
  | goto h' =>
    intro v2 S2
    rfl
  | halt =>
    intro v2 S2
    rfl

theorem liftL_spec [DecidableEq K1] [DecidableEq K2] (s2 : Turing.TM2.Stmt Γ2 Λ2 σ2)
    (v2 : σ2) (S2 : ∀ k, List (Γ2 k)) :
    ∀ (s1 : Turing.TM2.Stmt Γ1 Λ1 σ1) (v1 : σ1) (S1 : ∀ k, List (Γ1 k)),
      (Turing.TM2.stepAux s1 v1 S1).l ≠ none →
      Turing.TM2.stepAux (liftL s2 s1) (v1, v2) (mergeStk S1 S2) =
        comb (Turing.TM2.stepAux s1 v1 S1) (Turing.TM2.stepAux s2 v2 S2) := by
  intro s1
  induction s1 with
  | push k f q ih =>
    intro v1 S1 h
    exact (congrArg (Turing.TM2.stepAux (liftL s2 q) (v1, v2))
      (merge_update_inl S1 S2 k (f v1 :: S1 k))).trans
      (ih v1 (Function.update S1 k (f v1 :: S1 k)) h)
  | peek k f q ih =>
    intro v1 S1 h
    exact ih (f v1 (S1 k).head?) S1 h
  | pop k f q ih =>
    intro v1 S1 h
    exact (congrArg (Turing.TM2.stepAux (liftL s2 q) (f v1 (S1 k).head?, v2))
      (merge_update_inl S1 S2 k (S1 k).tail)).trans
      (ih (f v1 (S1 k).head?) (Function.update S1 k (S1 k).tail) h)
  | load a q ih =>
    intro v1 S1 h
    exact ih (a v1) S1 h
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v1 S1
    have e1 : Turing.TM2.stepAux (liftL s2 (Turing.TM2.Stmt.branch p q₁ q₂))
        (v1, v2) (mergeStk S1 S2)
        = cond (p v1) (Turing.TM2.stepAux (liftL s2 q₁) (v1, v2) (mergeStk S1 S2))
          (Turing.TM2.stepAux (liftL s2 q₂) (v1, v2) (mergeStk S1 S2)) := rfl
    have e2 : Turing.TM2.stepAux (Turing.TM2.Stmt.branch p q₁ q₂) v1 S1
        = cond (p v1) (Turing.TM2.stepAux q₁ v1 S1) (Turing.TM2.stepAux q₂ v1 S1) := rfl
    rw [e1, e2]
    cases p v1
    · exact ih₂ v1 S1
    · exact ih₁ v1 S1
  | goto g =>
    intro v1 S1 _
    exact liftR_spec g v1 S1 s2 v2 S2
  | halt =>
    intro v1 S1 h
    exact (h rfl).elim

theorem l_ne_none {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (a x : Turing.TM2.Cfg Γ Λ σ)
    (h : Turing.TM2.step M a = some x) : a.l ≠ none := by
  obtain ⟨l, v, S⟩ := a
  cases l with
  | none =>
    first
      | exact Option.noConfusion (show (none : Option (Turing.TM2.Cfg Γ Λ σ)) = some x from h)
      | simp [Turing.TM2.step] at h
  | some q => exact Option.some_ne_none q

theorem comb_step [DecidableEq K1] [DecidableEq K2]
    (M1 : Λ1 → Turing.TM2.Stmt Γ1 Λ1 σ1) (M2 : Λ2 → Turing.TM2.Stmt Γ2 Λ2 σ2)
    (a1 a1' : Turing.TM2.Cfg Γ1 Λ1 σ1) (a2 a2' : Turing.TM2.Cfg Γ2 Λ2 σ2)
    (h1 : Turing.TM2.step M1 a1 = some a1') (h2 : Turing.TM2.step M2 a2 = some a2')
    (hl : a1'.l ≠ none) :
    Turing.TM2.step (fun q : Λ1 × Λ2 => liftL (M2 q.2) (M1 q.1)) (comb a1 a2) =
      some (comb a1' a2') := by
  obtain ⟨_ | l1, x1, S1⟩ := a1
  · first
      | exact Option.noConfusion
          (show (none : Option (Turing.TM2.Cfg Γ1 Λ1 σ1)) = some a1' from h1)
      | simp [Turing.TM2.step] at h1
  obtain ⟨_ | l2, x2, S2⟩ := a2
  · first
      | exact Option.noConfusion
          (show (none : Option (Turing.TM2.Cfg Γ2 Λ2 σ2)) = some a2' from h2)
      | simp [Turing.TM2.step] at h2
  have h1' : Turing.TM2.stepAux (M1 l1) x1 S1 = a1' :=
    Option.some.inj (show some (Turing.TM2.stepAux (M1 l1) x1 S1) = some a1' from h1)
  have h2' : Turing.TM2.stepAux (M2 l2) x2 S2 = a2' :=
    Option.some.inj (show some (Turing.TM2.stepAux (M2 l2) x2 S2) = some a2' from h2)
  subst h1' h2'
  exact congrArg some (liftL_spec (M2 l2) x2 S2 (M1 l1) x1 S1 hl)

theorem geom_term (c : ℝ) (hcne : c ≠ 0) (n : ℕ) :
    (c - 1) / c ^ (n + 1) = (1 - 1 / c) * (1 / c) ^ n := by
  first
    | (rw [div_pow, one_pow, pow_succ, one_sub_div hcne, div_mul_div_comm, mul_one,
        mul_comm (c ^ n) c])
    | (rw [div_pow, one_pow, pow_succ]; field_simp; ring)
    | (rw [div_pow, one_pow, pow_succ]; field_simp)
    | (field_simp; ring)

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro c hc d e hd he hde
  unfold RealTimeComputableSeq at hd he
  obtain ⟨K1, iK1, dK1, Γ1, iΓ1, Λ1, iΛ1, σ1, iσ1, M1, q1, w1, out1, c1, h10, h1⟩ := hd
  obtain ⟨K2, iK2, dK2, Γ2, iΓ2, Λ2, iΛ2, σ2, iσ2, M2, q2, w2, out2, c2, h20, h2⟩ := he
  have hc0 : 0 < c := by omega
  have hs : RealTimeComputableSeq c
      (fun n => (⟨(d n : ℕ) + (e n : ℕ), hde n⟩ : Fin c)) := by
    unfold RealTimeComputableSeq
    refine ⟨K1 ⊕ K2, inferInstance, inferInstance, Sum.elim Γ1 Γ2,
      fun k => match k with
        | Sum.inl a => iΓ1 a
        | Sum.inr b => iΓ2 b,
      Λ1 × Λ2, inferInstance, σ1 × σ2, inferInstance,
      fun q => liftL (M2 q.2) (M1 q.1), (q1, q2), (w1, w2),
      fun v => ⟨((out1 v.1 : ℕ) + (out2 v.2 : ℕ)) % c, Nat.mod_lt _ hc0⟩,
      fun n => comb (c1 n) (c2 n), ?_, ?_⟩
    · show comb (c1 0) (c2 0) = _
      have e0 : mergeStk (Γ1 := Γ1) (Γ2 := Γ2) (fun _ => []) (fun _ => []) = fun _ => [] := by
        funext k
        cases k <;> rfl
      exact (congrArg₂ (comb (Γ1 := Γ1) (Γ2 := Γ2)) h10 h20).trans
        (congrArg (fun S => (⟨some (q1, q2), (w1, w2), S⟩ :
          Turing.TM2.Cfg (Sum.elim Γ1 Γ2) (Λ1 × Λ2) (σ1 × σ2))) e0)
    · intro n
      refine ⟨comb_step M1 M2 (c1 n) (c1 (n + 1)) (c2 n) (c2 (n + 1)) (h1 n).1 (h2 n).1
        (l_ne_none M1 _ _ (h1 (n + 1)).1), ?_⟩
      have ho1 := (h1 n).2
      have ho2 := (h2 n).2
      apply Fin.ext
      show ((out1 (c1 (n + 1)).var : ℕ) + (out2 (c2 (n + 1)).var : ℕ)) % c
        = (d n : ℕ) + (e n : ℕ)
      rw [ho1, ho2]
      exact Nat.mod_eq_of_lt (hde n)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hr0 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
  have hr1 : (1 : ℝ) / (c : ℝ) < 1 := by
    rw [div_lt_one hcR]
    exact_mod_cast (show 1 < c by omega)
  have hcne : (c : ℝ) ≠ 0 := hcR.ne'
  have hg : HasSum (fun n : ℕ => ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1)) 1 := by
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - 1 / (c : ℝ))
    rw [mul_inv_cancel₀ (sub_pos.mpr hr1).ne'] at h
    convert h using 1
    funext n
    exact geom_term (c : ℝ) hcne n
  have key : ∀ m n : ℕ, m < c →
      (m : ℝ) / (c : ℝ) ^ (n + 1) ≤ ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1) := by
    intro m n hm
    have hm' : m + 1 ≤ c := by omega
    have h3 : (m : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hm'
    gcongr
    linarith
  have hsd : Summable (fun n => ((d n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => key (d n : ℕ) n (d n).isLt) hg.summable
  have hse : Summable (fun n => ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => key (e n : ℕ) n (e n).isLt) hg.summable
  have hX : HasSum (fun n => (((⟨(d n : ℕ) + (e n : ℕ), hde n⟩ : Fin c) : ℕ) : ℝ)
      / (c : ℝ) ^ (n + 1)) (baseVal c d + baseVal c e) := by
    unfold baseVal
    convert hsd.hasSum.add hse.hasSum using 1
    funext n
    first
      | (simp only [Nat.cast_add, add_div]; done)
      | (push_cast; ring)
      | simp [add_div]
  have hX1 := hasSum_le (fun n => key _ n (Fin.isLt _)) hX hg
  have hX0 := hX.nonneg (fun n => by positivity)
  rcases hX1.lt_or_eq with hlt | heq
  · apply H c hc
    unfold RealTimeComputableReal
    refine ⟨_, hs, ?_⟩
    rw [Int.fract_eq_self.mpr ⟨hX0, hlt⟩]
    exact hX
  · left
    exact ⟨1, by simp [heq]⟩
