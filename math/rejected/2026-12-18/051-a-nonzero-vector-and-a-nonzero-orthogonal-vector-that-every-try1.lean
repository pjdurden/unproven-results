-- @@ Hyp
/-- The invariant subspace problem for Hilbert spaces: every bounded linear operator
on a separable, infinite-dimensional complex Hilbert space has a closed invariant
subspace other than `{0}` and the whole space. -/
def Hypothesis : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Stmt
open scoped InnerProductSpace

/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits nonzero vectors `x`, `y` with `y` orthogonal to every iterate `T^n x`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, ⟪y, (⇑T)^[n] x⟫_ℂ = 0

-- @@ Proof
open scoped InnerProductSpace

theorem orbit_mem {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) (hV : ∀ x ∈ V, T x ∈ V) (x : H) (hx : x ∈ V) :
    ∀ n : ℕ, (⇑T)^[n] x ∈ V := by
  intro n
  induction n with
  | zero => first | exact hx | simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hV _ ih

theorem orth_ne_bot {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Submodule ℂ H) (hc : IsClosed (V : Set H)) (htop : V ≠ ⊤) : Vᗮ ≠ ⊥ := by
  intro h
  apply htop
  first
    | have h1 : Vᗮᗮ = V.topologicalClosure := Submodule.orthogonal_orthogonal_eq_closure V
      have h2 : V.topologicalClosure = V := hc.submodule_topologicalClosure_eq
      calc V = V.topologicalClosure := h2.symm
        _ = Vᗮᗮ := h1.symm
        _ = (⊥ : Submodule ℂ H)ᗮ := by rw [h]
        _ = ⊤ := Submodule.bot_orthogonal_eq_top
    | have h1 : Vᗮᗮ = V.topologicalClosure := Submodule.orthogonal_orthogonal_eq_closure
      have h2 : V.topologicalClosure = V := hc.submodule_topologicalClosure_eq
      calc V = V.topologicalClosure := h2.symm
        _ = Vᗮᗮ := h1.symm
        _ = (⊥ : Submodule ℂ H)ᗮ := by rw [h]
        _ = ⊤ := Submodule.bot_orthogonal_eq_top
    | haveI : CompleteSpace V := hc.completeSpace_coe
      exact Submodule.orthogonal_eq_bot_iff.mp h

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro hyp H _ _ _ _ hfin T
  obtain ⟨V, hc, hbot, htop, hinv⟩ := hyp H hfin T
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨y, hyV, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (orth_ne_bot V hc htop)
  refine ⟨x, y, hx0, hy0, fun n => ?_⟩
  have hm := orbit_mem T V hinv x hxV n
  first
    | exact Submodule.inner_left_of_mem_orthogonal hm hyV
    | exact (Submodule.mem_orthogonal' V y).mp hyV _ hm

def orbitClosure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x)).topologicalClosure

theorem span_orbit_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) :
    ∀ z ∈ Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x),
      T z ∈ Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x) := by
  have h : Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x) ≤
      (Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x)).comap (T : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have e : T ((⇑T)^[n] x) = (⇑T)^[n+1] x := (Function.iterate_succ_apply' (⇑T) n x).symm
    have hm : (⇑T)^[n+1] x ∈ Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x) :=
      Submodule.subset_span ⟨n + 1, rfl⟩
    rw [← e] at hm
    exact hm
  intro z hz
  exact h hz

theorem orbitClosure_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : ∀ z ∈ orbitClosure T x, T z ∈ orbitClosure T x := by
  have hle : orbitClosure T x ≤ (orbitClosure T x).comap (T : H →ₗ[ℂ] H) := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · intro z hz
      exact Submodule.le_topologicalClosure
        (Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x)) (span_orbit_inv T x z hz)
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  intro z hz
  exact hle hz

theorem mem_orth_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (y z : H) :
    z ∈ (Submodule.span ℂ {y})ᗮ ↔ ⟪y, z⟫_ℂ = 0 := by
  first
    | exact Submodule.mem_orthogonal_singleton_iff_inner_right
    | refine ⟨fun hz => Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_span_singleton_self y) hz, fun hz => ?_⟩
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, hz, mul_zero]

theorem reverse : Result → Hypothesis := by
  unfold Result Hypothesis
  intro res H _ _ _ _ hfin T
  obtain ⟨x, y, hx0, hy0, hxy⟩ := res H hfin T
  refine ⟨orbitClosure T x, Submodule.isClosed_topologicalClosure _, ?_, ?_, orbitClosure_inv T x⟩
  · intro h
    apply hx0
    have hx : x ∈ orbitClosure T x :=
      Submodule.le_topologicalClosure
        (Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x)) (Submodule.subset_span ⟨0, rfl⟩)
    rw [h] at hx
    first
      | exact (Submodule.mem_bot ℂ).mp hx
      | simpa using hx
  · intro h
    apply hy0
    have hcl : IsClosed (((Submodule.span ℂ {y})ᗮ : Submodule ℂ H) : Set H) := by
      first
        | exact Submodule.isClosed_orthogonal _
        | exact Submodule.isClosed_orthogonal
    have hK : orbitClosure T x ≤ (Submodule.span ℂ {y})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ hcl
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact (mem_orth_iff y _).mpr (hxy n)
    have hyc : y ∈ orbitClosure T x := by
      rw [h]
      exact Submodule.mem_top
    have hy : y ∈ (Submodule.span ℂ {y})ᗮ := hK hyc
    have h0 : ⟪y, y⟫_ℂ = 0 := (mem_orth_iff y y).mp hy
    first
      | exact inner_self_eq_zero.mp h0
      | simpa using h0
