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
/-- Every bounded operator on a complex Hilbert space of dimension at least two
(no single vector spans the space), separable or not, finite-dimensional or not,
has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∀ x : H, Submodule.span ℂ {x} ≠ ⊤) →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
theorem exists_ne_zero_of_dim {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : ∀ x : H, Submodule.span ℂ {x} ≠ ⊤) : ∃ y : H, y ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hdim 0
  ext z
  simp [hc z]

theorem fin_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (hdim : ∀ x : H, Submodule.span ℂ {x} ≠ ⊤) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H,
      IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  obtain ⟨y, hy⟩ := exists_ne_zero_of_dim hdim
  haveI : Nontrivial H := ⟨⟨y, 0, hy⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  refine ⟨Submodule.span ℂ {v}, Submodule.isClosed_of_finiteDimensional _, ?_, hdim v, ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact hv0
  · intro z hz
    rw [Submodule.mem_span_singleton] at hz ⊢
    obtain ⟨c, rfl⟩ := hz
    exact ⟨c * μ, by rw [map_smul, hTv, smul_smul]⟩

theorem orbit_span_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) :
    ∀ y ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x),
      T y ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) := by
  have hle : Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) ≤
      (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).comap (T : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show T ((T ^ n) x) ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)
    apply Submodule.subset_span
    exact ⟨n + 1, by
      show (T ^ (n + 1)) x = T ((T ^ n) x)
      rw [pow_succ', ContinuousLinearMap.mul_apply]⟩
  intro y hy
  exact hle hy

theorem closure_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (W : Submodule ℂ H) (hW : ∀ y ∈ W, T y ∈ W) :
    ∀ y ∈ W.topologicalClosure, T y ∈ W.topologicalClosure := by
  intro y hy
  have hy' : y ∈ closure (W : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hy
  have h2 : T y ∈ closure (W : Set H) :=
    map_mem_closure T.continuous hy' (by intro z hz; exact hW z hz)
  rw [← Submodule.topologicalClosure_coe] at h2
  exact h2

theorem nonsep_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hsep : ¬ TopologicalSpace.SeparableSpace H) (x : H) (hx : x ≠ 0) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H,
      IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  refine ⟨(Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure,
    Submodule.isClosed_topologicalClosure _, ?_, ?_,
    closure_inv T _ (orbit_span_inv T x)⟩
  · intro hb
    have hxW : x ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) :=
      Submodule.subset_span ⟨0, by simp⟩
    have hxV := Submodule.le_topologicalClosure _ hxW
    rw [hb] at hxV
    exact hx ((Submodule.mem_bot ℂ).mp hxV)
  · intro htop
    apply hsep
    have hW : TopologicalSpace.IsSeparable
        ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) : Submodule ℂ H) : Set H) :=
      (Set.countable_range _).isSeparable.span
    have hcl : TopologicalSpace.IsSeparable
        (closure ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) :
          Submodule ℂ H) : Set H)) := hW.closure
    have hset : ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure :
        Set H) = Set.univ := by
      rw [htop, Submodule.top_coe]
    rw [Submodule.topologicalClosure_coe] at hset
    rw [hset] at hcl
    exact TopologicalSpace.isSeparable_univ_iff.mp hcl

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro H _ _ _ hdim T
  by_cases hfd : FiniteDimensional ℂ H
  · haveI := hfd
    exact fin_case hdim T
  · by_cases hsep : TopologicalSpace.SeparableSpace H
    · haveI := hsep
      exact hyp H hfd T
    · obtain ⟨x, hx⟩ := exists_ne_zero_of_dim hdim
      exact nonsep_case hsep x hx T

theorem fd_of_span_top {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) (hx : Submodule.span ℂ {x} = ⊤) : FiniteDimensional ℂ H := by
  first
    | exact ⟨⟨{x}, by simpa using hx⟩⟩
    | exact Module.finite_def.mpr ⟨{x}, by simpa using hx⟩
    | (have h1 : FiniteDimensional ℂ (Submodule.span ℂ {x}) :=
          FiniteDimensional.span_singleton x
       rw [hx] at h1
       exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule ℂ H) rfl))

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  unfold Hypothesis
  intro H _ _ _ _ hfin T
  exact hR H (fun x hx => hfin (fd_of_span_top x hx)) T
