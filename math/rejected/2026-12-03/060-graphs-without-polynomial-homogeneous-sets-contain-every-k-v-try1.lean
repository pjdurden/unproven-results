-- @@ Hyp
/-- `G` contains no induced copy of `H`: there is no embedding of `H` into `G`
that keeps both adjacency and non-adjacency (`↪g` is a relation embedding). -/
def InducedFree {α β : Type*} (H : SimpleGraph α) (G : SimpleGraph β) : Prop :=
  IsEmpty (H ↪g G)

/-- `s` is a homogeneous set in `G`: either a clique or an independent set. -/
def IsHomogeneous {β : Type*} (G : SimpleGraph β) (s : Finset β) : Prop :=
  G.IsClique (s : Set β) ∨ Gᶜ.IsClique (s : Set β)

/-- The Erdős–Hajnal conjecture. For every finite graph `H` there are constants
`δ > 0` and `c > 0` such that every graph `G` on `n` vertices with no induced copy
of `H` has a clique or an independent set with at least `c * n ^ δ` vertices. -/
def Hypothesis : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ s : Finset (Fin n), IsHomogeneous G s ∧ c * (n : ℝ) ^ δ ≤ (s.card : ℝ)

-- @@ Stmt
/-- Every graph on `n` vertices whose cliques and independent sets all have fewer
than `c * n ^ δ` vertices contains every `k`-vertex graph as an induced subgraph. -/
def Result : Prop :=
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∀ H : SimpleGraph (Fin k), Nonempty (H ↪g G)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h k
  choose δ hδ c hc hG using h k
  haveI : Finite (SimpleGraph (Fin k)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin k) => G.Adj)
      (fun a b hab => SimpleGraph.ext hab)
  obtain ⟨H₁, hH₁⟩ := Finite.exists_min δ
  obtain ⟨H₂, hH₂⟩ := Finite.exists_min c
  refine ⟨δ H₁, hδ H₁, c H₂, hc H₂, ?_⟩
  intro n G hsmall H
  by_contra hne
  have hfree : InducedFree H G := not_nonempty_iff.mp hne
  obtain ⟨s, hs, hcard⟩ := hG H n G hfree
  have key : c H₂ * (n : ℝ) ^ δ H₁ ≤ c H * (n : ℝ) ^ δ H := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero]
      rw [Real.zero_rpow (hδ H₁).ne', Real.zero_rpow (hδ H).ne']
      simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
      have hp : (n : ℝ) ^ δ H₁ ≤ (n : ℝ) ^ δ H :=
        Real.rpow_le_rpow_of_exponent_le hn1 (hH₁ H)
      have hp0 : 0 ≤ (n : ℝ) ^ δ H₁ := Real.rpow_nonneg (by positivity) _
      exact mul_le_mul (hH₂ H) hp hp0 (hc H).le
  have hlt := hsmall s hs
  linarith

theorem reverse : Result → Hypothesis := by
  intro hR k H
  obtain ⟨δ, hδ, c, hc, hU⟩ := hR k
  refine ⟨δ, hδ, c, hc, ?_⟩
  intro n G hfree
  by_contra hne
  push_neg at hne
  exact (not_nonempty_iff.mpr hfree) (hU n G hne H)
