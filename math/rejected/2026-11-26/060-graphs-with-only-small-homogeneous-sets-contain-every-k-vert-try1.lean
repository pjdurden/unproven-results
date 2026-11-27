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
/-- Polynomial Ramsey graphs are universal: one exponent `δ` and constant `c`
for each `k` such that any graph on `n` vertices with all cliques and independent
sets smaller than `c * n ^ δ` contains every `k`-vertex graph as an induced subgraph. -/
def Result : Prop :=
  ∀ (k : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∀ H : SimpleGraph (Fin k), Nonempty (H ↪g G)

-- @@ Proof
theorem empty_homogeneous {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsHomogeneous G (∅ : Finset (Fin n)) := by
  left
  first
  | simp
  | simp [SimpleGraph.IsClique]
  | (rw [Finset.coe_empty]; exact SimpleGraph.isClique_empty)

theorem main : Hypothesis → Result := by
  intro hyp k
  have hk := hyp k
  choose δ hδ c hc hG using hk
  haveI : Finite (SimpleGraph (Fin k)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin k) => G.Adj)
      (fun G H h => SimpleGraph.ext h)
  haveI : Nonempty (SimpleGraph (Fin k)) := ⟨⊥⟩
  obtain ⟨H₀, hH₀⟩ := Finite.exists_min δ
  obtain ⟨H₁, hH₁⟩ := Finite.exists_min c
  refine ⟨δ H₀, hδ H₀, c H₁, hc H₁, ?_⟩
  intro n G hsmall H
  by_contra hne
  have hfree : InducedFree H G := not_nonempty_iff.mp hne
  obtain ⟨s, hs, hcard⟩ := hG H n G hfree
  have h1 := hsmall s hs
  have hn : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      subst h0
      have h2 := hsmall ∅ (empty_homogeneous G)
      simp [Real.zero_rpow (ne_of_gt (hδ H₀))] at h2
    · exact_mod_cast hpos
  have e1 : (n : ℝ) ^ (δ H₀) ≤ (n : ℝ) ^ (δ H) :=
    Real.rpow_le_rpow_of_exponent_le hn (hH₀ H)
  have e2 : c H₁ * (n : ℝ) ^ (δ H₀) ≤ c H * (n : ℝ) ^ (δ H) :=
    mul_le_mul (hH₁ H) e1 (Real.rpow_nonneg (Nat.cast_nonneg n) _) (le_of_lt (hc H))
  linarith [hcard, h1, e2]

theorem reverse : Result → Hypothesis := by
  intro hR k H
  obtain ⟨δ, hδ, c, hc, hU⟩ := hR k
  refine ⟨δ, hδ, c, hc, ?_⟩
  intro n G hfree
  by_contra hno
  push_neg at hno
  have hsmall : ∀ s : Finset (Fin n), IsHomogeneous G s →
      (s.card : ℝ) < c * (n : ℝ) ^ δ := by
    intro s hs
    exact hno s hs
  exact (hU n G hsmall H).elim fun e => (show IsEmpty (H ↪g G) from hfree).false e
