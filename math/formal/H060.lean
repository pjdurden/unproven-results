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