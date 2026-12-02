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
def Result : Prop :=
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∀ H : SimpleGraph (Fin k), Nonempty (H ↪g G)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp k
  classical
  choose δ hδ c hc hG using hyp k
  haveI hfin : Finite (SimpleGraph (Fin k)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin k) => G.Adj)
      (fun a b h => SimpleGraph.ext h)
  letI : Fintype (SimpleGraph (Fin k)) := Fintype.ofFinite _
  obtain ⟨H₁, -, hH₁⟩ := Finset.exists_min_image Finset.univ δ ⟨⊥, Finset.mem_univ _⟩
  obtain ⟨H₂, -, hH₂⟩ := Finset.exists_min_image Finset.univ c ⟨⊥, Finset.mem_univ _⟩
  refine ⟨δ H₁, hδ H₁, c H₂, hc H₂, ?_⟩
  intro n G hsmall H
  by_contra hne
  have hfree : InducedFree H G := not_nonempty_iff.mp hne
  obtain ⟨s, hs, hcard⟩ := hG H n G hfree
  have h1 := hsmall s hs
  have key : c H₂ * (n : ℝ) ^ δ H₁ ≤ c H * (n : ℝ) ^ δ H := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [Real.zero_rpow (hδ H₁).ne', Real.zero_rpow (hδ H).ne']
    · have hn' : 1 ≤ n := hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
      have hp : (n : ℝ) ^ δ H₁ ≤ (n : ℝ) ^ δ H :=
        Real.rpow_le_rpow_of_exponent_le hn1 (hH₁ H (Finset.mem_univ _))
      have hnn : 0 ≤ (n : ℝ) ^ δ H₁ := Real.rpow_nonneg (Nat.cast_nonneg n) _
      exact mul_le_mul (hH₂ H (Finset.mem_univ _)) hp hnn (hc H).le
  linarith

theorem reverse : Result → Hypothesis := by
  intro hR k H
  obtain ⟨δ, hδ, c, hc, h⟩ := hR k
  refine ⟨δ, hδ, c, hc, ?_⟩
  intro n G hfree
  by_contra hno
  push_neg at hno
  have hemb := h n G (fun s hs => hno s hs) H
  haveI : IsEmpty (H ↪g G) := hfree
  exact IsEmpty.false hemb.some
