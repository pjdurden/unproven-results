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
/-- Polynomial Ramsey graphs are almost tiled by induced copies of any fixed graph:
for each `H` on `k ≥ 1` vertices there is `δ > 0` such that for every `η > 0` some
`c > 0` works: every `n`-vertex graph whose homogeneous sets all have fewer than
`c * n ^ δ` vertices has a family of pairwise vertex-disjoint induced copies of `H`
covering at least `(1 - η) * n` vertices. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), 0 < k →
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∃ P : Finset (H ↪g G),
          (P : Set (H ↪g G)).PairwiseDisjoint (fun e => Set.range ⇑e) ∧
          (1 - η) * (n : ℝ) ≤ (k : ℝ) * (P.card : ℝ)

-- @@ Proof
theorem greedy {n k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (θ : ℝ)
    (hfind : ∀ U : Finset (Fin n), θ ≤ (U.card : ℝ) → ∃ e : H ↪g G, ∀ x, e x ∈ U) :
    ∀ m : ℕ, ∀ U : Finset (Fin n), U.card ≤ m → ∃ P : Finset (H ↪g G),
      (P : Set (H ↪g G)).PairwiseDisjoint (fun e => Set.range ⇑e) ∧
      (∀ e ∈ P, ∀ x, e x ∈ U) ∧ (U.card : ℝ) < θ + (k : ℝ) * (P.card : ℝ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    by_cases hθ : (U.card : ℝ) < θ
    · exact ⟨∅, by simp, by simp, by simpa using hθ⟩
    · obtain ⟨e, he⟩ := hfind U (not_lt.mp hθ)
      have := he ⟨0, hk⟩
      simp [hU0] at this
  | succ m ih =>
    intro U hU
    by_cases hθ : (U.card : ℝ) < θ
    · exact ⟨∅, by simp, by simp, by simpa using hθ⟩
    · obtain ⟨e, he⟩ := hfind U (not_lt.mp hθ)
      obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = Finset.univ.image e := ⟨_, rfl⟩
      have hmemR : ∀ x, e x ∈ R := fun x => by
        rw [hR]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hRU : R ⊆ U := by
        intro y hy
        rw [hR, Finset.mem_image] at hy
        obtain ⟨x, -, rfl⟩ := hy
        exact he x
      have hRcard : R.card = k := by
        rw [hR, Finset.card_image_of_injective _ e.injective]
        simp
      have hsum : (U \ R).card + k = U.card := by
        rw [← hRcard]; exact Finset.card_sdiff_add_card_eq_card hRU
      obtain ⟨P, hPd, hPU, hPc⟩ := ih (U \ R) (by omega)
      have heP : e ∉ P := by
        intro h
        have := hPU e h ⟨0, hk⟩
        rw [Finset.mem_sdiff] at this
        exact this.2 (hmemR _)
      refine ⟨insert e P, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hPd.insert fun j hj _ => ?_
        show Disjoint (Set.range ⇑e) (Set.range ⇑j)
        rw [Set.disjoint_left]
        rintro y ⟨x, rfl⟩ ⟨x', hx'⟩
        have := hPU j hj x'
        rw [hx', Finset.mem_sdiff] at this
        exact this.2 (hmemR x)
      · intro e' he' x
        rw [Finset.mem_insert] at he'
        rcases he' with rfl | he'
        · exact he x
        · exact (Finset.mem_sdiff.mp (hPU e' he' x)).1
      · rw [Finset.card_insert_eq_ite, if_neg heP]
        push_cast
        have hc : (U.card : ℝ) = ((U \ R).card : ℝ) + k := by exact_mod_cast hsum.symm
        rw [hc, mul_add, mul_one]
        linarith

theorem find_copy {k : ℕ} {H : SimpleGraph (Fin k)} {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hEH : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ s : Finset (Fin n), IsHomogeneous G s ∧ c₀ * (n : ℝ) ^ δ ≤ (s.card : ℝ))
    {n : ℕ} (G : SimpleGraph (Fin n)) (η : ℝ) (hη : 0 < η)
    (hG : ∀ s : Finset (Fin n), IsHomogeneous G s →
        (s.card : ℝ) < c₀ * η ^ δ * (n : ℝ) ^ δ)
    (U : Finset (Fin n)) (hU : η * (n : ℝ) ≤ (U.card : ℝ)) :
    ∃ e : H ↪g G, ∀ x, e x ∈ U := by
  classical
  let f : Fin U.card ↪ Fin n :=
    U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have hfU : ∀ i, f i ∈ U := fun i => (U.equivFin.symm i).2
  by_cases hfree : InducedFree H (G.comap f)
  · exfalso
    obtain ⟨s, hs, hcard⟩ := hEH U.card (G.comap f) hfree
    have hhom : IsHomogeneous G (s.map f) := by
      rcases hs with hs | hs
      · left
        intro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (fun h => hxy (by rw [h]))
      · right
        intro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        have h := hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
          (fun h => hxy (by rw [h]))
        rw [SimpleGraph.compl_adj] at h
        rw [SimpleGraph.compl_adj]
        exact ⟨hxy, h.2⟩
    have h1 := hG (s.map f) hhom
    rw [Finset.card_map] at h1
    have h2 : (η * (n : ℝ)) ^ δ ≤ ((U.card : ℕ) : ℝ) ^ δ :=
      Real.rpow_le_rpow (mul_nonneg hη.le (Nat.cast_nonneg _)) hU hδ.le
    rw [Real.mul_rpow hη.le (Nat.cast_nonneg _)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hc₀.le
    rw [← mul_assoc] at h3
    linarith
  · have hne : Nonempty (H ↪g G.comap f) := not_isEmpty_iff.mp hfree
    obtain ⟨φ⟩ := hne
    refine ⟨{ toEmbedding := φ.toEmbedding.trans f,
              map_rel_iff' := fun {a b} => φ.map_rel_iff }, fun x => hfU (φ x)⟩

theorem main : Hypothesis → Result := by
  intro hyp k H hk
  obtain ⟨δ, hδ, c₀, hc₀, hEH⟩ := hyp k H
  refine ⟨δ, hδ, fun η hη => ⟨c₀ * η ^ δ, mul_pos hc₀ (Real.rpow_pos_of_pos hη δ),
    fun n G hG => ?_⟩⟩
  obtain ⟨P, hPd, -, hPc⟩ :=
    greedy hk (η * n) (find_copy hδ hc₀ hEH G η hη hG) n Finset.univ (by simp)
  refine ⟨P, hPd, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin] at hPc
  rw [sub_mul, one_mul]
  linarith
