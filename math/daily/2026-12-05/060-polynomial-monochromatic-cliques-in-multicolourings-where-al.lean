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
/-- Multicolour polynomial Ramsey: colour classes `G 0, …, G r` cover all pairs of
`Fin n`, and each of the first `r` classes omits a fixed induced subgraph `H i`;
then some class has a clique of size at least `c * n ^ δ`. -/
def Result : Prop :=
  ∀ (k : ℕ → ℕ) (H : ∀ i, SimpleGraph (Fin (k i))) (r : ℕ),
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : ℕ → SimpleGraph (Fin n)),
        (∀ u v : Fin n, u ≠ v → ∃ i ≤ r, (G i).Adj u v) →
        (∀ i < r, InducedFree (H i) (G i)) →
        ∃ i ≤ r, ∃ s : Finset (Fin n),
          (G i).IsClique (s : Set (Fin n)) ∧ c * (n : ℝ) ^ δ ≤ (s.card : ℝ)

-- @@ Proof
lemma rpow_mono_nat (x : ℕ) {e e' : ℝ} (he : 0 < e) (hle : e ≤ e') :
    (x : ℝ) ^ e ≤ (x : ℝ) ^ e' := by
  rcases x with _ | m
  · simp [Real.zero_rpow he.ne', Real.zero_rpow (he.trans_le hle).ne']
  · apply Real.rpow_le_rpow_of_exponent_le _ hle
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    linarith

lemma hom_in_subset (hyp : Hypothesis) {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G → ∀ s : Finset (Fin n),
        ∃ t ⊆ s, IsHomogeneous G t ∧ c * (s.card : ℝ) ^ δ ≤ (t.card : ℝ) := by
  obtain ⟨δ, hδ, c, hc, h⟩ := hyp k H
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, c, hc, ?_⟩
  intro n G hG s
  let f : Fin s.card ↪ Fin n :=
    ⟨fun i => ((s.equivFin.symm i : s) : Fin n),
      fun a b hab => s.equivFin.symm.injective (Subtype.ext hab)⟩
  let emb : G.comap f ↪g G :=
    { toEmbedding := f, map_rel_iff' := by intro a b; exact Iff.rfl }
  unfold InducedFree at hG
  obtain ⟨hG⟩ := hG
  have hG' : InducedFree H (G.comap f) := by
    unfold InducedFree
    exact ⟨fun φ => hG (φ.trans emb)⟩
  obtain ⟨t', ht', hcard⟩ := h s.card (G.comap f) hG'
  refine ⟨t'.map f, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (s.equivFin.symm i).2
  · unfold IsHomogeneous at ht' ⊢
    rcases ht' with hcl | hcl
    · left
      intro a ha b hb hab
      rw [Finset.coe_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      exact hcl hx hy hxy
    · right
      intro a ha b hb hab
      rw [Finset.coe_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have h2 := hcl hx hy hxy
      rw [SimpleGraph.compl_adj] at h2 ⊢
      exact ⟨hab, h2.2⟩
  · rw [Finset.card_map]
    calc c * (s.card : ℝ) ^ min δ 1 ≤ c * (s.card : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left
            (rpow_mono_nat _ (lt_min hδ one_pos) (min_le_left _ _)) hc.le
      _ ≤ _ := hcard

lemma multi (hyp : Hypothesis) : ∀ (r : ℕ) (k : ℕ → ℕ) (H : ∀ i, SimpleGraph (Fin (k i))),
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (n : ℕ) (G : ℕ → SimpleGraph (Fin n)), (∀ i < r, InducedFree (H i) (G i)) →
        ∀ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∃ i ≤ r, (G i).Adj u v) →
          ∃ i ≤ r, ∃ t ⊆ s, (G i).IsClique (t : Set (Fin n)) ∧
            a * (s.card : ℝ) ^ e ≤ (t.card : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro k H
    refine ⟨1, one_pos, le_rfl, 1, one_pos, ?_⟩
    intro n G _ s hs
    refine ⟨0, le_rfl, s, Finset.Subset.refl s, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨i, hi, hadj⟩ := hs u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv) huv
      have hi0 : i = 0 := by omega
      subst hi0
      exact hadj
    · simp [Real.rpow_one]
  | succ r ih =>
    intro k H
    obtain ⟨e', he', he'1, a', ha', h'⟩ := ih (fun i => k (i + 1)) (fun i => H (i + 1))
    obtain ⟨δ, hδ, hδ1, c, hc, hstep⟩ := hom_in_subset hyp (H 0)
    have hepos : 0 < δ * e' := mul_pos hδ he'
    have hele : δ * e' ≤ δ := by
      calc δ * e' ≤ δ * 1 := mul_le_mul_of_nonneg_left he'1 hδ.le
        _ = δ := mul_one δ
    have hapos : 0 < min c (a' * c ^ e') :=
      lt_min hc (mul_pos ha' (Real.rpow_pos_of_pos hc _))
    refine ⟨δ * e', hepos, hele.trans hδ1, min c (a' * c ^ e'), hapos, ?_⟩
    intro n G hfree s hs
    obtain ⟨t, hts, hhom, hcard⟩ := hstep n (G 0) (hfree 0 (by omega)) s
    have hx0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
    unfold IsHomogeneous at hhom
    rcases hhom with hcl | hcl
    · refine ⟨0, by omega, t, hts, hcl, ?_⟩
      calc min c (a' * c ^ e') * (s.card : ℝ) ^ (δ * e')
          ≤ c * (s.card : ℝ) ^ δ :=
            mul_le_mul (min_le_left _ _) (rpow_mono_nat _ hepos hele)
              (Real.rpow_nonneg hx0 _) hc.le
        _ ≤ _ := hcard
    · have hfree' : ∀ i < r, InducedFree ((fun i => H (i + 1)) i) ((fun i => G (i + 1)) i) := by
        intro i hi
        exact hfree (i + 1) (by omega)
      have hcov : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → ∃ i ≤ r, ((fun i => G (i + 1)) i).Adj u v := by
        intro u hu v hv huv
        obtain ⟨i, hi, hadj⟩ := hs u (hts hu) v (hts hv) huv
        rcases i with _ | j
        · exfalso
          have h2 := hcl hu hv huv
          rw [SimpleGraph.compl_adj] at h2
          exact h2.2 hadj
        · exact ⟨j, by omega, hadj⟩
      obtain ⟨j, hj, t2, ht2, hcl2, hcard2⟩ := h' n (fun i => G (i + 1)) hfree' t hcov
      refine ⟨j + 1, by omega, t2, ht2.trans hts, hcl2, ?_⟩
      have hcx : 0 ≤ c * (s.card : ℝ) ^ δ := mul_nonneg hc.le (Real.rpow_nonneg hx0 _)
      calc min c (a' * c ^ e') * (s.card : ℝ) ^ (δ * e')
          ≤ (a' * c ^ e') * (s.card : ℝ) ^ (δ * e') :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx0 _)
        _ = a' * (c * (s.card : ℝ) ^ δ) ^ e' := by
            rw [Real.mul_rpow hc.le (Real.rpow_nonneg hx0 _), ← Real.rpow_mul hx0]
            ring
        _ ≤ a' * (t.card : ℝ) ^ e' :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hcx hcard he'.le) ha'.le
        _ ≤ _ := hcard2

theorem main : Hypothesis → Result := by
  intro hyp k H r
  obtain ⟨e, he, -, a, ha, h⟩ := multi hyp r k H
  refine ⟨e, he, a, ha, ?_⟩
  intro n G hcov hfree
  obtain ⟨i, hi, t, -, hcl, hcard⟩ :=
    h n G hfree Finset.univ (fun u _ v _ huv => hcov u v huv)
  refine ⟨i, hi, t, hcl, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

theorem reverse : Result → Hypothesis := by
  intro hres k H
  obtain ⟨δ, hδ, c, hc, h⟩ := hres (fun _ => k) (fun _ => H) 1
  refine ⟨δ, hδ, c, hc, ?_⟩
  intro n G hG
  have hcov : ∀ u v : Fin n, u ≠ v →
      ∃ i ≤ 1, ((fun i : ℕ => if i = 0 then G else Gᶜ) i).Adj u v := by
    intro u v huv
    by_cases hadj : G.Adj u v
    · exact ⟨0, by omega, by simpa using hadj⟩
    · exact ⟨1, le_rfl, by simp [SimpleGraph.compl_adj, huv, hadj]⟩
  have hfree : ∀ i < 1, InducedFree ((fun _ => H) i)
      ((fun i : ℕ => if i = 0 then G else Gᶜ) i) := by
    intro i hi
    have : i = 0 := by omega
    subst this
    simpa using hG
  obtain ⟨i, -, s, hcl, hcard⟩ := h n (fun i => if i = 0 then G else Gᶜ) hcov hfree
  refine ⟨s, ?_, hcard⟩
  unfold IsHomogeneous
  by_cases h0 : i = 0
  · left
    simpa [h0] using hcl
  · right
    simpa [h0] using hcl
