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
/-- For every finite graph `H` there are `ε > 0` and `C > 0` such that the vertices
of every `n`-vertex graph with no induced `H` can be covered by at most `C * n^(1-ε)`
sets, each a clique or an independent set (sublinear cochromatic number). -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ P : Finset (Finset (Fin n)), (∀ s ∈ P, IsHomogeneous G s) ∧
          (∀ v : Fin n, ∃ s ∈ P, v ∈ s) ∧ (P.card : ℝ) ≤ C * (n : ℝ) ^ (1 - ε)

-- @@ Proof
theorem transfer {k : ℕ} (H : SimpleGraph (Fin k)) (δ c : ℝ)
    (hEH : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ s : Finset (Fin n), IsHomogeneous G s ∧ c * (n : ℝ) ^ δ ≤ (s.card : ℝ))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hG : InducedFree H G) (U : Finset (Fin n)) :
    ∃ s ⊆ U, IsHomogeneous G s ∧ c * (U.card : ℝ) ^ δ ≤ (s.card : ℝ) := by
  let e : Fin U.card ≃ U := U.equivFin.symm
  let f : Fin U.card ↪ Fin n :=
    ⟨fun i => (e i : Fin n), fun i j h => e.injective (Subtype.ext h)⟩
  have hG' : InducedFree H (G.comap f) :=
    ⟨fun φ => hG.false (φ.trans (SimpleGraph.Embedding.comap f G))⟩
  obtain ⟨s', hs'H, hs'card⟩ := hEH U.card (G.comap f) hG'
  refine ⟨s'.map f, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (e i).2
  · rcases hs'H with h | h
    · left
      rw [SimpleGraph.isClique_iff] at h ⊢
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := fun h' => hxy (by rw [h'])
      exact h hi hj hij
    · right
      rw [SimpleGraph.isClique_iff] at h ⊢
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := fun h' => hxy (by rw [h'])
      have this := h hi hj hij
      rw [SimpleGraph.compl_adj] at this ⊢
      exact ⟨hxy, this.2⟩
  · rw [Finset.card_map]
    exact hs'card

theorem greedy {n : ℕ} (G : SimpleGraph (Fin n)) (δ c t : ℝ) (hc : 0 < c) (ht : 0 < t)
    (hδ : 0 ≤ δ)
    (hP : ∀ U : Finset (Fin n), ∃ s ⊆ U, IsHomogeneous G s ∧ c * (U.card : ℝ) ^ δ ≤ (s.card : ℝ)) :
    ∀ U : Finset (Fin n), ∃ F : Finset (Finset (Fin n)), (∀ s ∈ F, IsHomogeneous G s) ∧
      (∀ v ∈ U, ∃ s ∈ F, v ∈ s) ∧ (F.card : ℝ) ≤ (U.card : ℝ) / (c * t ^ δ) + t := by
  have key : ∀ m : ℕ, ∀ U : Finset (Fin n), U.card = m →
      ∃ F : Finset (Finset (Fin n)), (∀ s ∈ F, IsHomogeneous G s) ∧
        (∀ v ∈ U, ∃ s ∈ F, v ∈ s) ∧ (F.card : ℝ) ≤ (U.card : ℝ) / (c * t ^ δ) + t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro U hU
      have hct : 0 < c * t ^ δ := mul_pos hc (Real.rpow_pos_of_pos ht δ)
      by_cases hsmall : (U.card : ℝ) ≤ t
      · refine ⟨U.image (fun v => ({v} : Finset (Fin n))), ?_, ?_, ?_⟩
        · intro s hs
          rw [Finset.mem_image] at hs
          obtain ⟨v, -, rfl⟩ := hs
          left
          rw [Finset.coe_singleton]
          exact Set.pairwise_singleton _ _
        · intro v hv
          exact ⟨{v}, Finset.mem_image_of_mem _ hv, Finset.mem_singleton_self v⟩
        · have h1 : ((U.image (fun v => ({v} : Finset (Fin n)))).card : ℝ) ≤ U.card := by
            exact_mod_cast Finset.card_image_le
          have h2 : 0 ≤ (U.card : ℝ) / (c * t ^ δ) := div_nonneg (Nat.cast_nonneg _) hct.le
          linarith
      · push_neg at hsmall
        obtain ⟨s, hsU, hsH, hscard⟩ := hP U
        have hpow : t ^ δ ≤ (U.card : ℝ) ^ δ := Real.rpow_le_rpow ht.le hsmall.le hδ
        have hs_ge : c * t ^ δ ≤ (s.card : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hpow hc.le) hscard
        have hs_pos : 0 < s.card := by
          have : (0:ℝ) < s.card := lt_of_lt_of_le hct hs_ge
          exact_mod_cast this
        have hcard : (U \ s).card + s.card = U.card := Finset.card_sdiff_add_card_eq_card hsU
        have hlt : (U \ s).card < m := by omega
        obtain ⟨F, hFH, hFcov, hFcard⟩ := ih _ hlt (U \ s) rfl
        refine ⟨insert s F, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hsH
          · exact hFH x hx
        · intro v hv
          by_cases hvs : v ∈ s
          · exact ⟨s, Finset.mem_insert_self _ _, hvs⟩
          · obtain ⟨x, hx, hvx⟩ := hFcov v (Finset.mem_sdiff.mpr ⟨hv, hvs⟩)
            exact ⟨x, Finset.mem_insert_of_mem hx, hvx⟩
        · have h1 : ((insert s F).card : ℝ) ≤ F.card + 1 := by
            exact_mod_cast Finset.card_insert_le s F
          have h2 : ((U \ s).card : ℝ) + s.card = U.card := by exact_mod_cast hcard
          have e1 : ((U \ s).card : ℝ) / (c * t ^ δ)
              = (U.card : ℝ) / (c * t ^ δ) - (s.card : ℝ) / (c * t ^ δ) := by
            rw [← h2]; ring
          have e2 : 1 ≤ (s.card : ℝ) / (c * t ^ δ) := by
            rw [le_div_iff₀ hct]; linarith
          linarith
  intro U
  exact key _ U rfl

theorem main : Hypothesis → Result := by
  intro hyp k H
  obtain ⟨δ, hδ, c, hc, hEH⟩ := hyp k H
  have hδ1 : 0 < 1 + δ := by linarith
  have hne : 1 + δ ≠ 0 := hδ1.ne'
  refine ⟨δ / (1 + δ), div_pos hδ hδ1, 1 / c + 1,
    by have := one_div_pos.mpr hc; linarith, ?_⟩
  intro n G hG
  have hP := transfer H δ c hEH G hG
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, by simp, fun v => v.elim0, ?_⟩
    rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by have := one_div_pos.mpr hc; linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have htpos : 0 < (n:ℝ) ^ (1 / (1 + δ)) := Real.rpow_pos_of_pos hnR _
    obtain ⟨F, hFH, hFcov, hFcard⟩ :=
      greedy G δ c ((n:ℝ) ^ (1 / (1 + δ))) hc htpos hδ.le hP Finset.univ
    refine ⟨F, hFH, fun v => hFcov v (Finset.mem_univ v), ?_⟩
    simp only [Finset.card_univ, Fintype.card_fin] at hFcard
    have hexp : 1 - δ / (1 + δ) = 1 / (1 + δ) := by
      field_simp <;> ring
    rw [hexp]
    have htd : ((n:ℝ) ^ (1 / (1 + δ))) ^ δ = (n:ℝ) ^ (1 / (1 + δ) * δ) :=
      (Real.rpow_mul hnR.le _ _).symm
    have hsplit : (n:ℝ) = (n:ℝ) ^ (1 / (1 + δ)) * (n:ℝ) ^ (1 / (1 + δ) * δ) := by
      rw [← Real.rpow_add hnR]
      have : 1 / (1 + δ) + 1 / (1 + δ) * δ = 1 := by
        field_simp <;> ring
      rw [this, Real.rpow_one]
    have hq : (n:ℝ) / (c * ((n:ℝ) ^ (1 / (1 + δ))) ^ δ) = (n:ℝ) ^ (1 / (1 + δ)) / c := by
      rw [htd]
      have hpos : 0 < (n:ℝ) ^ (1 / (1 + δ) * δ) := Real.rpow_pos_of_pos hnR _
      rw [div_eq_div_iff (mul_pos hc hpos).ne' hc.ne']
      conv_lhs => rw [hsplit]
      ring
    rw [hq] at hFcard
    have : (n:ℝ) ^ (1 / (1 + δ)) / c + (n:ℝ) ^ (1 / (1 + δ))
        = (1 / c + 1) * (n:ℝ) ^ (1 / (1 + δ)) := by ring
    linarith
