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
/-- Every graph with no induced copy of `H` has its vertices covered by
`O(n^(1-ε))` sets, each a clique or an independent set. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
          (∀ t ∈ F, IsHomogeneous G t) ∧ ∀ v : Fin n, ∃ t ∈ F, v ∈ t

-- @@ Proof
theorem inducedFree_comap {k : ℕ} {V W : Type*} {H : SimpleGraph (Fin k)}
    {G : SimpleGraph W} (f : V ↪ W) (hG : InducedFree H G) :
    InducedFree H (G.comap f) := by
  have hG2 : IsEmpty (H ↪g G) := hG
  show IsEmpty (H ↪g G.comap f)
  refine ⟨fun g => ?_⟩
  first
    | exact @IsEmpty.false _ hG2 ((SimpleGraph.Embedding.comap f G).comp g)
    | exact @IsEmpty.false _ hG2 ⟨g.toEmbedding.trans f, RelEmbedding.map_rel_iff g⟩

theorem homog_map {V W : Type*} (G : SimpleGraph W) (f : V ↪ W) (s : Finset V)
    (hs : IsHomogeneous (G.comap f) s) : IsHomogeneous G (s.map f) := by
  unfold IsHomogeneous at hs ⊢
  rcases hs with h | h
  · left
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    have hab : a ≠ b := fun hab => hxy (by rw [hab])
    exact h (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hab
  · right
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    have hab : a ≠ b := fun hab => hxy (by rw [hab])
    have hadj := h (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hab
    rw [SimpleGraph.compl_adj] at hadj
    rw [SimpleGraph.compl_adj]
    exact ⟨hxy, hadj.2⟩

theorem transfer {k n : ℕ} {V : Type*} {H : SimpleGraph (Fin k)} {G : SimpleGraph V}
    (e : V ≃ Fin n) (hG : InducedFree H G) {X : ℝ}
    (hfin : ∀ G' : SimpleGraph (Fin n), InducedFree H G' →
      ∃ s : Finset (Fin n), IsHomogeneous G' s ∧ X ≤ (s.card : ℝ)) :
    ∃ s : Finset V, IsHomogeneous G s ∧ X ≤ (s.card : ℝ) := by
  obtain ⟨s, hs, hX⟩ := hfin _ (inducedFree_comap e.symm.toEmbedding hG)
  refine ⟨s.map e.symm.toEmbedding, homog_map G _ s hs, ?_⟩
  rw [Finset.card_map]
  exact hX

theorem subset_version {k : ℕ} {H : SimpleGraph (Fin k)} {c δ : ℝ}
    (hfin : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)), InducedFree H G' →
      ∃ s : Finset (Fin m), IsHomogeneous G' s ∧ c * (m : ℝ) ^ δ ≤ (s.card : ℝ))
    {V : Type*} (G : SimpleGraph V) (hG : InducedFree H G) (S : Finset V) :
    ∃ s : Finset V, s ⊆ S ∧ IsHomogeneous G s ∧ c * (S.card : ℝ) ^ δ ≤ (s.card : ℝ) := by
  have h1 : InducedFree H (G.comap (Function.Embedding.subtype (· ∈ S))) :=
    inducedFree_comap _ hG
  have key : ∃ t : Finset {x // x ∈ S},
      IsHomogeneous (G.comap (Function.Embedding.subtype (· ∈ S))) t ∧
        c * (S.card : ℝ) ^ δ ≤ (t.card : ℝ) := by
    first
      | exact transfer S.equivFin h1 (hfin S.card)
      | exact transfer (Fintype.equivFinOfCardEq (Fintype.card_coe S)) h1 (hfin S.card)
  obtain ⟨t, ht, htc⟩ := key
  refine ⟨t.map (Function.Embedding.subtype (· ∈ S)), ?_, homog_map G _ t ht, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hx
    exact a.2
  · rw [Finset.card_map]
    exact htc

theorem key_ineq {a b c δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hm : 0 < a + b) (hcb : c * (a + b) ^ δ ≤ b) :
    a ^ (1 - δ) + c * (1 - δ) ≤ (a + b) ^ (1 - δ) := by
  have hX : 0 < (a + b) ^ δ := by
    first
      | exact Real.rpow_pos_of_pos hm δ
      | positivity
  have amgm : a ^ (1 - δ) * (a + b) ^ δ ≤ (1 - δ) * a + δ * (a + b) :=
    Real.geom_mean_le_arith_mean2_weighted (by linarith) (le_of_lt hδ0) ha (le_of_lt hm)
      (by ring)
  have hsplit : (a + b) ^ (1 - δ) * (a + b) ^ δ = a + b := by
    rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
  have h3 : (1 - δ) * (c * (a + b) ^ δ) ≤ (1 - δ) * b :=
    mul_le_mul_of_nonneg_left hcb (by linarith)
  have h2 : (a ^ (1 - δ) + c * (1 - δ)) * (a + b) ^ δ ≤
      (a + b) ^ (1 - δ) * (a + b) ^ δ := by
    rw [hsplit]
    nlinarith [amgm, h3]
  exact le_of_mul_le_mul_right h2 hX

theorem empty_cover {V : Type*} (G : SimpleGraph V) {c δ : ℝ} {S : Finset V}
    (h0 : S.card = 0) :
    ∃ F : Finset (Finset V), (F.card : ℝ) * (c * (1 - δ)) ≤ (S.card : ℝ) ^ (1 - δ) ∧
      (∀ t ∈ F, IsHomogeneous G t) ∧ ∀ v ∈ S, ∃ t ∈ F, v ∈ t := by
  have hS : S = ∅ := Finset.card_eq_zero.1 h0
  subst hS
  refine ⟨∅, ?_, ?_, ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  · intro t ht
    simp at ht
  · intro v hv
    simp at hv

theorem greedy_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hP : ∀ S : Finset V, ∃ s : Finset V, s ⊆ S ∧ IsHomogeneous G s ∧
      c * (S.card : ℝ) ^ δ ≤ (s.card : ℝ)) :
    ∀ N : ℕ, ∀ S : Finset V, S.card ≤ N → ∃ F : Finset (Finset V),
      (F.card : ℝ) * (c * (1 - δ)) ≤ (S.card : ℝ) ^ (1 - δ) ∧
      (∀ t ∈ F, IsHomogeneous G t) ∧ ∀ v ∈ S, ∃ t ∈ F, v ∈ t := by
  intro N
  induction N with
  | zero =>
    intro S hS
    exact empty_cover G (by omega)
  | succ N ih =>
    intro S hS
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · exact empty_cover G h0
    · obtain ⟨s, hsS, hs, hcs⟩ := hP S
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
      have hspos : (0 : ℝ) < (s.card : ℝ) :=
        lt_of_lt_of_le (mul_pos hc (by
          first
            | exact Real.rpow_pos_of_pos hSpos δ
            | positivity)) hcs
      have hsn : 0 < s.card := by exact_mod_cast hspos
      have hsum : (S \ s).card + s.card = S.card := by
        first
          | exact Finset.card_sdiff_add_card_eq_card hsS
          | (rw [Finset.card_sdiff hsS]; have := Finset.card_le_card hsS; omega)
          | (rw [Finset.card_sdiff_of_subset hsS]; have := Finset.card_le_card hsS; omega)
      obtain ⟨F, hF1, hF2, hF3⟩ := ih (S \ s) (by omega)
      refine ⟨insert s F, ?_, ?_, ?_⟩
      · have hcard : ((insert s F).card : ℝ) ≤ (F.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le s F
        have hcast : ((S \ s).card : ℝ) + (s.card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast hsum
        have hkey := key_ineq (a := ((S \ s).card : ℝ)) (b := (s.card : ℝ))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc hδ0 hδ1
          (by rw [hcast]; exact hSpos) (by rw [hcast]; exact hcs)
        rw [hcast] at hkey
        have hK : 0 ≤ c * (1 - δ) := mul_nonneg hc.le (by linarith)
        calc ((insert s F).card : ℝ) * (c * (1 - δ))
            ≤ ((F.card : ℝ) + 1) * (c * (1 - δ)) :=
              mul_le_mul_of_nonneg_right hcard hK
          _ = (F.card : ℝ) * (c * (1 - δ)) + c * (1 - δ) := by ring
          _ ≤ ((S \ s).card : ℝ) ^ (1 - δ) + c * (1 - δ) := by linarith
          _ ≤ (S.card : ℝ) ^ (1 - δ) := hkey
      · intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact hs
        · exact hF2 t ht'
      · intro v hv
        by_cases hvs : v ∈ s
        · exact ⟨s, Finset.mem_insert_self s F, hvs⟩
        · obtain ⟨t, ht, hvt⟩ := hF3 v (Finset.mem_sdiff.2 ⟨hv, hvs⟩)
          exact ⟨t, Finset.mem_insert_of_mem ht, hvt⟩

theorem main : Hypothesis → Result := by
  intro hyp k H
  obtain ⟨δ, hδ, c, hc, h⟩ := hyp k H
  have hδ'0 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ'1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right δ (1 / 2)) (by norm_num)
  have h' : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)), InducedFree H G' →
      ∃ s : Finset (Fin m), IsHomogeneous G' s ∧
        c * (m : ℝ) ^ (min δ (1 / 2)) ≤ (s.card : ℝ) := by
    intro m G' hG'
    obtain ⟨s, hs, hsc⟩ := h m G' hG'
    refine ⟨s, hs, le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hsc⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [Nat.cast_zero]
      exact le_of_eq (by rw [Real.zero_rpow hδ'0.ne', Real.zero_rpow hδ.ne'])
    · have h1m : (1 : ℕ) ≤ m := hm
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1m) (min_le_left _ _)
  have hpos : 0 < 1 - min δ (1 / 2) := by linarith
  have hK : 0 < c * (1 - min δ (1 / 2)) := mul_pos hc hpos
  refine ⟨min δ (1 / 2), hδ'0, hδ'1, 1 / (c * (1 - min δ (1 / 2))), one_div_pos.2 hK, ?_⟩
  intro n G hG
  have hP := fun S => subset_version h' G hG S
  obtain ⟨F, hF1, hF2, hF3⟩ := greedy_cover G hc hδ'0 hδ'1 hP n Finset.univ (by simp)
  refine ⟨F, ?_, hF2, fun v => hF3 v (Finset.mem_univ v)⟩
  rw [Finset.card_univ, Fintype.card_fin] at hF1
  first
    | (rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK]; exact hF1)
    | (rw [div_mul_eq_mul_div, one_mul, le_div_iff hK]; exact hF1)
