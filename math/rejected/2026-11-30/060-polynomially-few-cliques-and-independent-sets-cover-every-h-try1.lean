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
/-- For every finite graph `H` there are `ε > 0` and `C > 0` such that every `H`-free
graph on `n` vertices has its vertex set covered by at most `C * n ^ (1 - ε)` sets,
each a clique or an independent set. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ P : Finset (Finset (Fin n)), (∀ s ∈ P, IsHomogeneous G s) ∧
          (∀ v : Fin n, ∃ s ∈ P, v ∈ s) ∧ (P.card : ℝ) ≤ C * (n : ℝ) ^ (1 - ε)

-- @@ Proof
lemma hom_map {m n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n) (s : Finset (Fin m))
    (h : IsHomogeneous (G.comap f) s) : IsHomogeneous G (s.map f) := by
  unfold IsHomogeneous at h ⊢
  rcases h with h | h
  · left
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun e => hxy (by rw [e])
    have := h ha hb hab
    simpa using this
  · right
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun e => hxy (by rw [e])
    have := h ha hb hab
    rw [SimpleGraph.compl_adj] at this ⊢
    exact ⟨hxy, by simpa using this.2⟩

lemma restrict {k n : ℕ} (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    (hG : InducedFree H G) (δ c : ℝ)
    (hEH : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)), InducedFree H G' →
      ∃ s : Finset (Fin m), IsHomogeneous G' s ∧ c * (m : ℝ) ^ δ ≤ (s.card : ℝ))
    (S : Finset (Fin n)) :
    ∃ s ⊆ S, IsHomogeneous G s ∧ c * (S.card : ℝ) ^ δ ≤ (s.card : ℝ) := by
  let f : Fin S.card ↪ Fin n :=
    ⟨fun i => (S.equivFin.symm i : Fin n),
     fun a b hab => S.equivFin.symm.injective (Subtype.ext hab)⟩
  have hG' : IsEmpty (H ↪g G) := hG
  have hfree : InducedFree H (G.comap f) := by
    show IsEmpty (H ↪g G.comap f)
    exact ⟨fun φ => by
      haveI := hG'
      exact IsEmpty.false (φ.trans (SimpleGraph.Embedding.comap f G))⟩
  obtain ⟨s', hs', hsz⟩ := hEH S.card (G.comap f) hfree
  refine ⟨s'.map f, ?_, hom_map G f s' hs', by rw [Finset.card_map]; exact hsz⟩
  intro v hv
  rw [Finset.mem_map] at hv
  obtain ⟨i, _, rfl⟩ := hv
  exact (S.equivFin.symm i).2

lemma key (m t x δ c : ℝ) (hm : 0 < m) (hx : 0 ≤ x) (ht : 0 ≤ t) (hxt : x + t = m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c) (hsize : c * m ^ δ ≤ t) :
    x ^ (1 - δ) + c * (1 - δ) ≤ m ^ (1 - δ) := by
  have hx' : x = m - t := by linarith
  subst hx'
  have hM : 0 < m ^ δ := Real.rpow_pos_of_pos hm δ
  have hY : m ^ (1 - δ) * m ^ δ = m := by
    rw [← Real.rpow_add hm]; simp
  have hAM := Real.geom_mean_le_arith_mean2_weighted (by linarith : (0:ℝ) ≤ 1 - δ)
    hδ0.le hx hm.le (by ring : (1 - δ) + δ = 1)
  have h2 : ((m - t) ^ (1 - δ) + c * (1 - δ)) * m ^ δ ≤ m ^ (1 - δ) * m ^ δ := by
    rw [hY]
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ1.le) (sub_nonneg.mpr hsize)]
  exact le_of_mul_le_mul_right h2 hM

lemma cover_aux {n : ℕ} (G : SimpleGraph (Fin n)) (δ c : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : 0 < c)
    (hEH : ∀ S : Finset (Fin n), ∃ s ⊆ S, IsHomogeneous G s ∧
      c * (S.card : ℝ) ^ δ ≤ (s.card : ℝ)) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m → ∃ P : Finset (Finset (Fin n)),
      (∀ s ∈ P, IsHomogeneous G s) ∧ (∀ v ∈ S, ∃ s ∈ P, v ∈ s) ∧
      (P.card : ℝ) * (c * (1 - δ)) ≤ (S.card : ℝ) ^ (1 - δ) := by
  have hempty : ∀ S : Finset (Fin n), S.card = 0 → ∃ P : Finset (Finset (Fin n)),
      (∀ s ∈ P, IsHomogeneous G s) ∧ (∀ v ∈ S, ∃ s ∈ P, v ∈ s) ∧
      (P.card : ℝ) * (c * (1 - δ)) ≤ (S.card : ℝ) ^ (1 - δ) := by
    intro S h0
    obtain rfl := Finset.card_eq_zero.mp h0
    refine ⟨∅, by simp, by simp, ?_⟩
    have h1 : ((∅ : Finset (Finset (Fin n))).card : ℝ) = 0 := by simp
    rw [h1, zero_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  intro m
  induction m with
  | zero =>
    intro S hS
    exact hempty S (Nat.le_zero.mp hS)
  | succ m ih =>
    intro S hS
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · exact hempty S h0
    · obtain ⟨s, hsS, hhom, hsize⟩ := hEH S
      have hmR : (0:ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
      have hspos : 0 < s.card := by
        have : (0:ℝ) < (s.card : ℝ) :=
          lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hmR δ)) hsize
        exact_mod_cast this
      have hT : (S \ s).card + s.card = S.card := Finset.card_sdiff_add_card_eq_card hsS
      obtain ⟨P', hP1, hP2, hP3⟩ := ih (S \ s) (by omega)
      refine ⟨insert s P', ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hhom
        · exact hP1 t ht
      · intro v hv
        by_cases hvs : v ∈ s
        · exact ⟨s, Finset.mem_insert_self _ _, hvs⟩
        · obtain ⟨t, ht, hvt⟩ := hP2 v (Finset.mem_sdiff.mpr ⟨hv, hvs⟩)
          exact ⟨t, Finset.mem_insert_of_mem ht, hvt⟩
      · have hk := key (S.card : ℝ) (s.card : ℝ) ((S \ s).card : ℝ) δ c hmR
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hT) hδ0 hδ1 hc hsize
        have h1 : ((insert s P').card : ℝ) ≤ (P'.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le s P'
        have hcd : 0 ≤ c * (1 - δ) := (mul_pos hc (by linarith)).le
        nlinarith [mul_le_mul_of_nonneg_right h1 hcd]

theorem main : Hypothesis → Result := by
  intro hyp k H
  obtain ⟨δ, hδ, c, hc, h⟩ := hyp k H
  obtain ⟨d, hd0, hd1, hdle⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ δ :=
    ⟨min δ (1/2), lt_min hδ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      min_le_left _ _⟩
  have h' : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)), InducedFree H G' →
      ∃ s : Finset (Fin m), IsHomogeneous G' s ∧ c * (m : ℝ) ^ d ≤ (s.card : ℝ) := by
    intro m G' hG'
    obtain ⟨s, hs, hsz⟩ := h m G' hG'
    refine ⟨s, hs, le_trans ?_ hsz⟩
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [Real.zero_rpow hd0.ne', Real.zero_rpow hδ.ne']
    · exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hpos) hdle
  have hcd : 0 < c * (1 - d) := mul_pos hc (by linarith)
  refine ⟨d, hd0, 1 / (c * (1 - d)), div_pos one_pos hcd, ?_⟩
  intro n G hG
  obtain ⟨P, hP1, hP2, hP3⟩ := cover_aux G d c hd0 hd1 hc (restrict H G hG d c h') n
    Finset.univ (by simp)
  refine ⟨P, hP1, fun v => hP2 v (Finset.mem_univ v), ?_⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hP3
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcd]
  exact hP3

theorem reverse : Result → Hypothesis := by
  intro hR k H
  obtain ⟨ε, hε, C, hC, h⟩ := hR k H
  refine ⟨ε, hε, 1 / C, by positivity, ?_⟩
  intro n G hG
  obtain ⟨P, hP1, hP2, hP3⟩ := h n G hG
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    refine ⟨∅, Or.inl (by simp), ?_⟩
    simp [Real.zero_rpow hε.ne']
  · have hne : P.Nonempty := by
      obtain ⟨s, hs, _⟩ := hP2 ⟨0, hpos⟩
      exact ⟨s, hs⟩
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image P Finset.card hne
    refine ⟨s, hP1 s hs, ?_⟩
    have hcover : (Finset.univ : Finset (Fin n)) ⊆ P.biUnion id := by
      intro v _
      obtain ⟨t, ht, hvt⟩ := hP2 v
      exact Finset.mem_biUnion.mpr ⟨t, ht, hvt⟩
    have h1 : n ≤ P.card * s.card := by
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ (P.biUnion id).card := Finset.card_le_card hcover
        _ ≤ ∑ t ∈ P, (id t).card := Finset.card_biUnion_le
        _ ≤ ∑ t ∈ P, s.card := Finset.sum_le_sum (fun t ht => hmax t ht)
        _ = P.card * s.card := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (n : ℝ) ≤ (P.card : ℝ) * (s.card : ℝ) := by exact_mod_cast h1
    have hn : (0:ℝ) < (n : ℝ) := by exact_mod_cast hpos
    have hA : 0 < (n : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hn _
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn]; simp
    have h3 : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 - ε) * (C * (s.card : ℝ)) := by
      rw [← hsplit]
      calc (n : ℝ) ≤ (P.card : ℝ) * (s.card : ℝ) := h2
        _ ≤ C * (n : ℝ) ^ (1 - ε) * (s.card : ℝ) :=
          mul_le_mul_of_nonneg_right hP3 (Nat.cast_nonneg _)
        _ = (n : ℝ) ^ (1 - ε) * (C * (s.card : ℝ)) := by ring
    have h4 : (n : ℝ) ^ ε ≤ C * (s.card : ℝ) := le_of_mul_le_mul_left h3 hA
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC]
    linarith
