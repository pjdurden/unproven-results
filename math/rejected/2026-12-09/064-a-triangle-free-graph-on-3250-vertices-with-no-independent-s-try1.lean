-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A triangle-free graph on 3250 vertices all of whose independent sets have at most
400 vertices; equivalently the Ramsey number R(3,401) exceeds 3250. -/
def Result : Prop :=
  ∃ G : SimpleGraph (Fin 3250),
    (∀ x y z : Fin 3250, G.Adj x y → G.Adj y z → ¬ G.Adj x z) ∧
    (∀ s : Finset (Fin 3250), (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card ≤ 400)

-- @@ Proof
lemma girth_le_of_cycle {V : Type*} (G : SimpleGraph V) {a : V} (p : G.Walk a a)
    (hc : p.IsCycle) : G.girth ≤ p.length :=
  SimpleGraph.Walk.IsCycle.girth_le_length hc

lemma no_tri {V : Type*} (G : SimpleGraph V) (hg : G.girth = 5) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  have h1 : x ≠ y := hxy.ne
  have h2 : y ≠ z := hyz.ne
  have h3 : x ≠ z := hxz.ne
  have hc : (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyz
      (SimpleGraph.Walk.cons hxz.symm SimpleGraph.Walk.nil))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    simp [SimpleGraph.Walk.cons_isPath_iff, h1, h2, h3, Ne.symm h1, Ne.symm h3]
  have hl := girth_le_of_cycle G _ hc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  omega

lemma no_quad {V : Type*} (G : SimpleGraph V) (hg : G.girth = 5) {u v w₁ w₂ : V}
    (huv : u ≠ v) (hw : w₁ ≠ w₂) (h1 : G.Adj u w₁) (h2 : G.Adj w₁ v)
    (h3 : G.Adj u w₂) (h4 : G.Adj w₂ v) : False := by
  have a1 : u ≠ w₁ := h1.ne
  have a2 : w₁ ≠ v := h2.ne
  have a3 : u ≠ w₂ := h3.ne
  have a4 : w₂ ≠ v := h4.ne
  have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
      (SimpleGraph.Walk.cons h4.symm (SimpleGraph.Walk.cons h3.symm
        SimpleGraph.Walk.nil)))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    simp [SimpleGraph.Walk.cons_isPath_iff, huv, hw, a1, a2, a3,
      Ne.symm huv, Ne.symm a1, Ne.symm a3, Ne.symm a4]
  have hl := girth_le_of_cycle G _ hc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  omega

lemma offDiag_filter_eq {V : Type*} [DecidableEq V] (s : Finset V) (P : V → Prop)
    [DecidablePred P] :
    (s.filter P).offDiag = s.offDiag.filter (fun p => P p.1 ∧ P p.2) := by
  ext p
  simp only [Finset.mem_offDiag, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, a1⟩, ⟨h2, a2⟩, hne⟩
    exact ⟨⟨h1, h2, hne⟩, a1, a2⟩
  · rintro ⟨⟨h1, h2, hne⟩, a1, a2⟩
    exact ⟨⟨h1, a1⟩, ⟨h2, a2⟩, hne⟩

set_option maxRecDepth 10000 in
lemma indep_401 (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57)
    (hC4 : ∀ u v w₁ w₂ : Fin 3250, u ≠ v → w₁ ≠ w₂ → G.Adj u w₁ → G.Adj w₁ v →
      G.Adj u w₂ → G.Adj w₂ v → False)
    (s : Finset (Fin 3250)) (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y)
    (ha : s.card = 401) : False := by
  have hdeg : ∀ x : Fin 3250, (Finset.univ.filter (fun v => G.Adj v x)).card = 57 := by
    intro x
    have hx : Finset.univ.filter (fun v => G.Adj v x) = G.neighborFinset x := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hx, SimpleGraph.card_neighborFinset_eq_degree]
    first
    | exact hreg x
    | exact hreg.degree_eq x
  have hsum : ∑ v : Fin 3250, (s.filter (G.Adj v)).card = 57 * s.card := by
    calc ∑ v : Fin 3250, (s.filter (G.Adj v)).card
        = ∑ v : Fin 3250, ∑ x ∈ s, (if G.Adj v x then 1 else 0) :=
          Finset.sum_congr rfl (fun v _ => Finset.card_filter _ _)
      _ = ∑ x ∈ s, ∑ v : Fin 3250, (if G.Adj v x then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ s, (Finset.univ.filter (fun v => G.Adj v x)).card :=
          Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
      _ = ∑ x ∈ s, 57 := Finset.sum_congr rfl (fun x _ => hdeg x)
      _ = 57 * s.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hzero : ∑ v ∈ s, (s.filter (G.Adj v)).card = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    exact hs v hv x hx
  have hcomp : ∑ v ∈ sᶜ, (s.filter (G.Adj v)).card = 57 * s.card := by
    have h : ∑ v ∈ s, (s.filter (G.Adj v)).card + ∑ v ∈ sᶜ, (s.filter (G.Adj v)).card
        = ∑ v, (s.filter (G.Adj v)).card := Finset.sum_add_sum_compl s _
    rw [hzero, hsum, zero_add] at h
    exact h
  have hoff : ∀ v : Fin 3250, (s.filter (G.Adj v)).offDiag
      = s.offDiag.filter (fun p => G.Adj v p.1 ∧ G.Adj v p.2) :=
    fun v => offDiag_filter_eq s (G.Adj v)
  have hcount : ∀ v : Fin 3250,
      (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card - (s.filter (G.Adj v)).card
        = ∑ p ∈ s.offDiag, (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) := by
    intro v
    calc (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card - (s.filter (G.Adj v)).card
        = ((s.filter (G.Adj v)).offDiag).card := by
          first
          | rw [Finset.offDiag_card]
          | rw [Finset.card_offDiag]
      _ = (s.offDiag.filter (fun p => G.Adj v p.1 ∧ G.Adj v p.2)).card := by rw [hoff v]
      _ = ∑ p ∈ s.offDiag, (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) :=
          Finset.card_filter _ _
  have hinner : ∀ p ∈ s.offDiag,
      ∑ v : Fin 3250, (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) ≤ 1 := by
    intro p hp
    have hp' := Finset.mem_offDiag.1 hp
    calc ∑ v : Fin 3250, (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0)
        = (Finset.univ.filter (fun v => G.Adj v p.1 ∧ G.Adj v p.2)).card :=
          (Finset.card_filter _ _).symm
      _ ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha' b hb'
          by_contra hab
          have ha2 := (Finset.mem_filter.1 ha').2
          have hb2 := (Finset.mem_filter.1 hb').2
          exact hC4 p.1 p.2 a b hp'.2.2 hab ha2.1.symm ha2.2 hb2.1.symm hb2.2
  have hpair : ∑ v : Fin 3250, ((s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card
      - (s.filter (G.Adj v)).card) ≤ s.card * s.card - s.card := by
    calc ∑ v : Fin 3250, ((s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card
          - (s.filter (G.Adj v)).card)
        = ∑ v : Fin 3250, ∑ p ∈ s.offDiag,
            (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) :=
          Finset.sum_congr rfl (fun v _ => hcount v)
      _ = ∑ p ∈ s.offDiag, ∑ v : Fin 3250,
            (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ p ∈ s.offDiag, 1 := Finset.sum_le_sum hinner
      _ = s.offDiag.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = s.card * s.card - s.card := by
          first
          | rw [Finset.offDiag_card]
          | rw [Finset.card_offDiag]
  have hsq : ∑ v : Fin 3250, (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card
      ≤ s.card * s.card - s.card + 57 * s.card := by
    have e : ∑ v : Fin 3250, (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card
        = ∑ v : Fin 3250, ((s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card
          - (s.filter (G.Adj v)).card) + ∑ v : Fin 3250, (s.filter (G.Adj v)).card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm
    rw [e, hsum]
    exact Nat.add_le_add_right hpair _
  have hsq' : ∑ v ∈ sᶜ, (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card
      ≤ ∑ v : Fin 3250, (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card := by
    first
    | exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    | exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  have hQ : ∑ v ∈ sᶜ, (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card ≤ 183257 := by
    have h := le_trans hsq' hsq
    rw [ha] at h
    omega
  have hS : ∑ v ∈ sᶜ, (s.filter (G.Adj v)).card = 22857 := by
    rw [hcomp, ha]
  have hm : sᶜ.card = 2849 := by
    have h1 := Finset.card_compl s
    simp only [Fintype.card_fin] at h1
    omega
  have hQz : ((∑ v ∈ sᶜ, (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card : ℕ) : ℤ)
      ≤ 183257 := by exact_mod_cast hQ
  have hSz : ((∑ v ∈ sᶜ, (s.filter (G.Adj v)).card : ℕ) : ℤ) = 22857 := by
    exact_mod_cast hS
  have hmz : ((sᶜ.card : ℕ) : ℤ) = 2849 := by exact_mod_cast hm
  have hexp : ∑ v ∈ sᶜ, (((s.filter (G.Adj v)).card : ℤ) - 8) ^ 2
      = ((∑ v ∈ sᶜ, (s.filter (G.Adj v)).card * (s.filter (G.Adj v)).card : ℕ) : ℤ)
        - 16 * ((∑ v ∈ sᶜ, (s.filter (G.Adj v)).card : ℕ) : ℤ)
        + 64 * ((sᶜ.card : ℕ) : ℤ) := by
    push_cast
    have hpt : ∀ v ∈ sᶜ, (((s.filter (G.Adj v)).card : ℤ) - 8) ^ 2
        = ((s.filter (G.Adj v)).card : ℤ) * ((s.filter (G.Adj v)).card : ℤ)
          - 16 * ((s.filter (G.Adj v)).card : ℤ) + 64 := fun v _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]
    ring
  have h0 : (0 : ℤ) ≤ ∑ v ∈ sᶜ, (((s.filter (G.Adj v)).card : ℤ) - 8) ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  rw [hexp] at h0
  linarith

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  obtain ⟨G, hdec, hreg, hgirth, -⟩ := h
  unfold Result
  refine ⟨G, fun x y z hxy hyz hxz => no_tri G hgirth hxy hyz hxz, ?_⟩
  intro s hs
  by_contra hcon
  have h401 : 401 ≤ s.card := by omega
  obtain ⟨t, hts, htc⟩ : ∃ t, t ⊆ s ∧ t.card = 401 :=
    Finset.exists_subset_card_eq h401
  exact @indep_401 G hdec hreg
    (fun u v w₁ w₂ huv hw h1 h2 h3 h4 => no_quad G hgirth huv hw h1 h2 h3 h4) t
    (fun x hx y hy => hs x (hts hx) y (hts hy)) htc
