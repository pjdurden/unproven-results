-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- `G` contains no triangle. -/
def NoTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- `G` contains no cycle of length four (as a subgraph, not necessarily induced). -/
def NoFourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- The maximum number of edges of a graph on 3250 vertices with no triangle and
no 4-cycle is exactly 92625. -/
def Result : Prop :=
  IsGreatest
    {m : ℕ | ∃ G : SimpleGraph (Fin 3250),
      NoTriangle G ∧ NoFourCycle G ∧ G.edgeSet.ncard = m}
    92625

-- @@ Proof
lemma girth_le_of_cycle {V : Type*} (G : SimpleGraph V) {a : V} (w : G.Walk a a)
    (hc : w.IsCycle) : G.girth ≤ w.length := by
  first
    | exact SimpleGraph.girth_le_length hc
    | exact ENat.toNat_le_of_le_coe (SimpleGraph.egirth_le_length hc)

lemma no3 {V : Type*} (G : SimpleGraph V) (hg : G.girth = 5) : NoTriangle G := by
  intro a b c hab hbc hca
  have n1 : a ≠ b := hab.ne
  have n2 : b ≠ c := hbc.ne
  have n3 : c ≠ a := hca.ne
  have hc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [SimpleGraph.Walk.cons_isPath_iff, n1, n2, n3, n1.symm, n2.symm, n3.symm]
    · simp [Sym2.eq_iff, n1, n2, n3, n1.symm, n2.symm, n3.symm]
  have h := girth_le_of_cycle G _ hc
  rw [hg] at h
  simp at h

lemma no4 {V : Type*} (G : SimpleGraph V) (hg : G.girth = 5) : NoFourCycle G := by
  intro a b c d hac hbd hab hbc hcd hda
  have n1 : a ≠ b := hab.ne
  have n2 : b ≠ c := hbc.ne
  have n3 : c ≠ d := hcd.ne
  have n4 : d ≠ a := hda.ne
  have hc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd
        (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil)))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [SimpleGraph.Walk.cons_isPath_iff, n1, n2, n3, n4, hac, hbd,
        n1.symm, n2.symm, n3.symm, n4.symm, hac.symm, hbd.symm]
    · simp [Sym2.eq_iff, n1, n2, n3, n4, hac, hbd,
        n1.symm, n2.symm, n3.symm, n4.symm, hac.symm, hbd.symm]
  have h := girth_le_of_cycle G _ hc
  rw [hg] at h
  simp at h

/-- Handshake identity, with the edge count expressed by `ncard`. -/
lemma sum_deg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
  have h := G.sum_degrees_eq_twice_card_edges
  have e : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [e]
  first
    | exact h
    | convert h

/-- The degrees of the neighbours of `v` sum to at most `|V| - 1`. -/
lemma sum_nbr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : NoTriangle G) (h4 : NoFourCycle G) (v : V) :
    ∑ w ∈ G.neighborFinset v, G.degree w ≤ Fintype.card V - 1 := by
  have hc : (Finset.univ.erase v).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hs : ∑ w ∈ G.neighborFinset v, G.degree w
      = ((G.neighborFinset v).sigma (fun w => G.neighborFinset w)).card := by
    simp only [Finset.card_sigma, SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : ∀ p ∈ (G.neighborFinset v).sigma (fun w => G.neighborFinset w),
      G.Adj v p.1 ∧ G.Adj p.1 p.2 := by
    intro p hp
    simpa using hp
  rw [← hc, hs]
  apply Finset.card_le_card_of_injOn
    (fun p : (Σ _ : V, V) => if p.2 = v then p.1 else p.2)
  · intro p hp
    have hp' := hmem p (by simpa using hp)
    have hne : (if p.2 = v then p.1 else p.2) ≠ v := by
      split_ifs with h
      · exact hp'.1.ne'
      · exact h
    first
      | exact Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
      | simpa using hne
  · rintro ⟨w, x⟩ hp ⟨w', y⟩ hq hpq
    have h1 : G.Adj v w ∧ G.Adj w x := hmem ⟨w, x⟩ (Finset.mem_coe.1 hp)
    have h2 : G.Adj v w' ∧ G.Adj w' y := hmem ⟨w', y⟩ (Finset.mem_coe.1 hq)
    have e : (if x = v then w else x) = (if y = v then w' else y) := hpq
    by_cases hx : x = v
    · by_cases hy : y = v
      · rw [if_pos hx, if_pos hy] at e
        rw [e, hx, hy]
      · rw [if_pos hx, if_neg hy] at e
        have h5 : G.Adj w' w := by
          rw [e]
          exact h2.2
        exact (h3 v w' w h2.1 h5 h1.1.symm).elim
    · by_cases hy : y = v
      · rw [if_neg hx, if_pos hy] at e
        have h5 : G.Adj w w' := by
          rw [← e]
          exact h1.2
        exact (h3 v w w' h1.1 h5 h2.1.symm).elim
      · rw [if_neg hx, if_neg hy] at e
        by_cases hw : w = w'
        · rw [hw, e]
        · have h5 : G.Adj x w' := by
            rw [e]
            exact h2.2.symm
          exact (h4 v w x w' (Ne.symm hx) hw h1.1 h1.2 h5 h2.1.symm).elim

/-- Double counting: summing neighbour degrees gives the sum of squared degrees. -/
lemma double {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w = ∑ w, G.degree w * G.degree w := by
  have h : ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
      = ∑ w, ∑ _v ∈ G.neighborFinset w, G.degree w := by
    apply Finset.sum_comm'
    intro x y
    simp only [Finset.mem_univ, true_and, and_true, SimpleGraph.mem_neighborFinset]
    exact G.adj_comm x y
  rw [h]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp

lemma tangent (d : ℕ) : 114 * d ≤ d * d + 3249 := by
  have h : 114 * (d : ℤ) ≤ (d : ℤ) * d + 3249 := by
    nlinarith [sq_nonneg ((d : ℤ) - 57)]
  exact_mod_cast h

/-- The unconditional upper bound. -/
lemma upper {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hV : Fintype.card V = 3250) (h3 : NoTriangle G) (h4 : NoFourCycle G) :
    G.edgeSet.ncard ≤ 92625 := by
  haveI : DecidableRel G.Adj := Classical.decRel _
  have hS := sum_deg G
  have hQ : ∑ w, G.degree w * G.degree w ≤ 3250 * 3249 := by
    rw [← double G]
    calc ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
        ≤ ∑ _v : V, 3249 := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          have h := sum_nbr G h3 h4 v
          rw [hV] at h
          exact h
      _ = 3250 * 3249 := by simp [hV]
  have hT : 114 * ∑ v, G.degree v
      ≤ ∑ w, G.degree w * G.degree w + 3250 * 3249 := by
    calc 114 * ∑ v, G.degree v = ∑ v, 114 * G.degree v := by rw [Finset.mul_sum]
      _ ≤ ∑ v, (G.degree v * G.degree v + 3249) :=
          Finset.sum_le_sum (fun v _ => tangent (G.degree v))
      _ = ∑ w, G.degree w * G.degree w + 3250 * 3249 := by
          rw [Finset.sum_add_distrib]
          simp [hV]
  omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, _⟩
  refine ⟨⟨G, no3 G hg, no4 G hg, ?_⟩, ?_⟩
  · have h := sum_deg G
    have hd : ∀ v, G.degree v = 57 := by
      intro v
      first
        | exact hreg v
        | convert hreg v
    have hs : ∑ v, G.degree v = 3250 * 57 := by
      calc ∑ v, G.degree v = ∑ _v : Fin 3250, 57 :=
            Finset.sum_congr rfl (fun v _ => hd v)
        _ = 3250 * 57 := by simp
    omega
  · rintro m ⟨G', h3, h4, rfl⟩
    exact upper G' (Fintype.card_fin 3250) h3 h4
