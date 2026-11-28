-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
open SimpleGraph

/-- There is a graph on 3250 vertices with exactly 92625 edges, containing no
triangle, in which any two distinct vertices have at most one common neighbour
(equivalently, no 4-cycle). -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧ G.CliqueFree 3 ∧
    ∀ u v : Fin 3250, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1

-- @@ Proof
open SimpleGraph

lemma girth_le_three {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : G.girth ≤ 3 := by
  have hab := h1.ne
  have hbc := h2.ne
  have hca := h3.ne
  have hc : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    constructor
    · simp [hab, hbc, hca, hab.symm, hbc.symm, hca.symm] <;> aesop
    · simp [Sym2.eq_iff, hab, hbc, hca, hab.symm, hbc.symm, hca.symm] <;> aesop
  have h := hc.girth_le_length
  simp only [Walk.length_cons, Walk.length_nil] at h
  omega

lemma girth_le_four {V : Type*} {G : SimpleGraph V} {u w v x : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) (h3 : G.Adj v x) (h4 : G.Adj x u)
    (huv : u ≠ v) (hwx : w ≠ x) : G.girth ≤ 4 := by
  have huw := h1.ne
  have hwv := h2.ne
  have hvx := h3.ne
  have hxu := h4.ne
  have hc : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    constructor
    · simp [huw, hwv, hvx, hxu, huv, hwx, huw.symm, hwv.symm, hvx.symm, hxu.symm,
        huv.symm, hwx.symm] <;> aesop
    · simp [Sym2.eq_iff, huw, hwv, hvx, hxu, huv, hwx, huw.symm, hwv.symm, hvx.symm,
        hxu.symm, huv.symm, hwx.symm] <;> aesop
  have h := hc.girth_le_length
  simp only [Walk.length_cons, Walk.length_nil] at h
  omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, -⟩
  refine ⟨G, inst, ?_, ?_, ?_⟩
  · have hs := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v, G.degree v = ∑ _v : Fin 3250, 57 :=
      Finset.sum_congr rfl (fun v _ => hreg v)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  · intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp ht
    have := girth_le_three hab hbc hac.symm
    omega
  · intro u v huv
    rw [Finset.card_le_one]
    intro w hw x hx
    by_contra hwx
    simp only [Finset.mem_inter, mem_neighborFinset] at hw hx
    have := girth_le_four hw.1 hw.2.symm hx.2 hx.1.symm huv hwx
    omega
