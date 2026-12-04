-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A graph on 3250 vertices with no triangles, no 4-cycles, and 92625 edges:
an extremal triangle- and quadrilateral-free graph. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    (∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
        a = c ∨ b = d) ∧
    G.edgeFinset.card = 92625

-- @@ Proof
lemma five_le_length_of_isCycle {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {a : V} {w : G.Walk a a} (hw : w.IsCycle) : 5 ≤ w.length := by
  have hle : G.girth ≤ w.length := by
    first
    | exact SimpleGraph.girth_le_length hw
    | exact hw.girth_le_length
    | (unfold SimpleGraph.girth
       exact ENat.toNat_le_of_le_coe (SimpleGraph.egirth_le_length hw))
  rw [hg] at hle
  exact_mod_cast hle

lemma no_triangle {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have hw : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil)) : G.Walk a a).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      hab.ne, hbc.ne, hca.ne, hab.ne.symm, hca.ne.symm]
  have h := five_le_length_of_isCycle hg hw
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
  omega

lemma no_square {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hw : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil))) :
        G.Walk a a).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      hab.ne, hbc.ne, hcd.ne, hda.ne, hab.ne.symm, hbc.ne.symm, hcd.ne.symm,
      hda.ne.symm, hac, hbd, hac.symm, hbd.symm]
  have h := five_le_length_of_isCycle hg hw
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
  omega

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  obtain ⟨G, inst, hreg, hg, -⟩ := h
  refine ⟨G, inst, ?_, ?_, ?_⟩
  · intro a b c hab hbc hca
    exact no_triangle hg hab hbc hca
  · intro a b c d hab hbc hcd hda
    by_contra hne
    exact no_square hg hab hbc hcd hda (fun e => hne (Or.inl e)) (fun e => hne (Or.inr e))
  · have hs := G.sum_degrees_eq_twice_card_edges
    have hd : ∀ v, G.degree v = 57 := hreg
    have h2 : ∑ v, G.degree v = 3250 * 57 := by
      simp [hd]
    omega
