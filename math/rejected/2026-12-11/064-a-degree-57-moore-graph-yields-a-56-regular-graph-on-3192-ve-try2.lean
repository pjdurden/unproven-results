-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- `G` contains no triangle. -/
def NoTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- `G` contains no 4-cycle. -/
def NoSquare {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

/-- There is a 56-regular graph on 3192 vertices with no triangles and no 4-cycles
(girth at least 5), only 55 vertices above the degree-56 Moore bound 3137. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧ NoTriangle H ∧ NoSquare H

-- @@ Proof
theorem noTriangle_of_girth {V : Type} {G : SimpleGraph V} (h : 5 ≤ G.girth) :
    NoTriangle G := by
  intro a b c hab hbc hca
  have hab' : a ≠ b := G.ne_of_adj hab
  have hbc' : b ≠ c := G.ne_of_adj hbc
  have hca' : c ≠ a := G.ne_of_adj hca
  have hw : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil)) : G.Walk a a).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff, hab', hbc', hca', hab'.symm, hbc'.symm,
      hca'.symm] <;> tauto
  have hl := SimpleGraph.Walk.IsCycle.girth_le_length hw
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  omega

theorem noSquare_of_girth {V : Type} {G : SimpleGraph V} (h : 5 ≤ G.girth) :
    NoSquare G := by
  intro a b c d hab hbc hcd hda
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hac0, hbd0⟩ := hne
  have hac : a ≠ c := hac0
  have hbd : b ≠ d := hbd0
  have hca : c ≠ a := Ne.symm hac
  have hdb : d ≠ b := Ne.symm hbd
  have hab' : a ≠ b := G.ne_of_adj hab
  have hbc' : b ≠ c := G.ne_of_adj hbc
  have hcd' : c ≠ d := G.ne_of_adj hcd
  have hda' : d ≠ a := G.ne_of_adj hda
  have hw : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil))) :
        G.Walk a a).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff, hab', hbc', hcd', hda', hac, hbd,
      hab'.symm, hbc'.symm, hcd'.symm, hda'.symm, hca, hdb] <;> tauto
  have hl := SimpleGraph.Walk.IsCycle.girth_le_length hw
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  omega

theorem result_of {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hT : NoTriangle G) (hS : NoSquare G) : Result := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have hdeg : ∀ x, (G.neighborFinset x).card = 57 := by
    intro x
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hreg x
  have hv : v ∉ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact fun h => G.ne_of_adj h rfl
  obtain ⟨S, hSdef⟩ : ∃ S : Finset V, S = (Finset.cons v (G.neighborFinset v) hv)ᶜ :=
    ⟨_, rfl⟩
  have hmemS : ∀ w, w ∈ S ↔ w ≠ v ∧ ¬ G.Adj v w := by
    intro w
    rw [hSdef, Finset.mem_compl, Finset.mem_cons, SimpleGraph.mem_neighborFinset, not_or]
  have hScard : S.card = 3192 := by
    have h1 := Finset.card_compl (Finset.cons v (G.neighborFinset v) hv)
    rw [Finset.card_cons, hdeg v, hcard] at h1
    rw [hSdef]
    omega
  have hdisj : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, x ≠ y →
      Disjoint ((G.neighborFinset x).erase v) ((G.neighborFinset y).erase v) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro w hwx hwy
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hwx hwy
    rw [SimpleGraph.mem_neighborFinset] at hx hy
    rcases hS v x w y hx hwx.2 hwy.2.symm hy.symm with h | h
    · exact hwx.1 h.symm
    · exact hxy h
  have hcardT : ((G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v)).card
      = ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card :=
    Finset.card_biUnion (by
      intro x hx y hy hxy
      exact hdisj x hx y hy hxy)
  have h56 : ∀ x ∈ G.neighborFinset v, ((G.neighborFinset x).erase v).card = 56 := by
    intro x hx
    have hvx : v ∈ G.neighborFinset x := by
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact hx.symm
    have hc := Finset.card_erase_of_mem hvx
    rw [hdeg x] at hc
    omega
  rw [Finset.sum_congr rfl h56, Finset.sum_const, hdeg v, smul_eq_mul] at hcardT
  have hTsub : (G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v) ⊆ S := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨x, hx, hw⟩ := hw
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    rw [SimpleGraph.mem_neighborFinset] at hx
    rw [hmemS]
    exact ⟨hw.1, fun hvw => hT v x w hx hw.2 hvw.symm⟩
  have hTeq : (G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v) = S :=
    Finset.eq_of_subset_of_card_le hTsub (by omega)
  have hcommon : ∀ w ∈ S, ∃ x, G.Adj v x ∧ G.Adj x w := by
    intro w hw
    rw [← hTeq, Finset.mem_biUnion] at hw
    obtain ⟨x, hx, hw⟩ := hw
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    rw [SimpleGraph.mem_neighborFinset] at hx
    exact ⟨x, hx, hw.2⟩
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph {w // w ∈ S}, ∀ a b, H.Adj a b ↔ G.Adj a.1 b.1 :=
    ⟨G.comap (fun w => w.1), fun _ _ => Iff.rfl⟩
  haveI decH : DecidableRel H.Adj := Classical.decRel _
  refine ⟨{w // w ∈ S}, inferInstance, H, decH, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe, hScard]
  · intro x
    obtain ⟨y, hvy, hyx⟩ := hcommon x.1 x.2
    have hx := (hmemS x.1).1 x.2
    have hy : y ∈ G.neighborFinset x.1 := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hyx.symm
    have hc := Finset.card_erase_of_mem hy
    rw [hdeg x.1] at hc
    have hmap : (H.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
        (G.neighborFinset x.1).erase y := by
      ext z
      rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      simp only [Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [SimpleGraph.mem_neighborFinset, hH] at ha
        refine ⟨?_, ha⟩
        intro hay
        have ha2 := (hmemS a.1).1 a.2
        exact ha2.2 (by rw [hay]; exact hvy)
      · rintro ⟨hzy, hxz⟩
        have hzS : z ∈ S := by
          rw [hmemS]
          refine ⟨?_, ?_⟩
          · rintro rfl
            exact hx.2 hxz.symm
          · intro hvz
            rcases hS v z x.1 y hvz hxz.symm hyx.symm hvy.symm with h | h
            · exact hx.1 h.symm
            · exact hzy h
        refine ⟨⟨z, hzS⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset, hH]
        exact hxz
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map (Function.Embedding.subtype (· ∈ S)), hmap]
    omega
  · intro a b c hab hbc hca
    rw [hH] at hab hbc hca
    exact hT _ _ _ hab hbc hca
  · intro a b c d hab hbc hcd hda
    rw [hH] at hab hbc hcd hda
    rcases hS _ _ _ _ hab hbc hcd hda with h | h
    · left
      exact Subtype.ext h
    · right
      exact Subtype.ext h

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, hd⟩
  have h5 : 5 ≤ G.girth := hg.ge
  exact result_of G (Fintype.card_fin 3250) hreg (noTriangle_of_girth h5)
    (noSquare_of_girth h5)
