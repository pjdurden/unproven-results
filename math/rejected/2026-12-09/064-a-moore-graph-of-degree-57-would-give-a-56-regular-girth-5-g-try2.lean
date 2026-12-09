-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A 56-regular graph on 3192 vertices with no triangles and in which any two distinct
vertices have at most one common neighbour (so its girth is at least 5). -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧
    (∀ x y z : V, H.Adj x y → H.Adj y z → ¬ H.Adj x z) ∧
    (∀ x y : V, x ≠ y → ∀ a b : V,
      H.Adj x a → H.Adj a y → H.Adj x b → H.Adj b y → a = b)

-- @@ Proof
theorem girth_cycle_bound {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {a : V}
    (w : G.Walk a a) (hc : w.IsCycle) : 5 ≤ w.length := by
  have h1 : G.egirth ≤ (w.length : ℕ∞) :=
    SimpleGraph.Walk.IsCycle.egirth_le_length hc
  have hne : G.egirth ≠ ⊤ := by
    intro h
    have : G.girth = 0 := by simp [SimpleGraph.girth, h]
    omega
  have h2 : G.egirth = ((G.girth : ℕ) : ℕ∞) := by
    rw [SimpleGraph.girth, ENat.natCast_toNat hne]
  rw [h2, hg] at h1
  exact_mod_cast h1

theorem tri_of_girth {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  have hc : (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyz
      (SimpleGraph.Walk.cons hxz.symm SimpleGraph.Walk.nil))).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      hxy.ne, hxy.ne.symm, hyz.ne, hxz.ne, hxz.ne.symm]
  have := girth_cycle_bound hg _ hc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

theorem c4_of_girth {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {x y a b : V}
    (hxy : x ≠ y) (hxa : G.Adj x a) (hay : G.Adj a y) (hxb : G.Adj x b)
    (hby : G.Adj b y) : a = b := by
  by_contra hab
  have hc : (SimpleGraph.Walk.cons hxa (SimpleGraph.Walk.cons hay
      (SimpleGraph.Walk.cons hby.symm
        (SimpleGraph.Walk.cons hxb.symm SimpleGraph.Walk.nil)))).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      hxy, Ne.symm hxy, hab, hxa.ne, hxa.ne.symm, hay.ne,
      hxb.ne, hxb.ne.symm, hby.ne.symm]
  have := girth_cycle_bound hg _ hc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

theorem common_nbr {V : Type} {G : SimpleGraph V} (hd : G.diam = 2) {u w : V}
    (huw : u ≠ w) (hn : ¬ G.Adj u w) : ∃ a, G.Adj u a ∧ G.Adj a w := by
  by_contra hno
  have hno' : ∀ a, G.Adj u a → ¬ G.Adj a w := fun a h1 h2 => hno ⟨a, h1, h2⟩
  have key : ∀ p : G.Walk u w, 3 ≤ p.length := by
    intro p
    cases p with
    | nil => exact absurd rfl huw
    | cons h1 p1 =>
      cases p1 with
      | nil => exact absurd h1 hn
      | cons h2 p2 =>
        cases p2 with
        | nil => exact absurd h2 (hno' _ h1)
        | cons h3 p3 =>
          simp only [SimpleGraph.Walk.length_cons]
          omega
  have h3 : (3 : ℕ∞) ≤ G.edist u w := by
    unfold SimpleGraph.edist
    exact le_iInf fun p => by exact_mod_cast key p
  have hne : G.ediam ≠ ⊤ := by
    intro h
    have : G.diam = 0 := by simp [SimpleGraph.diam, h]
    omega
  have h2 : G.ediam = ((G.diam : ℕ) : ℕ∞) := by
    rw [SimpleGraph.diam, ENat.natCast_toNat hne]
  have hle : G.edist u w ≤ G.ediam := SimpleGraph.edist_le_ediam
  rw [h2, hd] at hle
  have h4 := le_trans h3 hle
  have : (3 : ℕ) ≤ 2 := by exact_mod_cast h4
  omega

def delGraph (G : SimpleGraph (Fin 3250)) (v : Fin 3250) :
    SimpleGraph {w : Fin 3250 // w ≠ v ∧ ¬ G.Adj v w} :=
  SimpleGraph.comap (fun a => a.1) G

instance delGraph_decRel (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj] (v : Fin 3250) :
    DecidableRel (delGraph G v).Adj :=
  fun a b => (inferInstance : Decidable (G.Adj a.1 b.1))

theorem del_main (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj] (v : Fin 3250)
    (hreg : G.IsRegularOfDegree 57)
    (htri : ∀ x y z : Fin 3250, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hc4 : ∀ x y : Fin 3250, x ≠ y → ∀ a b : Fin 3250,
      G.Adj x a → G.Adj a y → G.Adj x b → G.Adj b y → a = b)
    (hcn : ∀ u w : Fin 3250, u ≠ w → ¬ G.Adj u w → ∃ a, G.Adj u a ∧ G.Adj a w) :
    Result := by
  have hdeg : ∀ u, (G.neighborFinset u).card = 57 := fun u => by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg.degree_eq u
  refine ⟨{w : Fin 3250 // w ≠ v ∧ ¬ G.Adj v w}, inferInstance, delGraph G v, inferInstance,
    ?_, ?_, ?_, ?_⟩
  · have hv : v ∉ G.neighborFinset v := by simp
    have hmem : ∀ w : Fin 3250,
        w ∈ (insert v (G.neighborFinset v))ᶜ ↔ (w ≠ v ∧ ¬ G.Adj v w) := by
      intro w; simp
    have hc1 := Fintype.card_of_subtype (insert v (G.neighborFinset v))ᶜ hmem
    have h2 := Finset.card_compl (insert v (G.neighborFinset v))
    have h3 : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 := by
      first
      | exact Finset.card_insert_of_notMem hv
      | exact Finset.card_insert_of_not_mem hv
    have h4 : Fintype.card (Fin 3250) = 3250 := Fintype.card_fin _
    have h5 := hdeg v
    rw [hc1]
    omega
  · intro a
    obtain ⟨c, hvc, hca⟩ := hcn v a.1 (Ne.symm a.2.1) a.2.2
    have hmap : ((delGraph G v).neighborFinset a).map (Function.Embedding.subtype _) =
        (G.neighborFinset a.1).erase c := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coe_subtype,
        SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro ⟨b, hb, rfl⟩
        refine ⟨?_, hb⟩
        intro hbc
        exact b.2.2 (hbc ▸ hvc)
      · rintro ⟨hxc, hax⟩
        have hxv : x ≠ v := by
          rintro rfl
          exact a.2.2 hax.symm
        have hvx : ¬ G.Adj v x := by
          intro hvx
          exact hxc (hc4 v a.1 (Ne.symm a.2.1) x c hvx hax.symm hvc hca)
        exact ⟨⟨x, hxv, hvx⟩, hax, rfl⟩
    have hcmem : c ∈ G.neighborFinset a.1 := by
      rw [SimpleGraph.mem_neighborFinset]; exact hca.symm
    have key : ((delGraph G v).neighborFinset a).card = 56 := by
      have hcard := congrArg Finset.card hmap
      rw [Finset.card_map, Finset.card_erase_of_mem hcmem, hdeg] at hcard
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact key
  · intro x y z hxy hyz hxz
    exact htri x.1 y.1 z.1 hxy hyz hxz
  · intro x y hxy a b hxa hay hxb hby
    exact Subtype.ext (hc4 x.1 y.1 (fun h => hxy (Subtype.ext h)) a.1 b.1 hxa hay hxb hby)

theorem main : Hypothesis → Result := by
  rintro ⟨G, hdec, hreg, hg, hd⟩
  exact del_main G 0 hreg (fun x y z h1 h2 h3 => tri_of_girth hg h1 h2 h3)
    (fun x y hxy a b h1 h2 h3 h4 => c4_of_girth hg hxy h1 h2 h3 h4)
    (fun u w huw hn => common_nbr hd huw hn)
