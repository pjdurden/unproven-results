-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A 56-regular graph on 3192 vertices with no triangles and no 4-cycles
(girth at least 5), only 55 vertices above the Moore bound 3137. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Fintype.card V = 3192 ∧ G.IsRegularOfDegree 56 ∧
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
        a = c ∨ b = d)

-- @@ Proof
lemma no_tri {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 := hab.ne
  have h2 := hbc.ne
  have h3 := hca.ne
  have hcyc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil))).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      h1, h2, h3, h1.symm, h2.symm, h3.symm, Sym2.eq_iff]
  have h := hcyc.girth_le_length
  rw [hg] at h
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
  omega

lemma no_quad {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hac, hbd⟩ := hcon
  have h1 := hab.ne
  have h2 := hbc.ne
  have h3 := hcd.ne
  have h4 := hda.ne
  have hac' : a ≠ c := hac
  have hbd' : b ≠ d := hbd
  have hcyc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil)))).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm, hac', hbd', hac'.symm,
      hbd'.symm, Sym2.eq_iff]
  have h := hcyc.girth_le_length
  rw [hg] at h
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
  omega

lemma common_nbr {V : Type*} {G : SimpleGraph V} (hd : G.diam = 2) {u w : V}
    (hne : u ≠ w) (hna : ¬ G.Adj u w) : ∃ x, G.Adj u x ∧ G.Adj x w := by
  have hT : G.ediam ≠ ⊤ := by
    intro ht
    have h0 : G.diam = 0 := by simp [SimpleGraph.diam, ht]
    omega
  have h2 : G.ediam = ((2 : ℕ) : ℕ∞) := by
    rw [← hd]
    exact (ENat.coe_toNat hT).symm
  have hle : G.edist u w ≤ G.ediam := by apply SimpleGraph.edist_le_ediam
  have hfin : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top hT hle
  obtain ⟨p, hp⟩ : ∃ p : G.Walk u w, (p.length : ℕ∞) = G.edist u w := by
    first
    | exact SimpleGraph.exists_walk_of_edist_ne_top hfin
    | exact (SimpleGraph.reachable_of_edist_ne_top hfin).exists_walk_length_eq_edist
  have hlen : p.length ≤ 2 := by
    have h' : (p.length : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by
      rw [hp, ← h2]
      exact hle
    exact_mod_cast h'
  clear hp
  cases p with
  | nil => exact absurd rfl hne
  | cons h q =>
    cases q with
    | nil => exact absurd h hna
    | cons h' r =>
      cases r with
      | nil => exact ⟨_, h, h'⟩
      | cons h'' s =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega

def cutGraph {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    SimpleGraph {x // x ∈ s} :=
  G.comap (Subtype.val : {x // x ∈ s} → V)

instance cutGraph_dec {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : DecidableRel (cutGraph G s).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))

def ball1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

lemma mem_ball1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v x : V) : x ∈ ball1 G v ↔ x = v ∨ G.Adj v x := by
  simp [ball1, SimpleGraph.mem_neighborFinset]

lemma card_ball1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (ball1 G v).card = G.degree v + 1 := by
  unfold ball1
  have hv : v ∉ G.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
  first
  | rw [Finset.card_insert_of_notMem hv]
  | rw [Finset.card_insert_of_not_mem hv]
  rw [SimpleGraph.card_neighborFinset_eq_degree]

theorem main : Hypothesis → Result := by
  rintro ⟨G, hdec, hreg, hg, hd⟩
  refine ⟨{x // x ∈ (ball1 G 0)ᶜ}, inferInstance, cutGraph G (ball1 G 0)ᶜ,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · have h1 := card_ball1 G 0
    rw [hreg 0] at h1
    have h2 := Finset.card_compl (ball1 G 0)
    rw [Fintype.card_fin, h1] at h2
    rw [Fintype.card_coe]
    omega
  · intro a
    have ha := a.2
    rw [Finset.mem_compl, mem_ball1, not_or] at ha
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨x, h0x, hxa⟩ := common_nbr hd (Ne.symm ha1) ha2
    have hx : x ∈ G.neighborFinset a.1 := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hxa.symm
    have hmap : ((cutGraph G (ball1 G 0)ᶜ).neighborFinset a).map
        (Function.Embedding.subtype _) = (G.neighborFinset a.1).erase x := by
      ext y
      simp only [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨z, hz, rfl⟩
        show z.1 ≠ x ∧ G.Adj a.1 z.1
        have hz' : G.Adj a.1 z.1 := hz
        refine ⟨?_, hz'⟩
        intro hzx
        have hzS := z.2
        rw [Finset.mem_compl, mem_ball1] at hzS
        apply hzS
        right
        rw [hzx]
        exact h0x
      · rintro ⟨hyx, hay⟩
        have hyS : y ∈ (ball1 G 0)ᶜ := by
          rw [Finset.mem_compl, mem_ball1]
          rintro (rfl | h0y)
          · exact ha2 hay.symm
          · rcases no_quad hg h0x hxa hay h0y.symm with h | h
            · exact ha1 h.symm
            · exact hyx h.symm
        exact ⟨⟨y, hyS⟩, hay, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_erase_of_mem hx,
      SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, hreg a.1] at hc
    omega
  · intro a b c hab hbc hca
    exact no_tri hg (a := a.1) (b := b.1) (c := c.1) hab hbc hca
  · intro a b c d hab hbc hcd hda
    rcases no_quad hg (a := a.1) (b := b.1) (c := c.1) (d := d.1) hab hbc hcd hda
      with h | h
    · left
      exact Subtype.ext h
    · right
      exact Subtype.ext h
