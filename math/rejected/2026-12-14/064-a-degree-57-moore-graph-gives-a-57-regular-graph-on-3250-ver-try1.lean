-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A strongly regular graph with parameters (3250, 57, 0, 1): 57-regular, triangle-free,
and every two distinct nonadjacent vertices have exactly one common neighbour. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧
    (∀ u v w : Fin 3250, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
    (∀ u v : Fin 3250, u ≠ v → ¬ G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj w v)

-- @@ Proof
lemma five_le_egirth {G : SimpleGraph (Fin 3250)} (hg : G.girth = 5) :
    (5 : ℕ∞) ≤ G.egirth := by
  by_cases h : G.egirth = ⊤
  · rw [h]; exact le_top
  · have h2 : ((G.egirth.toNat : ℕ) : ℕ∞) = G.egirth := ENat.coe_toNat h
    have h3 : G.egirth.toNat = 5 := hg
    rw [← h2, h3] <;> simp

lemma cycle_len {G : SimpleGraph (Fin 3250)} (h5 : (5 : ℕ∞) ≤ G.egirth)
    {a : Fin 3250} {w : G.Walk a a} (hw : w.IsCycle) : 5 ≤ w.length := by
  have h : G.egirth ≤ (w.length : ℕ∞) := by
    first
    | exact SimpleGraph.egirth_le_length hw
    | exact (SimpleGraph.le_egirth.1 le_rfl) a w hw
  exact_mod_cast h5.trans h

lemma no_triangle {G : SimpleGraph (Fin 3250)} (h5 : (5 : ℕ∞) ≤ G.egirth)
    {a b c : Fin 3250} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have hw : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil)) : G.Walk a a).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff, hab.ne, hab.ne.symm, hbc.ne, hbc.ne.symm,
      hca.ne, hca.ne.symm] <;> tauto
  have hl := cycle_len h5 hw
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  omega

lemma no_square {G : SimpleGraph (Fin 3250)} (h5 : (5 : ℕ∞) ≤ G.egirth)
    {a b x y : Fin 3250} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hxb : G.Adj x b) (hby : G.Adj b y) (hya : G.Adj y a) : False := by
  have hw : (SimpleGraph.Walk.cons hax (SimpleGraph.Walk.cons hxb
      (SimpleGraph.Walk.cons hby (SimpleGraph.Walk.cons hya SimpleGraph.Walk.nil))) :
        G.Walk a a).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff, hab, hab.symm, hxy, hxy.symm,
      hax.ne, hax.ne.symm, hxb.ne, hxb.ne.symm, hby.ne, hby.ne.symm,
      hya.ne, hya.ne.symm] <;> tauto
  have hl := cycle_len h5 hw
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  omega

lemma walk_le_two {G : SimpleGraph (Fin 3250)} (hd : G.diam = 2) (u v : Fin 3250) :
    ∃ p : G.Walk u v, p.length ≤ 2 := by
  have h1 : G.ediam ≠ ⊤ := by
    intro h
    have h' : G.ediam.toNat = 2 := hd
    rw [h] at h'
    simp at h'
  have h2 : G.ediam = 2 := by
    have h3 : ((G.ediam.toNat : ℕ) : ℕ∞) = G.ediam := ENat.coe_toNat h1
    have h4 : G.ediam.toNat = 2 := hd
    rw [← h3, h4] <;> simp
  have h5 : G.edist u v ≤ 2 := by
    have h' : G.edist u v ≤ G.ediam := SimpleGraph.edist_le_ediam
    rwa [h2] at h'
  have h6 : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h5
  obtain ⟨p, hp⟩ : ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v := by
    first
    | exact SimpleGraph.exists_walk_of_edist_ne_top h6
    | exact (SimpleGraph.edist_ne_top_iff_reachable.mp h6).exists_walk_length_eq_edist
  refine ⟨p, ?_⟩
  have h7 : (p.length : ℕ∞) ≤ 2 := by rw [hp]; exact h5
  exact_mod_cast h7

lemma common_nbr {G : SimpleGraph (Fin 3250)} {u v : Fin 3250} (p : G.Walk u v)
    (hp : p.length ≤ 2) (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  cases p with
  | nil => exact absurd rfl huv
  | cons h q =>
    cases q with
    | nil => exact absurd h hadj
    | cons h2 r =>
      cases r with
      | nil => exact ⟨_, h, h2⟩
      | cons h3 s =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, hd⟩
  have h5 := five_le_egirth hg
  refine ⟨G, inst, hreg, ?_, ?_⟩
  · intro u v w huv hvw huw
    exact no_triangle h5 huv hvw huw.symm
  · intro u v huv hadj
    obtain ⟨p, hp⟩ := walk_le_two hd u v
    obtain ⟨w, h1, h2⟩ := common_nbr p hp huv hadj
    refine ⟨w, ⟨h1, h2⟩, ?_⟩
    rintro y ⟨hy1, hy2⟩
    by_contra hne
    exact no_square h5 huv hne hy1 hy2 h2.symm h1.symm
