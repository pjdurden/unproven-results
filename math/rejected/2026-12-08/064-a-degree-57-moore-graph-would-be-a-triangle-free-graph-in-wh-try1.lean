-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A 57-regular graph on 3250 vertices with no triangles, in which any two
distinct non-adjacent vertices have exactly one common neighbour
(a strongly regular graph with parameters (3250, 57, 0, 1)). -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧
    (∀ u v w : Fin 3250, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
    (∀ u v : Fin 3250, u ≠ v → ¬ G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj w v)

-- @@ Proof
open SimpleGraph

lemma no_triangle {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : False := by
  have hwu : G.Adj w u := huw.symm
  have h1 : u ≠ v := huv.ne
  have h2 : v ≠ w := hvw.ne
  have h3 : u ≠ w := huw.ne
  have hc : (Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff,
      h1, h2, h3, h1.symm, h2.symm, h3.symm] <;> aesop
  have := hc.girth_le_length
  rw [hg] at this
  simp only [Walk.length_cons, Walk.length_nil] at this
  omega

lemma no_square {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hua : G.Adj u a) (hav : G.Adj a v) (hub : G.Adj u b) (hbv : G.Adj b v) :
    False := by
  have hvb : G.Adj v b := hbv.symm
  have hbu : G.Adj b u := hub.symm
  have n1 : u ≠ a := hua.ne
  have n2 : a ≠ v := hav.ne
  have n3 : u ≠ b := hub.ne
  have n4 : b ≠ v := hbv.ne
  have hc : (Walk.cons hua (Walk.cons hav (Walk.cons hvb
      (Walk.cons hbu Walk.nil)))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff,
      huv, hab, n1, n2, n3, n4, huv.symm, hab.symm, n1.symm, n2.symm,
      n3.symm, n4.symm] <;> aesop
  have := hc.girth_le_length
  rw [hg] at this
  simp only [Walk.length_cons, Walk.length_nil] at this
  omega

lemma exists_common {G : SimpleGraph (Fin 3250)} (hd : G.diam = 2)
    {u v : Fin 3250} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  have hd0 : G.diam ≠ 0 := by omega
  have he : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (G := G) hd0
  have hconn : G.Connected := connected_of_ediam_ne_top (G := G) he
  have hle' : G.dist u v ≤ G.diam := dist_le_diam he
  have hle : G.dist u v ≤ 2 := by omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have h0 : G.dist u v ≠ 0 := by
    intro h
    exact huv (Walk.eq_of_length_eq_zero (hp.trans h))
  have h1 : G.dist u v ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  have hlen : p.length = 2 := by omega
  cases p with
  | nil => simp at hlen
  | cons h q =>
    cases q with
    | nil => simp at hlen
    | cons h' r =>
      have hr : r.length = 0 := by
        simp only [Walk.length_cons] at hlen
        omega
      have hx := Walk.eq_of_length_eq_zero hr
      subst hx
      exact ⟨_, h, h'⟩

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, hd⟩
  refine ⟨G, inst, hreg, ?_, ?_⟩
  · intro u v w huv hvw huw
    exact no_triangle hg huv hvw huw
  · intro u v huv hn
    obtain ⟨w, hw1, hw2⟩ := exists_common hd huv hn
    refine ⟨w, ⟨hw1, hw2⟩, ?_⟩
    rintro y ⟨hy1, hy2⟩
    by_contra hne
    exact no_square hg huv hne hy1 hy2 hw1 hw2
