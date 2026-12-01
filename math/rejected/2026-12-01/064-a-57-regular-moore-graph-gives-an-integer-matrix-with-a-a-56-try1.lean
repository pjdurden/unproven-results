-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A symmetric 0/1 integer matrix of size 3250 with zero diagonal satisfying
`A^2 + A = 56 I + J`, stated entrywise. -/
def Result : Prop :=
  ∃ A : Matrix (Fin 3250) (Fin 3250) ℤ,
    A.IsSymm ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0) ∧
    ∀ i j, (A * A + A) i j = if i = j then 57 else 1

-- @@ Proof
open SimpleGraph

lemma five_le_of_cycle {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) : 5 ≤ c.length := by
  have h1 : G.egirth ≤ (c.length : ℕ∞) := Walk.IsCycle.egirth_le_length hc
  have h0 : G.girth = G.egirth.toNat := rfl
  have hne : G.egirth ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
  have h2 : ((G.egirth.toNat : ℕ) : ℕ∞) ≤ (c.length : ℕ∞) := by
    rw [ENat.natCast_toNat hne]; exact h1
  have h3 : G.egirth.toNat ≤ c.length := by exact_mod_cast h2
  omega

lemma no_triangle {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have nab := hab.ne
  have nbc := hbc.ne
  have nca := hca.ne
  have hw : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff,
      nab, nbc, nca, nab.symm, nca.symm]
  have := five_le_of_cycle hg _ hw
  simp at this

lemma no_square {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) {v x w y : V}
    (hvw : v ≠ w) (hxy : x ≠ y)
    (h1 : G.Adj v x) (h2 : G.Adj x w) (h3 : G.Adj w y) (h4 : G.Adj y v) : False := by
  have n1 := h1.ne
  have n2 := h2.ne
  have n3 := h3.ne
  have n4 := h4.ne
  have hw : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff,
      n1, n2, n3, n4, n1.symm, n4.symm, hvw, hvw.symm, hxy]
  have := five_le_of_cycle hg _ hw
  simp at this

lemma exists_middle {V : Type*} {G : SimpleGraph V} (hd : G.diam = 2) {v w : V}
    (hne : v ≠ w) (hna : ¬ G.Adj v w) : ∃ x, G.Adj v x ∧ G.Adj x w := by
  have h0 : G.diam = G.ediam.toNat := rfl
  have hnt : G.ediam ≠ ⊤ := by
    intro h
    rw [h0, h] at hd
    simp at hd
  have hed : G.ediam = 2 := by
    calc G.ediam = ((G.ediam.toNat : ℕ) : ℕ∞) := (ENat.natCast_toNat hnt).symm
      _ = ((2 : ℕ) : ℕ∞) := by rw [← h0, hd]
      _ = 2 := by simp
  have hle : G.edist v w ≤ G.ediam := SimpleGraph.edist_le_ediam
  have h3 : G.edist v w < 3 := by
    refine lt_of_le_of_lt hle ?_
    rw [hed]
    exact_mod_cast (show (2 : ℕ) < 3 by norm_num)
  obtain ⟨p, hp⟩ : ∃ p : G.Walk v w, (p.length : ℕ∞) < 3 := iInf_lt_iff.mp h3
  have hp' : p.length < 3 := by exact_mod_cast hp
  clear hp h3 hle
  cases p with
  | nil => exact absurd rfl hne
  | cons h1 q =>
    cases q with
    | nil => exact absurd h1 hna
    | cons h2 r =>
      cases r with
      | nil => exact ⟨_, h1, h2⟩
      | cons h4 s =>
        simp only [Walk.length_cons] at hp'
        omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, hd⟩
  have hsrg : G.IsSRGWith 3250 57 0 1 := by
    refine ⟨by simp, hreg, ?_, ?_⟩
    · intro v w hvw
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      have hx' := (SimpleGraph.mem_commonNeighbors G).mp hx
      exact no_triangle hg hvw hx'.2 hx'.1.symm
    · intro v w hne hna
      obtain ⟨x, hvx, hxw⟩ := exists_middle hd hne hna
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨x, (SimpleGraph.mem_commonNeighbors G).mpr ⟨hvx, hxw.symm⟩⟩, ?_⟩
      rintro ⟨y, hy⟩
      have hy' := (SimpleGraph.mem_commonNeighbors G).mp hy
      apply Subtype.ext
      by_contra hyx
      exact no_square hg hne (Ne.symm hyx) hvx hxw hy'.2 hy'.1.symm
  refine ⟨G.adjMatrix ℤ, ?_, ?_, ?_, ?_⟩
  · first
    | exact G.isSymm_adjMatrix
    | exact Matrix.IsSymm.ext (fun i j => by simp [SimpleGraph.adjMatrix_apply, G.adj_comm])
  · intro i j
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  · intro i
    simp [SimpleGraph.adjMatrix_apply]
  · intro i j
    have hM := congrFun (congrFun (hsrg.matrix_eq (α := ℤ)) i) j
    rw [sq] at hM
    rw [Matrix.add_apply, hM]
    simp only [Matrix.add_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply]
    · by_cases ha : G.Adj i j <;>
        simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply,
          SimpleGraph.compl_adj, hij, ha]
