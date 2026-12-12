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

/-- `G` contains no 4-cycle: any closed walk `a b c d a` along edges repeats a vertex. -/
def NoSquare {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

/-- The girth-5 edge bound `n * sqrt (n - 1) / 2` is attained at `n = 3250`:
some graph on 3250 vertices with no triangles and no 4-cycles has 92625 edges. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧ NoTriangle G ∧ NoSquare G

-- @@ Proof
lemma egirth_eq_five_of_girth {V : Type} {G : SimpleGraph V} (h : G.girth = 5) :
    G.egirth = 5 := by
  have hne : G.egirth ≠ ⊤ := by
    intro ht
    simp [SimpleGraph.girth, ht] at h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = G.egirth := by
    first
    | exact ENat.ne_top_iff_exists.mp hne
    | exact WithTop.ne_top_iff_exists.mp hne
    | exact ⟨G.egirth.toNat, ENat.coe_toNat hne⟩
  rw [SimpleGraph.girth, ← hn] at h
  simp at h
  rw [← hn, h]
  all_goals norm_num

lemma no_short_cycle {V : Type} {G : SimpleGraph V} (h : G.egirth = 5) {a : V}
    (w : G.Walk a a) (hw : w.IsCycle) (hl : w.length ≤ 4) : False := by
  have h1 : G.egirth ≤ (w.length : ℕ∞) := by
    first
    | exact SimpleGraph.egirth_le_length hw
    | (unfold SimpleGraph.egirth
       exact iInf_le_of_le a (iInf_le_of_le w (iInf_le_of_le hw le_rfl)))
  rw [h] at h1
  have h2 : (5 : ℕ) ≤ w.length := by exact_mod_cast h1
  omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, -⟩
  have he := egirth_eq_five_of_girth hg
  refine ⟨G, inst, ?_, ?_, ?_⟩
  · have hsum := G.sum_degrees_eq_twice_card_edges
    have h2 : ∑ v, G.degree v = ∑ _v : Fin 3250, 57 :=
      Finset.sum_congr rfl (fun v _ => hreg v)
    simp at h2
    omega
  · intro a b c hab hbc hca
    apply no_short_cycle he
      (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
        (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil)))
    · rw [SimpleGraph.Walk.cons_isCycle_iff]
      simp [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff,
        hab.ne, hab.ne.symm, hbc.ne, hbc.ne.symm, hca.ne, hca.ne.symm]
    · simp
  · intro a b c d hab hbc hcd hda
    by_contra hcon
    push_neg at hcon
    obtain ⟨hac, hbd⟩ := hcon
    apply no_short_cycle he
      (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
        (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil))))
    · rw [SimpleGraph.Walk.cons_isCycle_iff]
      simp [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff,
        hab.ne, hab.ne.symm, hbc.ne, hbc.ne.symm, hcd.ne, hcd.ne.symm,
        hda.ne, hda.ne.symm, hac, hac.symm, hbd, hbd.symm]
    · simp
