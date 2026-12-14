-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A 56-regular graph on 3192 vertices with no triangles and no 4-cycles (girth at least 5). -/
def Result : Prop :=
  ∃ (H : SimpleGraph (Fin 3192)) (_ : DecidableRel H.Adj),
    H.IsRegularOfDegree 56 ∧
    (∀ a b c : Fin 3192, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b c d : Fin 3192, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a = c ∨ b = d)

-- @@ Proof
theorem girth_cycle_bound {V : Type*} (G : SimpleGraph V) (hg : G.girth = 5)
    {a : V} (w : G.Walk a a) (hw : w.IsCycle) : 5 ≤ w.length := by
  have h1 : G.egirth ≤ (w.length : ℕ∞) := by
    unfold SimpleGraph.egirth
    exact iInf_le_of_le a (iInf_le_of_le w (iInf_le_of_le hw le_rfl))
  have h2 : G.egirth.toNat = 5 := hg
  generalize G.egirth = e at h1 h2
  induction e using ENat.recTopCoe with
  | top => simp at h2
  | coe m =>
    simp only [ENat.toNat_coe] at h2
    have h3 : m ≤ w.length := by exact_mod_cast h1
    omega

theorem no_triangle {V : Type*} (G : SimpleGraph V) (hg : G.girth = 5)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  have hcyc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hac.symm SimpleGraph.Walk.nil))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    have h1 := hab.ne
    have h2 := hbc.ne
    have h3 := hac.ne
    simp [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff,
      h1, h2, h3, h1.symm, h2.symm, h3.symm] <;> tauto
  have := girth_cycle_bound G hg _ hcyc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

theorem no_square {V : Type*} (G : SimpleGraph V) (hg : G.girth = 5)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra hne
  push_neg at hne
  obtain ⟨hac, hbd⟩ := hne
  have hcyc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil)))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    have h1 := hab.ne
    have h2 := hbc.ne
    have h3 := hcd.ne
    have h4 := hda.ne
    simp [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff,
      h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm, hac, hbd, hac.symm, hbd.symm]
      <;> tauto
  have := girth_cycle_bound G hg _ hcyc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

theorem common_nbr {V : Type*} (G : SimpleGraph V) (hd : G.diam = 2)
    {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) : ∃ w, G.Adj u w ∧ G.Adj w v := by
  have hle : G.edist u v ≤ G.ediam := SimpleGraph.edist_le_ediam
  have h2 : G.ediam.toNat = 2 := hd
  generalize G.ediam = e at hle h2
  induction e using ENat.recTopCoe with
  | top => simp at h2
  | coe m =>
    simp only [ENat.toNat_coe] at h2
    have h3 : G.edist u v < ((3 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hle (by exact_mod_cast (show m < 3 by omega))
    unfold SimpleGraph.edist at h3
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp h3
    have hp' : p.length < 3 := by exact_mod_cast hp
    clear hp h3
    cases p with
    | nil => exact absurd rfl huv
    | cons h1 q =>
      cases q with
      | nil => exact absurd h1 hn
      | cons h2 r =>
        cases r with
        | nil => exact ⟨_, h1, h2⟩
        | cons h4 s =>
          simp only [SimpleGraph.Walk.length_cons] at hp'
          omega

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro hyp
  obtain ⟨G, inst, hreg, hg, hd⟩ := hyp
  obtain ⟨v⟩ : Nonempty (Fin 3250) := ⟨0⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3250), S = (insert v (G.neighborFinset v))ᶜ := ⟨_, rfl⟩
  have hmemS : ∀ x, x ∈ S ↔ x ≠ v ∧ ¬ G.Adj v x := by
    intro x
    rw [hS]
    simp
  have hvN : v ∉ G.neighborFinset v := by simp
  have hcard : S.card = 3192 := by
    have h1 : (insert v (G.neighborFinset v)).card = 58 := by
      have := Finset.card_insert_of_notMem hvN
      have h' : (G.neighborFinset v).card = 57 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hreg v
      omega
    have h2 := Finset.card_compl (insert v (G.neighborFinset v))
    rw [Fintype.card_fin] at h2
    rw [hS]
    omega
  obtain ⟨f, hfinj, hfS, hfsurj⟩ : ∃ f : Fin 3192 → Fin 3250, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ (∀ x ∈ S, ∃ i, f i = x) := by
    let e : Fin 3192 ≃ {x // x ∈ S} := (finCongr hcard.symm).trans S.equivFin.symm
    refine ⟨fun i => (e i).1, fun a b h => e.injective (Subtype.ext h), fun i => (e i).2, ?_⟩
    intro x hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    show (e (e.symm ⟨x, hx⟩)).1 = x
    rw [Equiv.apply_symm_apply]
  obtain ⟨emb, hemb⟩ : ∃ emb : Fin 3192 ↪ Fin 3250, ∀ j, emb j = f j :=
    ⟨⟨f, hfinj⟩, fun _ => rfl⟩
  haveI instH : DecidableRel (SimpleGraph.comap f G).Adj := fun a b => inst (f a) (f b)
  refine ⟨SimpleGraph.comap f G, instH, ?_, ?_, ?_⟩
  · intro i
    have hi := hfS i
    rw [hmemS] at hi
    obtain ⟨hiv, hni⟩ := hi
    obtain ⟨c, hvc, hci⟩ := common_nbr G hd (Ne.symm hiv) hni
    have hcN : c ∈ G.neighborFinset (f i) := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hci.symm
    have key : ((SimpleGraph.comap f G).neighborFinset i).map emb =
        (G.neighborFinset (f i)).erase c := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        SimpleGraph.comap_adj, hemb]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, hj⟩
        intro hjc
        have := hfS j
        rw [hjc, hmemS] at this
        exact this.2 hvc
      · rintro ⟨hxc, hx⟩
        have hxS : x ∈ S := by
          rw [hmemS]
          refine ⟨?_, ?_⟩
          · intro hxv
            rw [hxv] at hx
            exact hni hx.symm
          · intro hvx
            rcases no_square G hg hvx hx.symm hci.symm hvc.symm with h | h
            · exact hiv h.symm
            · exact hxc h
        obtain ⟨j, hj⟩ := hfsurj x hxS
        refine ⟨j, ?_, hj⟩
        rw [hj]
        exact hx
    have h1 := Finset.card_erase_of_mem hcN
    have h2 : (G.neighborFinset (f i)).card = 57 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg (f i)
    have h3 := Finset.card_map (s := (SimpleGraph.comap f G).neighborFinset i) emb
    rw [key] at h3
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    omega
  · intro a b c hab hbc hac
    simp only [SimpleGraph.comap_adj] at hab hbc hac
    exact no_triangle G hg hab hbc hac
  · intro a b c d hab hbc hcd hda
    simp only [SimpleGraph.comap_adj] at hab hbc hcd hda
    rcases no_square G hg hab hbc hcd hda with h | h
    · exact Or.inl (hfinj h)
    · exact Or.inr (hfinj h)
