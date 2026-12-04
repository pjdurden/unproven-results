-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A 56-regular graph on 3192 vertices with no triangle and no 4-cycle. -/
def Result : Prop :=
  ∃ (H : SimpleGraph (Fin 3192)) (_ : DecidableRel H.Adj),
    H.IsRegularOfDegree 56 ∧
    (∀ a b c : Fin 3192, H.Adj a b → H.Adj b c → H.Adj c a → False) ∧
    (∀ u w₁ v w₂ : Fin 3192, u ≠ v → w₁ ≠ w₂ →
      H.Adj u w₁ → H.Adj w₁ v → H.Adj v w₂ → H.Adj w₂ u → False)

-- @@ Proof
open SimpleGraph

lemma five_le_of_cycle {V : Type*} {G : SimpleGraph V} (h : G.girth = 5) {a : V}
    {w : G.Walk a a} (hw : w.IsCycle) : 5 ≤ w.length := by
  have h1 : G.egirth ≤ (w.length : ℕ∞) := hw.egirth_le_length
  have h2 : G.egirth ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
  have h3 : ((G.egirth.toNat : ℕ) : ℕ∞) = G.egirth := ENat.natCast_toNat h2
  have h4 : ((G.egirth.toNat : ℕ) : ℕ∞) ≤ (w.length : ℕ∞) := by rw [h3]; exact h1
  have h5 : G.egirth.toNat ≤ w.length := by exact_mod_cast h4
  have h6 : G.girth = G.egirth.toNat := rfl
  omega

lemma no_triangle {V : Type*} {G : SimpleGraph V} (h : G.girth = 5) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have nab := G.ne_of_adj hab
  have nbc := G.ne_of_adj hbc
  have nca := G.ne_of_adj hca
  have hw : (Walk.cons hab (Walk.cons hbc (Walk.cons hca (Walk.nil : G.Walk a a)))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.cons_isPath_iff, Walk.IsPath.nil, nab, nbc, nca, nab.symm, nbc.symm, nca.symm]
    · simp [Sym2.eq_iff, nab, nbc, nca, nab.symm, nbc.symm, nca.symm]
  have hl := five_le_of_cycle h hw
  simp only [Walk.length_cons, Walk.length_nil] at hl
  omega

lemma no_square {V : Type*} {G : SimpleGraph V} (h : G.girth = 5) {u w₁ v w₂ : V}
    (huv : u ≠ v) (hw : w₁ ≠ w₂) (h1 : G.Adj u w₁) (h2 : G.Adj w₁ v) (h3 : G.Adj v w₂)
    (h4 : G.Adj w₂ u) : False := by
  have n1 := G.ne_of_adj h1
  have n2 := G.ne_of_adj h2
  have n3 := G.ne_of_adj h3
  have n4 := G.ne_of_adj h4
  have hc : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3
      (Walk.cons h4 (Walk.nil : G.Walk u u))))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.cons_isPath_iff, Walk.IsPath.nil, huv, hw, n1, n2, n3, n4, huv.symm,
        hw.symm, n1.symm, n2.symm, n3.symm, n4.symm]
    · simp [Sym2.eq_iff, huv, hw, n1, n2, n3, n4, huv.symm, hw.symm, n1.symm, n2.symm,
        n3.symm, n4.symm]
  have hl := five_le_of_cycle h hc
  simp only [Walk.length_cons, Walk.length_nil] at hl
  omega

lemma exists_common {V : Type*} {G : SimpleGraph V} (hd : G.diam = 2) {v x : V}
    (hvx : x ≠ v) (hna : ¬ G.Adj v x) : ∃ c, G.Adj v c ∧ G.Adj c x := by
  have hne : G.ediam ≠ ⊤ := by
    first
      | exact SimpleGraph.ediam_ne_top_of_diam_ne_zero (by omega)
      | (intro htop
         have h0 : G.diam = 0 := by simp [SimpleGraph.diam, htop]
         omega)
  have hconn : G.Preconnected := by
    first
      | (haveI : Nonempty V := ⟨v⟩
         exact (SimpleGraph.connected_of_ediam_ne_top hne).preconnected)
      | exact SimpleGraph.preconnected_of_ediam_ne_top hne
  have hex : ∃ p : G.Walk v x, p.length = G.dist v x :=
    SimpleGraph.Reachable.exists_walk_length_eq_dist (hconn v x)
  obtain ⟨w, hw⟩ := hex
  have hle : G.dist v x ≤ G.diam := SimpleGraph.dist_le_diam hne
  rw [hd, ← hw] at hle
  clear hw
  cases w with
  | nil => exact absurd rfl hvx
  | cons h1 w' =>
    cases w' with
    | nil => exact absurd h1 hna
    | cons h2 w'' =>
      cases w'' with
      | nil => exact ⟨_, h1, h2⟩
      | cons h3 w''' =>
        simp only [Walk.length_cons] at hle
        omega

lemma far_degree {G : SimpleGraph (Fin 3250)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hg : G.girth = 5) (hd : G.diam = 2) {v x : Fin 3250}
    (hxv : x ≠ v) (hna : ¬ G.Adj v x) :
    ((G.neighborFinset x).filter (fun y => y ≠ v ∧ ¬ G.Adj v y)).card = 56 := by
  have hdeg : (G.neighborFinset x).card = 57 := by
    rw [card_neighborFinset_eq_degree]; exact hreg x
  obtain ⟨c, hvc, hcx⟩ := exists_common hd hxv hna
  have hcmem : c ∈ G.neighborFinset x := (mem_neighborFinset G x c).2 hcx.symm
  have heq : (G.neighborFinset x).filter (fun y => y ≠ v ∧ ¬ G.Adj v y)
      = (G.neighborFinset x).erase c := by
    ext y
    rw [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨hy, _, hnv⟩
      refine ⟨?_, hy⟩
      intro h
      apply hnv
      rw [h]
      exact hvc
    · rintro ⟨hyc, hy⟩
      refine ⟨hy, ?_, ?_⟩
      · intro h
        rw [h] at hy
        exact hna hy.symm
      · intro hvy
        exact no_square hg hxv.symm hyc hvy hy.symm hcx.symm hvc.symm
  rw [heq, Finset.card_erase_of_mem hcmem, hdeg]

lemma card_far {G : SimpleGraph (Fin 3250)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (v : Fin 3250) :
    (insert v (G.neighborFinset v))ᶜ.card = 3192 := by
  have hv : v ∉ G.neighborFinset v := by simp
  have h3 : (insert v (G.neighborFinset v)).card = 58 := by
    first
      | rw [Finset.card_insert_of_notMem hv]
      | rw [Finset.card_insert_of_not_mem hv]
      | rw [Finset.card_insert_eq_ite, if_neg hv]
    rw [card_neighborFinset_eq_degree, hreg v]
  rw [Finset.card_compl, h3, Fintype.card_fin]

lemma key {G : SimpleGraph (Fin 3250)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hg : G.girth = 5) (hd : G.diam = 2) (v : Fin 3250) :
    Result := by
  let S : Finset (Fin 3250) := (insert v (G.neighborFinset v))ᶜ
  have memS : ∀ y, y ∈ S ↔ (y ≠ v ∧ ¬ G.Adj v y) := by
    intro y
    show y ∈ (insert v (G.neighborFinset v))ᶜ ↔ _
    rw [Finset.mem_compl, Finset.mem_insert, mem_neighborFinset]
    tauto
  have hcard : Fintype.card S = 3192 := by
    rw [Fintype.card_coe]
    exact card_far hreg v
  let e : Fin 3192 ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let g : Fin 3192 → Fin 3250 := fun b => (e b).1
  have hgp : ∀ b, g b ≠ v ∧ ¬ G.Adj v (g b) := fun b => (memS _).1 (e b).2
  have hginj : Function.Injective g := fun b c h => e.injective (Subtype.ext h)
  have hgsurj : ∀ y, y ≠ v ∧ ¬ G.Adj v y → ∃ b, g b = y := by
    intro y hy
    refine ⟨e.symm ⟨y, (memS y).2 hy⟩, ?_⟩
    show (e (e.symm ⟨y, (memS y).2 hy⟩)).1 = y
    rw [Equiv.apply_symm_apply]
  let H : SimpleGraph (Fin 3192) := SimpleGraph.comap g G
  have hH : ∀ a b, H.Adj a b ↔ G.Adj (g a) (g b) := fun a b => Iff.rfl
  letI hdec : DecidableRel H.Adj := fun a b => decidable_of_iff _ (hH a b).symm
  unfold Result
  refine ⟨H, hdec, ?_, ?_, ?_⟩
  · intro a
    rw [← card_neighborFinset_eq_degree]
    have hmap : (H.neighborFinset a).map ⟨g, hginj⟩
        = (G.neighborFinset (g a)).filter (fun y => y ≠ v ∧ ¬ G.Adj v y) := by
      ext y
      rw [Finset.mem_map, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨b, hb, hby⟩
        have hb' : H.Adj a b := (mem_neighborFinset H a b).1 hb
        have hby' : g b = y := hby
        rw [← hby']
        exact ⟨(hH a b).1 hb', hgp b⟩
      · rintro ⟨hy, hp⟩
        obtain ⟨b, hb⟩ := hgsurj y hp
        refine ⟨b, ?_, hb⟩
        rw [mem_neighborFinset]
        rw [← hb] at hy
        exact (hH a b).2 hy
    rw [← Finset.card_map ⟨g, hginj⟩, hmap]
    exact far_degree hreg hg hd (hgp a).1 (hgp a).2
  · intro a b c h1 h2 h3
    exact no_triangle hg ((hH a b).1 h1) ((hH b c).1 h2) ((hH c a).1 h3)
  · intro u w₁ x w₂ hux hw h1 h2 h3 h4
    exact no_square hg (fun h => hux (hginj h)) (fun h => hw (hginj h))
      ((hH _ _).1 h1) ((hH _ _).1 h2) ((hH _ _).1 h3) ((hH _ _).1 h4)

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  obtain ⟨G, inst, hreg, hg, hd⟩ := hH
  exact key hreg hg hd 0
