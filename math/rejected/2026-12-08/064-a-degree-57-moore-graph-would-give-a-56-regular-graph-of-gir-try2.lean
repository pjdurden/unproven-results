-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- There is a 56-regular graph on 3192 vertices with no triangles and in which
two distinct vertices never have two distinct common neighbours (no 4-cycles),
i.e. a 56-regular graph of girth at least 5 on 3192 vertices. -/
def Result : Prop :=
  ∃ (H : SimpleGraph (Fin 3192)) (_ : DecidableRel H.Adj),
    H.IsRegularOfDegree 56 ∧
    (∀ a b c : Fin 3192, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b : Fin 3192, a ≠ b → ∀ c d : Fin 3192,
      H.Adj a c → H.Adj c b → H.Adj a d → H.Adj d b → c = d)

-- @@ Proof
open SimpleGraph

lemma wild_toNat_le {e : ℕ∞} {L : ℕ} (h : e ≤ (L : ℕ∞)) : e.toNat ≤ L := by
  cases e using ENat.recTopCoe with
  | top => simp at h
  | coe m => simpa using h

lemma wild_eq_coe {e : ℕ∞} {n : ℕ} (h : e.toNat = n) (hn : n ≠ 0) : e = (n : ℕ∞) := by
  cases e using ENat.recTopCoe with
  | top => simp at h; omega
  | coe m =>
    simp at h
    subst h
    rfl

lemma card_split' {α : Type} [DecidableEq α] (s A B : Finset α) (p : α → Prop)
    (hA : ∀ x, x ∈ A ↔ x ∈ s ∧ p x) (hB : ∀ x, x ∈ B ↔ x ∈ s ∧ ¬ p x) :
    A.card + B.card = s.card := by
  have h1 : A ∪ B = s := by
    ext x
    rw [Finset.mem_union, hA, hB]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hp : p x
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hp⟩
  have h2 : (A ∩ B).card = 0 := by
    rw [Finset.card_eq_zero]
    ext x
    rw [Finset.mem_inter, hA, hB]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact absurd h1 h2
    · intro h
      simp at h
  have h3 := Finset.card_union_add_card_inter A B
  rw [h1, h2] at h3
  omega

lemma cycle_contra {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {a : V}
    (c : G.Walk a a) (hc : c.IsCycle) (hlen : c.length < 5) : False := by
  have h1 : G.egirth ≤ (c.length : ℕ∞) := by
    unfold SimpleGraph.egirth
    exact iInf_le_of_le a (iInf_le_of_le c (iInf_le_of_le hc le_rfl))
  have h2 : G.girth ≤ c.length := wild_toNat_le h1
  omega

lemma no_tri {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : False := by
  have h1 := G.ne_of_adj huv
  have h2 := G.ne_of_adj hvw
  have h3 := G.ne_of_adj huw
  have hc : (Walk.cons huv (Walk.cons hvw (Walk.cons huw.symm Walk.nil))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    refine ⟨?_, ?_⟩ <;> simp [Sym2.eq_iff, h1, h1.symm, h2, h2.symm, h3, h3.symm]
  exact cycle_contra hg _ hc (by simp)

lemma no_sq {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {u v c d : V}
    (huv : u ≠ v) (huc : G.Adj u c) (hcv : G.Adj c v) (hud : G.Adj u d)
    (hdv : G.Adj d v) : c = d := by
  by_contra hcd
  have h1 := G.ne_of_adj huc
  have h2 := G.ne_of_adj hcv
  have h3 := G.ne_of_adj hud
  have h4 := G.ne_of_adj hdv
  have hc : (Walk.cons huc (Walk.cons hcv (Walk.cons hdv.symm
      (Walk.cons hud.symm Walk.nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    refine ⟨?_, ?_⟩ <;> simp [Sym2.eq_iff, huv, huv.symm, hcd, Ne.symm hcd, h1, h1.symm,
      h2, h2.symm, h3, h3.symm, h4, h4.symm]
  exact cycle_contra hg _ hc (by simp)

lemma common_nbr {V : Type} {G : SimpleGraph V} (hd : G.diam = 2) {u v : V}
    (huv : u ≠ v) (hadj : ¬ G.Adj u v) : ∃ w, G.Adj u w ∧ G.Adj w v := by
  have he : G.ediam = ((2 : ℕ) : ℕ∞) :=
    wild_eq_coe (e := G.ediam) (n := 2) hd (by norm_num)
  have hle : G.edist u v ≤ G.ediam := by
    first
      | exact SimpleGraph.edist_le_ediam
      | (unfold SimpleGraph.ediam
         exact le_iSup₂ (f := fun a b => G.edist a b) u v)
  rw [he] at hle
  have h23 : ((2 : ℕ) : ℕ∞) < ((3 : ℕ) : ℕ∞) := by
    first
      | exact_mod_cast (show (2 : ℕ) < 3 by norm_num)
      | exact ENat.coe_lt_coe.mpr (by norm_num)
  have hlt : G.edist u v < ((3 : ℕ) : ℕ∞) := lt_of_le_of_lt hle h23
  unfold SimpleGraph.edist at hlt
  obtain ⟨w, hw⟩ := iInf_lt_iff.mp hlt
  have hw' : w.length < 3 := by
    first
      | exact_mod_cast hw
      | exact ENat.coe_lt_coe.mp hw
  cases w with
  | nil => exact absurd rfl huv
  | cons h1 p =>
    cases p with
    | nil => exact absurd h1 hadj
    | cons h2 q =>
      cases q with
      | nil => exact ⟨_, h1, h2⟩
      | cons h3 r =>
        simp only [SimpleGraph.Walk.length_cons] at hw'
        omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, hd⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 3250), ∀ x, x ∈ T ↔ ¬ G.Adj 0 x :=
    ⟨Finset.univ.filter (fun x => ¬ G.Adj 0 x), by intro x; simp⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3250), ∀ x, x ∈ S ↔ (¬ G.Adj 0 x ∧ ¬ x = 0) :=
    ⟨T.filter (fun x => ¬ x = 0), by intro x; simp [hT]⟩
  have hScard : S.card = 3192 := by
    have h1 := card_split' (Finset.univ : Finset (Fin 3250)) (G.neighborFinset 0) T
      (fun x => G.Adj 0 x) (by intro x; simp) (by intro x; simp [hT])
    have h2 := card_split' T {0} S (fun x => x = 0)
      (by
        intro x
        rw [Finset.mem_singleton, hT]
        constructor
        · rintro rfl
          exact ⟨G.irrefl, rfl⟩
        · intro h
          exact h.2)
      (by intro x; rw [hS, hT])
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq, Finset.card_univ,
      Fintype.card_fin] at h1
    rw [Finset.card_singleton] at h2
    omega
  obtain ⟨f, hinj, hmem, hsurj⟩ : ∃ f : Fin 3192 → Fin 3250, Function.Injective f ∧
      (∀ a, f a ∈ S) ∧ (∀ x ∈ S, ∃ a, f a = x) := by
    let e : Fin 3192 ≃ S :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hScard)).symm
    refine ⟨fun a => (e a).1, fun a b h => e.injective (Subtype.ext h), fun a => (e a).2, ?_⟩
    intro x hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    first
      | simp
      | (show (e (e.symm ⟨x, hx⟩)).1 = x
         rw [Equiv.apply_symm_apply])
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin 3192), ∀ a b, H.Adj a b ↔ G.Adj (f a) (f b) :=
    ⟨G.comap f, fun a b => Iff.rfl⟩
  letI dec : DecidableRel H.Adj := fun a b => decidable_of_iff _ (hH a b).symm
  refine ⟨H, dec, ?_, ?_, ?_⟩
  · intro a
    have hxS := hmem a
    rw [hS] at hxS
    obtain ⟨c, hac, hc0⟩ := common_nbr hd hxS.2 (fun h => hxS.1 h.symm)
    obtain ⟨emb, hemb⟩ : ∃ emb : Fin 3192 ↪ Fin 3250, ∀ b, emb b = f b :=
      ⟨⟨f, hinj⟩, fun b => rfl⟩
    have hA : ∀ y, y ∈ ({c} : Finset (Fin 3250)) ↔
        y ∈ G.neighborFinset (f a) ∧ G.Adj 0 y := by
      intro y
      rw [Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro rfl
        exact ⟨hac, hc0.symm⟩
      · rintro ⟨h1, h2⟩
        exact (no_sq hg hxS.2 hac hc0 h1 h2.symm).symm
    have hB : ∀ y, y ∈ (H.neighborFinset a).map emb ↔
        y ∈ G.neighborFinset (f a) ∧ ¬ G.Adj 0 y := by
      intro y
      rw [Finset.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hb
        have hbS := hmem b
        rw [hS] at hbS
        rw [hemb, SimpleGraph.mem_neighborFinset]
        exact ⟨(hH a b).1 hb, hbS.1⟩
      · rintro ⟨hy, hy0⟩
        rw [SimpleGraph.mem_neighborFinset] at hy
        have hyS : y ∈ S := by
          rw [hS]
          refine ⟨hy0, ?_⟩
          rintro rfl
          exact hxS.1 hy.symm
        obtain ⟨b, rfl⟩ := hsurj y hyS
        refine ⟨b, ?_, hemb b⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact (hH a b).2 hy
    have hsplit := card_split' (G.neighborFinset (f a)) {c} ((H.neighborFinset a).map emb)
      (fun y => G.Adj 0 y) hA hB
    have hG57 : (G.neighborFinset (f a)).card = 57 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg.degree_eq _
    rw [Finset.card_singleton, Finset.card_map, hG57] at hsplit
    have hcard : (H.neighborFinset a).card = 56 := by omega
    first
      | exact hcard
      | (rw [← SimpleGraph.card_neighborFinset_eq_degree]
         exact hcard)
  · intro a b c h1 h2 h3
    exact no_tri hg ((hH a b).1 h1) ((hH b c).1 h2) ((hH a c).1 h3)
  · intro a b hab c d h1 h2 h3 h4
    exact hinj (no_sq hg (fun h => hab (hinj h)) ((hH a c).1 h1) ((hH c b).1 h2)
      ((hH a d).1 h3) ((hH d b).1 h4))
