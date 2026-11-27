-- @@ Hyp
/-- A family of sets is union-closed if the union of any two members is a member. -/
def UnionClosed {α : Type} (F : Set (Set α)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F

/-- Frankl's union-closed sets conjecture: every finite (nonempty) union-closed family of
sets, other than the family consisting only of the empty set, has an element belonging to
at least half of the members of the family. -/
def Hypothesis : Prop :=
  ∀ (α : Type) (F : Set (Set α)),
    F.Finite → F.Nonempty → F ≠ {(∅ : Set α)} → UnionClosed F →
      ∃ a : α, F.ncard ≤ 2 * Set.ncard {S : Set α | S ∈ F ∧ a ∈ S}

-- @@ Stmt
/-- `S` is a maximal independent set of `G`: no two vertices of `S` are adjacent, and every
vertex outside `S` has a neighbour in `S`. -/
def IsMaxIndep {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ ∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u

/-- `v` lies in at most half of the maximal independent sets of `G`. -/
def Rare {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  2 * Set.ncard {S : Set V | IsMaxIndep G S ∧ v ∈ S} ≤ Set.ncard {S : Set V | IsMaxIndep G S}

/-- Every finite graph with an edge has an edge both of whose ends are rare. -/
def Result : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∃ u v, G.Adj u v) → ∃ u v, G.Adj u v ∧ Rare G u ∧ Rare G v

-- @@ Proof
lemma rare_or {V : Type} [Finite V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    Rare G u ∨ Rare G v := by
  have hd : Disjoint {S : Set V | IsMaxIndep G S ∧ u ∈ S}
      {S : Set V | IsMaxIndep G S ∧ v ∈ S} := by
    rw [Set.disjoint_left]
    rintro S ⟨hS, hu⟩ ⟨_, hv⟩
    exact hS.1 u hu v hv h
  have h1 := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  have h2 : Set.ncard ({S : Set V | IsMaxIndep G S ∧ u ∈ S} ∪
      {S : Set V | IsMaxIndep G S ∧ v ∈ S}) ≤ Set.ncard {S : Set V | IsMaxIndep G S} := by
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro S (hS | hS)
    · exact hS.1
    · exact hS.1
  unfold Rare
  omega

lemma mis_subset {V : Type} (G : SimpleGraph V) (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → (P u ↔ ¬ P v)) (S T : Set V)
    (hS : IsMaxIndep G S) (hT : IsMaxIndep G T)
    (h : ∀ v, P v → (v ∈ S ↔ v ∈ T)) : S ⊆ T := by
  intro v hv
  by_contra hvT
  by_cases hp : P v
  · exact hvT ((h v hp).1 hv)
  · obtain ⟨u, hu, ha⟩ := hT.2 v hvT
    have pu : P u := by
      by_contra hn
      exact hp ((hP v u ha).2 hn)
    exact hS.1 v hv u ((h u pu).2 hu) ha

def miss {V : Type} (P : V → Prop) (S : Set V) : Set V := {v | P v ∧ v ∉ S}

lemma miss_union {V : Type} (G : SimpleGraph V) (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → (P u ↔ ¬ P v)) (S T : Set V)
    (hS : IsMaxIndep G S) (hT : IsMaxIndep G T) :
    ∃ U, IsMaxIndep G U ∧ miss P U = miss P S ∪ miss P T := by
  refine ⟨{v | (P v ∧ v ∈ S ∧ v ∈ T) ∨
    (¬ P v ∧ ∀ u, G.Adj v u → ¬ (u ∈ S ∧ u ∈ T))}, ?_, ?_⟩
  · constructor
    · intro u hu v hv ha
      rcases hu with ⟨pu, hu1, hu2⟩ | ⟨pu, hu1⟩
      · rcases hv with ⟨pv, _, _⟩ | ⟨pv, hv1⟩
        · exact (hP u v ha).1 pu pv
        · exact hv1 u ha.symm ⟨hu1, hu2⟩
      · rcases hv with ⟨pv, hv1, hv2⟩ | ⟨pv, hv1⟩
        · exact hu1 v ha ⟨hv1, hv2⟩
        · exact pu ((hP u v ha).2 pv)
    · intro v hv
      by_cases pv : P v
      · by_cases hvS : v ∈ S
        · have hvT : v ∉ T := fun h => hv (Or.inl ⟨pv, hvS, h⟩)
          obtain ⟨w, hw, ha⟩ := hT.2 v hvT
          exact ⟨w, Or.inr ⟨(hP v w ha).1 pv, fun x hx h => hT.1 w hw x h.2 hx⟩, ha⟩
        · obtain ⟨w, hw, ha⟩ := hS.2 v hvS
          exact ⟨w, Or.inr ⟨(hP v w ha).1 pv, fun x hx h => hS.1 w hw x h.1 hx⟩, ha⟩
      · have hex : ∃ u, G.Adj v u ∧ u ∈ S ∧ u ∈ T := by
          by_contra hn
          exact hv (Or.inr ⟨pv, fun u hu h => hn ⟨u, hu, h⟩⟩)
        obtain ⟨u, ha, hs, ht⟩ := hex
        have pu : P u := by
          by_contra hn
          exact pv ((hP v u ha).2 hn)
        exact ⟨u, Or.inl ⟨pu, hs, ht⟩, ha⟩
  · ext v
    change (P v ∧ ¬ ((P v ∧ v ∈ S ∧ v ∈ T) ∨
      (¬ P v ∧ ∀ u, G.Adj v u → ¬ (u ∈ S ∧ u ∈ T)))) ↔
      ((P v ∧ v ∉ S) ∨ (P v ∧ v ∉ T))
    generalize (∀ u, G.Adj v u → ¬ (u ∈ S ∧ u ∈ T)) = q
    tauto

lemma exists_rare (H : Hypothesis) {V : Type} [Finite V] (G : SimpleGraph V) (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → (P u ↔ ¬ P v)) (he : ∃ u v, G.Adj u v) :
    ∃ v, P v ∧ Rare G v := by
  obtain ⟨u0, v0, h0⟩ := he
  obtain ⟨w, w', hw, pw⟩ : ∃ w w', G.Adj w w' ∧ P w := by
    by_cases p : P u0
    · exact ⟨u0, v0, h0, p⟩
    · refine ⟨v0, u0, h0.symm, ?_⟩
      by_contra hn
      exact p ((hP _ _ h0).2 hn)
  obtain ⟨S1, hS1, hwS1⟩ : ∃ S1, IsMaxIndep G S1 ∧ w ∉ S1 := by
    refine ⟨{v | ¬ P v ∨ ∀ u, ¬ G.Adj v u}, ?_, ?_⟩
    · constructor
      · intro u hu v hv ha
        rcases hu with hu | hu
        · rcases hv with hv | hv
          · exact hu ((hP u v ha).2 hv)
          · exact hv u ha.symm
        · exact hu v ha
      · intro v hv
        have hv1 : P v := by
          by_contra hn
          exact hv (Or.inl hn)
        have hv2 : ∃ u, G.Adj v u := by
          by_contra hn
          exact hv (Or.inr (fun u hu => hn ⟨u, hu⟩))
        obtain ⟨u, hu⟩ := hv2
        exact ⟨u, Or.inl ((hP v u hu).1 hv1), hu⟩
    · intro h
      rcases h with h | h
      · exact h pw
      · exact h w' hw
  have hm : S1 ∈ {S : Set V | IsMaxIndep G S} := hS1
  have inj : Set.InjOn (miss P) {S : Set V | IsMaxIndep G S} := by
    intro S hS T hT h
    have key : ∀ v, P v → (v ∈ S ↔ v ∈ T) := by
      intro v pv
      have h4 : (P v ∧ v ∉ S) ↔ (P v ∧ v ∉ T) := Set.ext_iff.1 h v
      tauto
    exact Set.Subset.antisymm (mis_subset G P hP S T hS hT key)
      (mis_subset G P hP T S hT hS (fun v pv => (key v pv).symm))
  have hne : miss P '' {S : Set V | IsMaxIndep G S} ≠ {(∅ : Set V)} := by
    intro h
    have h1 : miss P S1 ∈ ({(∅ : Set V)} : Set (Set V)) := by
      rw [← h]
      exact Set.mem_image_of_mem _ hm
    have h2 : miss P S1 = ∅ := Set.mem_singleton_iff.1 h1
    have h3 : w ∈ miss P S1 := ⟨pw, hwS1⟩
    rw [h2] at h3
    exact h3
  have huc : UnionClosed (miss P '' {S : Set V | IsMaxIndep G S}) := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    obtain ⟨U, hU, hUe⟩ := miss_union G P hP S T hS hT
    exact ⟨U, hU, hUe⟩
  obtain ⟨a, ha⟩ := H V (miss P '' {S : Set V | IsMaxIndep G S}) (Set.toFinite _)
    ⟨miss P S1, Set.mem_image_of_mem _ hm⟩ hne huc
  have hc : Set.ncard {S : Set V | IsMaxIndep G S} ≤
      (miss P '' {S : Set V | IsMaxIndep G S}).ncard := by
    refine Set.ncard_le_ncard_of_injOn (miss P) ?_ inj (Set.toFinite _)
    intro S hS
    exact Set.mem_image_of_mem _ hS
  have hsub : {T : Set V | T ∈ miss P '' {S : Set V | IsMaxIndep G S} ∧ a ∈ T} ⊆
      miss P '' {S : Set V | IsMaxIndep G S ∧ (P a ∧ a ∉ S)} := by
    rintro _ ⟨⟨S, hS, rfl⟩, h⟩
    exact ⟨S, ⟨hS, h⟩, rfl⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (miss P '' {S : Set V | IsMaxIndep G S ∧ (P a ∧ a ∉ S)}).ncard ≤
      Set.ncard {S : Set V | IsMaxIndep G S ∧ (P a ∧ a ∉ S)} :=
    Set.ncard_image_le (Set.toFinite _)
  have hpos : 0 < Set.ncard {S : Set V | IsMaxIndep G S} :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨S1, hm⟩
  have pa : P a := by
    by_contra hn
    have h5 : {S : Set V | IsMaxIndep G S ∧ (P a ∧ a ∉ S)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro S ⟨_, h, _⟩
      exact hn h
    have h6 : Set.ncard {S : Set V | IsMaxIndep G S ∧ (P a ∧ a ∉ S)} = 0 := by
      rw [h5]
      exact Set.ncard_empty _
    omega
  refine ⟨a, pa, ?_⟩
  have hd : Disjoint {S : Set V | IsMaxIndep G S ∧ a ∈ S}
      {S : Set V | IsMaxIndep G S ∧ (P a ∧ a ∉ S)} := by
    rw [Set.disjoint_left]
    rintro S ⟨_, h⟩ ⟨_, _, h'⟩
    exact h' h
  have h3 := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  have h4 : Set.ncard ({S : Set V | IsMaxIndep G S ∧ a ∈ S} ∪
      {S : Set V | IsMaxIndep G S ∧ (P a ∧ a ∉ S)}) ≤
      Set.ncard {S : Set V | IsMaxIndep G S} := by
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro S (hS | hS)
    · exact hS.1
    · exact hS.1
  unfold Rare
  omega

theorem main : Hypothesis → Result := by
  intro H V inst G he
  by_contra hn
  have hP : ∀ u v, G.Adj u v → (¬ Rare G u ↔ ¬ ¬ Rare G v) := by
    intro u v h
    constructor
    · intro hu hv
      exact hv ((rare_or G h).resolve_left hu)
    · intro hv hu
      exact hv (fun hv' => hn ⟨u, v, h, hu, hv'⟩)
  obtain ⟨v, h1, h2⟩ := exists_rare H G (fun v => ¬ Rare G v) hP he
  exact h1 h2

/-! The converse. -/

def incGraph {α β : Type} (F : Set (Set α)) (r : β → α) : SimpleGraph (↥F ⊕ β) :=
  SimpleGraph.fromRel (fun x y => ∃ (S : ↥F) (b : β), x = Sum.inl S ∧ y = Sum.inr b ∧ r b ∈ S.1)

lemma adj_lr {α β : Type} {F : Set (Set α)} {r : β → α} {S : ↥F} {b : β} :
    (incGraph F r).Adj (Sum.inl S) (Sum.inr b) ↔ r b ∈ S.1 := by
  unfold incGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨S', b', h1, h2, h⟩ | ⟨S', b', h1, h2, h⟩⟩
    · cases h1
      cases h2
      exact h
    · cases h1
  · intro h
    exact ⟨Sum.inl_ne_inr, Or.inl ⟨S, b, rfl, rfl, h⟩⟩

lemma not_ll {α β : Type} {F : Set (Set α)} {r : β → α} {S T : ↥F} :
    ¬ (incGraph F r).Adj (Sum.inl S) (Sum.inl T) := by
  unfold incGraph
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨_, ⟨S', b', h1, h2, h⟩ | ⟨S', b', h1, h2, h⟩⟩
  · cases h2
  · cases h2

lemma not_rr {α β : Type} {F : Set (Set α)} {r : β → α} {b c : β} :
    ¬ (incGraph F r).Adj (Sum.inr b) (Sum.inr c) := by
  unfold incGraph
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨_, ⟨S', b', h1, h2, h⟩ | ⟨S', b', h1, h2, h⟩⟩
  · cases h1
  · cases h1

lemma inc_colour {α β : Type} (F : Set (Set α)) (r : β → α) :
    ∀ u v, (incGraph F r).Adj u v → (Sum.isRight u = true ↔ ¬ Sum.isRight v = true) := by
  rintro (S | b) (T | c) h
  · exact (not_ll h).elim
  · simp
  · simp
  · exact (not_rr h).elim

lemma union_fin {α : Type} {F : Set (Set α)} (hU : UnionClosed F) (X0 : Set α) (h0 : X0 ∈ F)
    (s : Finset (Set α)) :
    (∀ X ∈ s, X ∈ F) → ∃ Z ∈ F, ∀ a, a ∈ Z ↔ (a ∈ X0 ∨ ∃ X ∈ s, a ∈ X) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact ⟨X0, h0, fun a => by simp⟩
  · intro X t _ ih hs
    obtain ⟨Z, hZ, h⟩ := ih (fun Y hY => hs Y (Finset.mem_insert_of_mem hY))
    refine ⟨X ∪ Z, hU X (hs X (Finset.mem_insert_self X t)) Z hZ, fun a => ?_⟩
    rw [Set.mem_union, h a]
    constructor
    · rintro (h1 | h1 | ⟨Y, hY, h1⟩)
      · exact Or.inr ⟨X, Finset.mem_insert_self X t, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Y, Finset.mem_insert_of_mem hY, h1⟩
    · rintro (h1 | ⟨Y, hY, h1⟩)
      · exact Or.inr (Or.inl h1)
      · rcases Finset.mem_insert.1 hY with hYX | hY'
        · exact Or.inl (hYX ▸ h1)
        · exact Or.inr (Or.inr ⟨Y, hY', h1⟩)

def down {α β : Type} (F : Set (Set α)) (r : β → α) (X : Set α) : Set (↥F ⊕ β) :=
  {x | Sum.elim (fun S : ↥F => S.1 ⊆ X) (fun b => r b ∉ X) x}

lemma down_mis {α β : Type} (F : Set (Set α)) (r : β → α)
    (hr : ∀ a, ∃ b, ∀ S ∈ F, (r b ∈ S ↔ a ∈ S)) (X : Set α) (hX : X ∈ F) :
    IsMaxIndep (incGraph F r) (down F r X) := by
  constructor
  · rintro (S | b) hS (T | c) hT h
    · exact not_ll h
    · have hS' : S.1 ⊆ X := hS
      have hT' : r c ∉ X := hT
      exact hT' (hS' (adj_lr.1 h))
    · have hT' : T.1 ⊆ X := hT
      have hS' : r b ∉ X := hS
      exact hS' (hT' (adj_lr.1 h.symm))
    · exact not_rr h
  · rintro (S | b) hx
    · have hx' : ¬ S.1 ⊆ X := hx
      obtain ⟨a, haS, haX⟩ := Set.not_subset.1 hx'
      obtain ⟨b, hb⟩ := hr a
      have h1 : r b ∉ X := fun h => haX ((hb X hX).1 h)
      exact ⟨Sum.inr b, h1, adj_lr.2 ((hb S.1 S.2).2 haS)⟩
    · have hx' : r b ∈ X := by
        by_contra h
        exact hx h
      have h1 : (Sum.inl ⟨X, hX⟩ : ↥F ⊕ β) ∈ down F r X := Set.Subset.refl X
      have h2 : (incGraph F r).Adj (Sum.inl ⟨X, hX⟩) (Sum.inr b) := adj_lr.2 hx'
      exact ⟨Sum.inl ⟨X, hX⟩, h1, h2.symm⟩

lemma down_inj {α β : Type} (F : Set (Set α)) (r : β → α) : Set.InjOn (down F r) F := by
  intro X hX Y hY h
  have h1 : (Sum.inl ⟨X, hX⟩ : ↥F ⊕ β) ∈ down F r X := Set.Subset.refl X
  have h2 : (Sum.inl ⟨Y, hY⟩ : ↥F ⊕ β) ∈ down F r Y := Set.Subset.refl Y
  have h3 : (Sum.inl ⟨X, hX⟩ : ↥F ⊕ β) ∈ down F r Y := (Set.ext_iff.1 h _).1 h1
  have h4 : (Sum.inl ⟨Y, hY⟩ : ↥F ⊕ β) ∈ down F r X := (Set.ext_iff.1 h _).2 h2
  have h5 : X ⊆ Y := h3
  have h6 : Y ⊆ X := h4
  exact Set.Subset.antisymm h5 h6

def join {α β : Type} (F : Set (Set α)) (S : Set (↥F ⊕ β)) : Set α :=
  {a | ∃ T : ↥F, (Sum.inl T : ↥F ⊕ β) ∈ S ∧ a ∈ T.1}

lemma join_key {α β : Type} (F : Set (Set α)) (r : β → α) (S : Set (↥F ⊕ β))
    (hS : IsMaxIndep (incGraph F r) S) (c : β) :
    r c ∈ join F S ↔ (Sum.inr c : ↥F ⊕ β) ∉ S := by
  constructor
  · rintro ⟨T, hT, hc⟩ h
    exact hS.1 _ hT _ h (adj_lr.2 hc)
  · intro h
    obtain ⟨u, hu, ha⟩ := hS.2 _ h
    rcases u with T | d
    · exact ⟨T, hu, adj_lr.1 ha.symm⟩
    · exact (not_rr ha).elim

lemma join_mem {α β : Type} (F : Set (Set α)) (hfin : F.Finite) (hU : UnionClosed F)
    (S : Set (↥F ⊕ β)) (T0 : ↥F) (hT0 : (Sum.inl T0 : ↥F ⊕ β) ∈ S) : join F S ∈ F := by
  have hA : {X : Set α | ∃ h : X ∈ F, (Sum.inl ⟨X, h⟩ : ↥F ⊕ β) ∈ S} ⊆ F := by
    rintro X ⟨h, _⟩
    exact h
  have hAf := hfin.subset hA
  obtain ⟨Z, hZ, hz⟩ := union_fin hU T0.1 T0.2 hAf.toFinset
    (fun X hX => hA (hAf.mem_toFinset.1 hX))
  have he : join F S = Z := by
    ext a
    rw [hz a]
    constructor
    · rintro ⟨T, hT, haT⟩
      exact Or.inr ⟨T.1, hAf.mem_toFinset.2 ⟨T.2, hT⟩, haT⟩
    · rintro (h | ⟨X, hX, haX⟩)
      · exact ⟨T0, hT0, h⟩
      · obtain ⟨h, hXS⟩ := hAf.mem_toFinset.1 hX
        exact ⟨⟨X, h⟩, hXS, haX⟩
  rw [he]
  exact hZ

lemma exists_reps {α : Type} (F : Set (Set α)) (hfin : F.Finite) :
    ∃ (β : Type) (_ : Finite β) (r : β → α), ∀ a, ∃ b, ∀ S ∈ F, (r b ∈ S ↔ a ∈ S) := by
  have : Finite ↥F := hfin.to_subtype
  let tr : α → Set ↥F := fun a => {S | a ∈ S.1}
  refine ⟨↥(Set.range tr), inferInstance,
    fun b => Classical.choose (b.2 : ∃ y, tr y = b.1),
    fun a => ⟨⟨tr a, a, rfl⟩, fun S hS => ?_⟩⟩
  have h : tr (Classical.choose (⟨a, rfl⟩ : ∃ y, tr y = tr a)) = tr a :=
    Classical.choose_spec (⟨a, rfl⟩ : ∃ y, tr y = tr a)
  have h2 := Set.ext_iff.1 h ⟨S, hS⟩
  exact h2

theorem reverse : Result → Hypothesis := by
  intro R α F hfin hne hF hU
  have : Finite ↥F := hfin.to_subtype
  obtain ⟨β, hβ, r, hr⟩ := exists_reps F hfin
  obtain ⟨S0, hS0, a0, ha0⟩ : ∃ S ∈ F, ∃ a, a ∈ S := by
    by_contra hn
    apply hF
    obtain ⟨S1, hS1⟩ := hne
    have hall : ∀ S ∈ F, S = ∅ := by
      intro S hS
      by_contra h
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 h
      exact hn ⟨S, hS, a, ha⟩
    have hmem : (∅ : Set α) ∈ F := by
      have h1 := hall S1 hS1
      rw [h1] at hS1
      exact hS1
    ext S
    constructor
    · intro h
      exact Set.mem_singleton_iff.2 (hall S h)
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      exact hmem
  obtain ⟨b0, hb0⟩ := hr a0
  have hedge : ∃ u v, (incGraph F r).Adj u v :=
    ⟨Sum.inl ⟨S0, hS0⟩, Sum.inr b0, adj_lr.2 ((hb0 S0 hS0).2 ha0)⟩
  obtain ⟨u, v, hadj, hu, hv⟩ := R (↥F ⊕ β) (incGraph F r) hedge
  obtain ⟨b, hb⟩ : ∃ b : β, Rare (incGraph F r) (Sum.inr b) := by
    rcases u with S | b
    · rcases v with T | c
      · exact (not_ll hadj).elim
      · exact ⟨c, hv⟩
    · exact ⟨b, hu⟩
  refine ⟨r b, ?_⟩
  have c1 : F.ncard ≤ Set.ncard {S : Set (↥F ⊕ β) | IsMaxIndep (incGraph F r) S} := by
    apply Set.ncard_le_ncard_of_injOn (down F r) _ (down_inj F r) (Set.toFinite _)
    intro X hX
    exact down_mis F r hr X hX
  have hsubF : {X : Set α | X ∈ F ∧ r b ∈ X} ⊆ F := by
    rintro X ⟨h, _⟩
    exact h
  have hfs : Set.Finite {X : Set α | X ∈ F ∧ r b ∈ X} := hfin.subset hsubF
  have c2 : Set.ncard {S : Set (↥F ⊕ β) | IsMaxIndep (incGraph F r) S ∧ Sum.inr b ∉ S} ≤
      Set.ncard {X : Set α | X ∈ F ∧ r b ∈ X} := by
    refine Set.ncard_le_ncard_of_injOn (join F) ?_ ?_ hfs
    · rintro S ⟨hS, hbS⟩
      have hj : r b ∈ join F S := (join_key F r S hS b).2 hbS
      obtain ⟨T0, hT0, _⟩ := id hj
      exact ⟨join_mem F hfin hU S T0 hT0, hj⟩
    · rintro S ⟨hS, _⟩ T ⟨hT, _⟩ h
      have h' : join F S = join F T := h
      have key : ∀ v : ↥F ⊕ β, Sum.isRight v = true → (v ∈ S ↔ v ∈ T) := by
        rintro (X | c) hc
        · simp at hc
        · have k1 := join_key F r S hS c
          have k2 := join_key F r T hT c
          rw [h'] at k1
          exact not_iff_not.1 (k1.symm.trans k2)
      exact Set.Subset.antisymm
        (mis_subset (incGraph F r) (fun v => Sum.isRight v = true) (inc_colour F r)
          S T hS hT key)
        (mis_subset (incGraph F r) (fun v => Sum.isRight v = true) (inc_colour F r)
          T S hT hS (fun v pv => (key v pv).symm))
  have c3 : Set.ncard {S : Set (↥F ⊕ β) | IsMaxIndep (incGraph F r) S} ≤
      Set.ncard ({S : Set (↥F ⊕ β) | IsMaxIndep (incGraph F r) S ∧ Sum.inr b ∈ S} ∪
        {S : Set (↥F ⊕ β) | IsMaxIndep (incGraph F r) S ∧ Sum.inr b ∉ S}) := by
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro S hS
    by_cases h : (Sum.inr b : ↥F ⊕ β) ∈ S
    · exact Or.inl ⟨hS, h⟩
    · exact Or.inr ⟨hS, h⟩
  have c4 := Set.ncard_union_le
    {S : Set (↥F ⊕ β) | IsMaxIndep (incGraph F r) S ∧ Sum.inr b ∈ S}
    {S : Set (↥F ⊕ β) | IsMaxIndep (incGraph F r) S ∧ Sum.inr b ∉ S}
  unfold Rare at hb
  omega
