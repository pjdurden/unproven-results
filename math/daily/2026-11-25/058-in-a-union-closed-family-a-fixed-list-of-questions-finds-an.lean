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
/-- The number of questions asked when we go through the list in order, asking of each
element whether it belongs to `S`, and stop at the first positive answer
(or at the end of the list). -/
def questions {α : Type} [DecidableEq α] : List α → Finset α → ℕ
  | [], _ => 0
  | a :: l, S => if a ∈ S then 1 else 1 + questions l S

/-- For every nonempty finite union-closed family of nonempty finite sets there is a fixed
list of elements which meets every member, and for which the average number of questions
needed to find an element of a uniformly random member is less than two. -/
def Result : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    F.Nonempty → ∅ ∉ F → (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) →
      ∃ l : List α, (∀ S ∈ F, ∃ a ∈ l, a ∈ S) ∧
        ∑ S ∈ F, questions l S < 2 * F.card

-- @@ Proof
lemma ncard_coe_aux {β : Type} (E : Finset β) : (E : Set β).ncard = E.card := by
  first
    | exact Set.ncard_coe_finset E
    | exact Set.ncard_coe_Finset E
    | simp

lemma frankl (h : Hypothesis) {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (hne : F.Nonempty) (h0 : ∅ ∉ F) (hU : ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) :
    ∃ a : α, F.card ≤ 2 * (F.filter (fun S => a ∈ S)).card := by
  have hc : ∀ E : Finset (Finset α),
      ((fun S : Finset α => (S : Set α)) '' (E : Set (Finset α))).ncard = E.card := by
    intro E
    have h1 : ((fun S : Finset α => (S : Set α)) '' (E : Set (Finset α))).ncard
        = (E : Set (Finset α)).ncard :=
      Set.ncard_image_of_injective _ Finset.coe_injective
    exact h1.trans (ncard_coe_aux E)
  have hset : ∀ a : α,
      {T : Set α | T ∈ ((fun S : Finset α => (S : Set α)) '' (F : Set (Finset α))) ∧ a ∈ T}
        = (fun S : Finset α => (S : Set α)) ''
            ((F.filter (fun S => a ∈ S) : Finset (Finset α)) : Set (Finset α)) := by
    intro a
    ext T
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, ha⟩
      have hS' : S ∈ F := Finset.mem_coe.1 hS
      have ha' : a ∈ S := Finset.mem_coe.1 ha
      exact ⟨S, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hS', ha'⟩), rfl⟩
    · rintro ⟨S, hS, rfl⟩
      have hS' := Finset.mem_filter.1 (Finset.mem_coe.1 hS)
      exact ⟨⟨S, Finset.mem_coe.2 hS'.1, rfl⟩, Finset.mem_coe.2 hS'.2⟩
  have hfin : ((fun S : Finset α => (S : Set α)) '' (F : Set (Finset α))).Finite :=
    F.finite_toSet.image _
  have hnon : ((fun S : Finset α => (S : Set α)) '' (F : Set (Finset α))).Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨(S : Set α), S, Finset.mem_coe.2 hS, rfl⟩
  have hnt : ((fun S : Finset α => (S : Set α)) '' (F : Set (Finset α)))
      ≠ {(∅ : Set α)} := by
    intro hG
    obtain ⟨S, hS⟩ := hne
    have h1 : (S : Set α) ∈
        ((fun S : Finset α => (S : Set α)) '' (F : Set (Finset α))) :=
      ⟨S, Finset.mem_coe.2 hS, rfl⟩
    rw [hG] at h1
    have h2 : S = ∅ := Finset.coe_eq_empty.1 (Set.mem_singleton_iff.1 h1)
    rw [h2] at hS
    exact h0 hS
  have huc : UnionClosed ((fun S : Finset α => (S : Set α)) '' (F : Set (Finset α))) := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ⟨S ∪ T, Finset.mem_coe.2 (hU S (Finset.mem_coe.1 hS) T (Finset.mem_coe.1 hT)),
      Finset.coe_union S T⟩
  obtain ⟨a, ha⟩ := h α _ hfin hnon hnt huc
  refine ⟨a, ?_⟩
  rw [hset a, hc F, hc (F.filter (fun S => a ∈ S))] at ha
  exact ha

lemma card_split {α : Type} [DecidableEq α] (F : Finset (Finset α)) (a : α) :
    (F.filter (fun S => a ∈ S)).card + (F.filter (fun S => ¬ a ∈ S)).card = F.card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact Finset.sum_filter_add_sum_filter_not F _ _

lemma total_cons {α : Type} [DecidableEq α] (F : Finset (Finset α)) (a : α) (l : List α) :
    ∑ S ∈ F, questions (a :: l) S
      = F.card + ∑ S ∈ F.filter (fun S => ¬ a ∈ S), questions l S := by
  have e1 : ∑ S ∈ F.filter (fun S => a ∈ S), questions (a :: l) S
      + ∑ S ∈ F.filter (fun S => ¬ a ∈ S), questions (a :: l) S
      = ∑ S ∈ F, questions (a :: l) S :=
    Finset.sum_filter_add_sum_filter_not F _ _
  have e2 : ∑ S ∈ F.filter (fun S => a ∈ S), questions (a :: l) S
      = (F.filter (fun S => a ∈ S)).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro S hS
    have hS' : a ∈ S := (Finset.mem_filter.1 hS).2
    simp [questions, hS']
  have e3 : ∑ S ∈ F.filter (fun S => ¬ a ∈ S), questions (a :: l) S
      = (F.filter (fun S => ¬ a ∈ S)).card
        + ∑ S ∈ F.filter (fun S => ¬ a ∈ S), questions l S := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hS' : ¬ a ∈ S := (Finset.mem_filter.1 hS).2
    simp [questions, hS']
  rw [← e1, e2, e3, ← card_split F a, add_assoc]

lemma core (h : Hypothesis) {α : Type} [DecidableEq α] :
    ∀ n : ℕ, ∀ F : Finset (Finset α), F.card = n → F.Nonempty → ∅ ∉ F →
      (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) →
      ∃ l : List α, (∀ S ∈ F, ∃ a ∈ l, a ∈ S) ∧
        ∑ S ∈ F, questions l S < 2 * F.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hne h0 hU
    obtain ⟨a, ha⟩ := frankl h F hne h0 hU
    have hsplit := card_split F a
    have hpos : 0 < F.card := Finset.card_pos.2 hne
    rcases (F.filter (fun S => ¬ a ∈ S)).eq_empty_or_nonempty with he | hne'
    · refine ⟨[a], ?_, ?_⟩
      · intro S hS
        by_contra hno
        have hmem : S ∈ F.filter (fun S => ¬ a ∈ S) :=
          Finset.mem_filter.2 ⟨hS, fun h' => hno ⟨a, by simp, h'⟩⟩
        rw [he] at hmem
        simp at hmem
      · rw [total_cons, he, Finset.sum_empty]
        omega
    · have hlt : (F.filter (fun S => ¬ a ∈ S)).card < n := by omega
      have h0' : ∅ ∉ F.filter (fun S => ¬ a ∈ S) :=
        fun hm => h0 (Finset.mem_filter.1 hm).1
      have hU' : ∀ S ∈ F.filter (fun S => ¬ a ∈ S),
          ∀ T ∈ F.filter (fun S => ¬ a ∈ S), S ∪ T ∈ F.filter (fun S => ¬ a ∈ S) := by
        intro S hS T hT
        have hS' := Finset.mem_filter.1 hS
        have hT' := Finset.mem_filter.1 hT
        refine Finset.mem_filter.2 ⟨hU S hS'.1 T hT'.1, ?_⟩
        intro hm
        rcases Finset.mem_union.1 hm with h1 | h1
        · exact hS'.2 h1
        · exact hT'.2 h1
      obtain ⟨l, hl, hs⟩ := ih _ hlt _ rfl hne' h0' hU'
      refine ⟨a :: l, ?_, ?_⟩
      · intro S hS
        by_cases haS : a ∈ S
        · exact ⟨a, by simp, haS⟩
        · obtain ⟨b, hb, hbS⟩ := hl S (Finset.mem_filter.2 ⟨hS, haS⟩)
          exact ⟨b, List.mem_cons_of_mem _ hb, hbS⟩
      · rw [total_cons]
        omega

theorem main : Hypothesis → Result := by
  intro h α _ F hne h0 hU
  exact core h F.card F rfl hne h0 hU
