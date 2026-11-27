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