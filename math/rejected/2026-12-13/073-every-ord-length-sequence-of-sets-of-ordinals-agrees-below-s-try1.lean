-- @@ Hyp
/-- Relation symbols: a single one, of arity two. -/
inductive BinRel : ℕ → Type
  | rel : BinRel 2

/-- The first-order language with one binary relation symbol and no function symbols. -/
def binLang : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := BinRel

/-- A set-sized structure carrying one binary relation. -/
structure BinStr : Type 1 where
  carrier : Type
  str : binLang.Structure carrier

instance (A : BinStr) : binLang.Structure A.carrier := A.str

/-- Vopenka's principle: every class of binary-relation structures that is not
set-sized has two distinct members, one of which elementarily embeds in the other. -/
def Hypothesis : Prop :=
  ∀ S : Set BinStr, ¬ Small.{0} (↥S) →
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)

-- @@ Stmt
def Result : Prop :=
  ∀ F : Ordinal.{0} → Set Ordinal.{0},
    ∃ x x' : Ordinal.{0}, x ≠ 0 ∧ (∀ y < x, Order.succ y < x) ∧ x < x' ∧
      ∀ y < x, (y ∈ F x ↔ y ∈ F x')

-- @@ Proof
def vG (F : Ordinal.{0} → Set Ordinal.{0}) (x y : Ordinal.{0}) : Prop :=
  (y < x ∧ ∃ z, y = Order.succ z ∧ z ∈ F x) ∨
  (x < y ∧ ((x = 0 ∧ Order.succ 0 < y) ∨ (x ≠ 0 ∧ y = Order.succ x)))

def vRel (F : Ordinal.{0} → Set Ordinal.{0}) (γ x y : Ordinal.{0}) : Prop :=
  (x = y ∧ (x = 0 ∨ x = γ)) ∨ vG F x y

lemma ord_zero_le (o : Ordinal.{0}) : 0 ≤ o := by
  first
  | exact zero_le o
  | exact Ordinal.zero_le o
  | exact bot_le

lemma succ_ne_zero' (z : Ordinal.{0}) : Order.succ z ≠ 0 := by
  intro h
  have h1 := Order.lt_succ z
  rw [h] at h1
  exact lt_irrefl _ (lt_of_lt_of_le h1 (ord_zero_le z))

lemma vRel_self {F : Ordinal.{0} → Set Ordinal.{0}} {γ x : Ordinal.{0}} :
    vRel F γ x x ↔ (x = 0 ∨ x = γ) := by
  unfold vRel vG
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
  · intro h
    exact Or.inl ⟨rfl, h⟩

lemma vRel_lt_left {F : Ordinal.{0} → Set Ordinal.{0}} {γ x y : Ordinal.{0}} (hyx : y < x) :
    vRel F γ x y ↔ ∃ z, y = Order.succ z ∧ z ∈ F x := by
  unfold vRel vG
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h hyx.ne'
    · exact h
    · exact absurd (h.trans hyx) (lt_irrefl _)
  · intro h
    exact Or.inr (Or.inl ⟨hyx, h⟩)

lemma vRel_lt_right {F : Ordinal.{0} → Set Ordinal.{0}} {γ x y : Ordinal.{0}} (hxy : x < y) :
    vRel F γ x y ↔ ((x = 0 ∧ Order.succ 0 < y) ∨ (x ≠ 0 ∧ y = Order.succ x)) := by
  unfold vRel vG
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h hxy.ne
    · exact absurd (h.trans hxy) (lt_irrefl _)
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨hxy, h⟩)

lemma core (F : Ordinal.{0} → Set Ordinal.{0}) {γA γB : Ordinal.{0}}
    (hsA : Order.succ 0 < γA) (hsB : Order.succ 0 < γB) (hne : γA ≠ γB)
    (j : Set.Iic γA → Set.Iic γB) (hj : Function.Injective j)
    (hrel : ∀ p q, vRel F γB (j p).1 (j q).1 ↔ vRel F γA p.1 q.1) :
    ∃ x x' : Ordinal.{0}, x ≠ 0 ∧ (∀ y < x, Order.succ y < x) ∧ x < x' ∧
      ∀ y < x, (y ∈ F x ↔ y ∈ F x') := by
  have hA0 : (0 : Ordinal.{0}) < γA := (Order.lt_succ (0 : Ordinal.{0})).trans hsA
  have hB0 : (0 : Ordinal.{0}) < γB := (Order.lt_succ (0 : Ordinal.{0})).trans hsB
  let zA : Set.Iic γA := ⟨0, Set.mem_Iic.2 hA0.le⟩
  let tA : Set.Iic γA := ⟨γA, Set.mem_Iic.2 (le_refl γA)⟩
  have hzt : zA ≠ tA := fun h => hA0.ne (congrArg Subtype.val h)
  have loopB : ∀ p : Set.Iic γA, (p.1 = 0 ∨ p.1 = γA) → ((j p).1 = 0 ∨ (j p).1 = γB) :=
    fun p hp => vRel_self.1 ((hrel p p).2 (vRel_self.2 hp))
  have hz := loopB zA (Or.inl rfl)
  have ht := loopB tA (Or.inr rfl)
  have hjne : (j zA).1 ≠ (j tA).1 := fun h => hzt (hj (Subtype.ext h))
  have hrel0 : vRel F γB (j zA).1 (j tA).1 :=
    (hrel zA tA).2 ((vRel_lt_right hA0).2 (Or.inl ⟨rfl, hsA⟩))
  have hj0 : (j zA).1 = 0 := by
    rcases hz with h | h
    · exact h
    · exfalso
      have ht0 : (j tA).1 = 0 := by
        rcases ht with h' | h'
        · exact h'
        · exact absurd (h.trans h'.symm) hjne
      rw [h, ht0] at hrel0
      obtain ⟨z, hz', -⟩ := (vRel_lt_left hB0).1 hrel0
      exact succ_ne_zero' z hz'.symm
  have hjt : (j tA).1 = γB := by
    rcases ht with h | h
    · exact absurd (hj0.trans h.symm) hjne
    · exact h
  have hmoved : ({x : Ordinal.{0} | ∃ h : x ≤ γA, (j ⟨x, h⟩).1 ≠ x}).Nonempty :=
    ⟨γA, show ∃ h : γA ≤ γA, (j ⟨γA, h⟩).1 ≠ γA from
      ⟨le_refl γA, fun h => hne (hjt.symm.trans h).symm⟩⟩
  obtain ⟨κ, hκS, hmin⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min
    {x : Ordinal.{0} | ∃ h : x ≤ γA, (j ⟨x, h⟩).1 ≠ x} hmoved
  obtain ⟨hκle, hκm⟩ := hκS
  have fix : ∀ y (hy : y < κ), (j ⟨y, (hy.trans_le hκle).le⟩).1 = y := by
    intro y hy
    by_contra hc
    exact hmin y (show ∃ h : y ≤ γA, (j ⟨y, h⟩).1 ≠ y from ⟨_, hc⟩) hy
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hκm hj0
  obtain ⟨k', hk'⟩ : ∃ k', (j ⟨κ, hκle⟩).1 = k' := ⟨_, rfl⟩
  have hlt : κ < k' := by
    by_contra hc
    have hle : k' ≤ κ := not_lt.1 hc
    rcases hle.lt_or_eq with h | h
    · have e : j ⟨k', (h.trans_le hκle).le⟩ = j ⟨κ, hκle⟩ :=
        Subtype.ext ((fix k' h).trans hk'.symm)
      exact absurd (congrArg Subtype.val (hj e)) h.ne
    · exact hκm (hk'.trans h)
  have hsucc : ∀ y < κ, Order.succ y < κ := by
    intro y hy
    by_contra hc
    have hκeq : κ = Order.succ y := le_antisymm (not_lt.1 hc) (Order.succ_le_of_lt hy)
    have hT := hrel ⟨y, (hy.trans_le hκle).le⟩ ⟨κ, hκle⟩
    dsimp only at hT
    rw [fix y hy, hk', vRel_lt_right (hy.trans hlt), vRel_lt_right hy] at hT
    by_cases hy0 : y = 0
    · subst hy0
      rcases hT.1 (Or.inl ⟨rfl, by rw [← hκeq]; exact hlt⟩) with ⟨-, h⟩ | ⟨h, -⟩
      · rw [hκeq] at h
        exact lt_irrefl _ h
      · exact h rfl
    · rcases hT.2 (Or.inr ⟨hy0, hκeq⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact hy0 h
      · exact hlt.ne (hκeq.trans h.symm)
  have hagree : ∀ y < κ, (y ∈ F κ ↔ y ∈ F k') := by
    intro y hy
    have hs := hsucc y hy
    have hT := hrel ⟨κ, hκle⟩ ⟨Order.succ y, (hs.trans_le hκle).le⟩
    dsimp only at hT
    rw [hk', fix (Order.succ y) hs, vRel_lt_left (hs.trans hlt), vRel_lt_left hs] at hT
    constructor
    · intro h
      obtain ⟨z, hz, hzF⟩ := hT.2 ⟨y, rfl, h⟩
      rwa [Order.succ_injective hz]
    · intro h
      obtain ⟨z, hz, hzF⟩ := hT.1 ⟨y, rfl, h⟩
      rwa [Order.succ_injective hz]
  exact ⟨κ, k', hκ0, hsucc, hlt, hagree⟩

instance smallIic (γ : Ordinal.{0}) : Small.{0} (Set.Iic γ) := by
  first
  | exact inferInstance
  | exact Ordinal.bddAbove_iff_small.1 bddAbove_Iic
  | exact (Ordinal.bddAbove_iff_small).mp bddAbove_Iic

def eqv (γ : Ordinal.{0}) : Set.Iic γ ≃ Shrink.{0} (Set.Iic γ) := equivShrink _

def toOrd (γ : Ordinal.{0}) (a : Shrink.{0} (Set.Iic γ)) : Ordinal.{0} :=
  ((eqv γ).symm a).1

def vStr (F : Ordinal.{0} → Set Ordinal.{0}) (γ : Ordinal.{0}) :
    binLang.Structure (Shrink.{0} (Set.Iic γ)) where
  funMap := fun {n} f _ => Empty.elim (f : Empty)
  RelMap := fun {n} _ v =>
    ∃ h : 1 < n, vRel F γ (toOrd γ (v ⟨0, by omega⟩)) (toOrd γ (v ⟨1, h⟩))

def topOf (α : Ordinal.{0}) : Ordinal.{0} := Order.succ (Order.succ α)

def mkStr (F : Ordinal.{0} → Set Ordinal.{0}) (α : Ordinal.{0}) : BinStr :=
  ⟨Shrink.{0} (Set.Iic (topOf α)), vStr F (topOf α)⟩

lemma succ_zero_lt_top (α : Ordinal.{0}) : Order.succ 0 < topOf α :=
  lt_of_le_of_lt (Order.succ_le_succ (ord_zero_le α)) (Order.lt_succ _)

lemma relMap_iff (F : Ordinal.{0} → Set Ordinal.{0}) (α : Ordinal.{0})
    (v : Fin 2 → (mkStr F α).carrier) :
    FirstOrder.Language.Structure.RelMap (L := binLang) (M := (mkStr F α).carrier) (n := 2)
      BinRel.rel v ↔ vRel F (topOf α) (toOrd (topOf α) (v 0)) (toOrd (topOf α) (v 1)) := by
  constructor
  · intro hh
    obtain ⟨_, h⟩ := (show ∃ hh : 1 < 2, vRel F (topOf α) (toOrd (topOf α) (v ⟨0, by omega⟩))
      (toOrd (topOf α) (v ⟨1, hh⟩)) from hh)
    exact h
  · intro h
    exact (show ∃ hh : 1 < 2, vRel F (topOf α) (toOrd (topOf α) (v ⟨0, by omega⟩))
      (toOrd (topOf α) (v ⟨1, hh⟩)) from ⟨by norm_num, h⟩)

lemma transfer (F : Ordinal.{0} → Set Ordinal.{0}) (α β : Ordinal.{0})
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (mkStr F α).carrier (mkStr F β).carrier)
    (a b : (mkStr F α).carrier) :
    vRel F (topOf β) (toOrd (topOf β) (φ a)) (toOrd (topOf β) (φ b)) ↔
      vRel F (topOf α) (toOrd (topOf α) a) (toOrd (topOf α) b) := by
  have h := φ.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]
  exact (relMap_iff F β _).symm.trans (h.trans (relMap_iff F α _))

lemma fromEmb (F : Ordinal.{0} → Set Ordinal.{0}) (α β : Ordinal.{0}) (hne : α ≠ β)
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (mkStr F α).carrier (mkStr F β).carrier) :
    ∃ x x' : Ordinal.{0}, x ≠ 0 ∧ (∀ y < x, Order.succ y < x) ∧ x < x' ∧
      ∀ y < x, (y ∈ F x ↔ y ∈ F x') := by
  refine core F (γA := topOf α) (γB := topOf β) (succ_zero_lt_top α) (succ_zero_lt_top β) ?_
    (fun p => (eqv (topOf β)).symm (φ (eqv (topOf α) p))) ?_ ?_
  · intro h
    exact hne (Order.succ_injective (Order.succ_injective h))
  · intro p q hpq
    exact (eqv (topOf α)).injective (φ.injective ((eqv (topOf β)).symm.injective hpq))
  · intro p q
    have := transfer F α β φ (eqv (topOf α) p) (eqv (topOf α) q)
    simpa only [toOrd, Equiv.symm_apply_apply] using this

theorem main : Hypothesis → Result := by
  intro hV F
  by_contra hR
  have hinj : Function.Injective (mkStr F) := by
    intro α β h
    by_contra hne
    apply hR
    have key : ∀ B : BinStr, mkStr F α = B →
        Nonempty (FirstOrder.Language.ElementaryEmbedding binLang (mkStr F α).carrier B.carrier) := by
      rintro B rfl
      first
      | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang _⟩
      | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl _⟩
      | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl⟩
    obtain ⟨φ⟩ := key _ h
    exact fromEmb F α β hne φ
  have hns : ¬ Small.{0} (↥(Set.range (mkStr F))) := by
    intro hs
    have hsm : Small.{0} Ordinal.{0} :=
      small_of_injective (f := Set.rangeFactorization (mkStr F))
        (fun a b hab => hinj (congrArg Subtype.val hab))
    first
    | exact not_small_ordinal.{0, 0} hsm
    | exact not_small_ordinal hsm
    | exact Ordinal.not_small_ordinal hsm
  obtain ⟨A, ⟨α, rfl⟩, B, ⟨β, rfl⟩, hAB, ⟨φ⟩⟩ := hV _ hns
  exact hR (fromEmb F α β (fun h => hAB (by rw [h])) φ)
