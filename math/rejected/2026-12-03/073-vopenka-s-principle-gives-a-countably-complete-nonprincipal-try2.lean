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
/-- Some set carries a nonprincipal ultrafilter on which every function to ℕ is
constant on a large set, i.e. a countably complete nonprincipal ultrafilter
(equivalently, a measurable cardinal exists). -/
def Result : Prop :=
  ∃ X : Type, ∃ U : Ultrafilter X, (∀ x : X, ({x} : Set X) ∉ U) ∧
    ∀ g : X → ℕ, ∃ n : ℕ, g ⁻¹' {n} ∈ U

-- @@ Proof
open FirstOrder FirstOrder.Language

/-- Points of `W` together with fibre markers `(n, g)` standing for `g ⁻¹' {n}`. -/
abbrev Car (W : Type) : Type := W ⊕ (ℕ × (W → ℕ))

def carRel (W : Type) : Car W → Car W → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl y, Sum.inr p => p.2 y = p.1
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr p, Sum.inr q => p = q ∨ (q.2 = p.2 ∧ q.1 = p.1 + 1)

def relCar (W : Type) : ∀ {n : ℕ}, BinRel n → (Fin n → Car W) → Prop
  | _, BinRel.rel, xs => carRel W (xs 0) (xs 1)

instance carStr (W : Type) : binLang.Structure (Car W) where
  funMap := fun f => Empty.elim f
  RelMap := fun r xs => relCar W r xs

def strOf (W : Type) : BinStr := ⟨Car W, carStr W⟩

def bigClass : Set BinStr := Set.range fun κ : Cardinal.{0} => strOf κ.out

theorem bigClass_not_small : ¬ Small.{0} (↥bigClass) := by
  intro hs
  haveI := hs
  let e := equivShrink.{0} ↥bigClass
  let F : Shrink.{0} ↥bigClass → Cardinal.{0} := fun i => Cardinal.mk (e.symm i).1.carrier
  have hb : ∀ A : ↥bigClass, Cardinal.mk A.1.carrier ≤ Cardinal.sum F := by
    intro A
    have h := Cardinal.le_sum F (e A)
    have hF : F (e A) = Cardinal.mk A.1.carrier := by
      simp only [F, Equiv.symm_apply_apply]
    rw [hF] at h
    exact h
  have hA : strOf (2 ^ Cardinal.sum F : Cardinal.{0}).out ∈ bigClass :=
    Set.mem_range_self (f := fun κ : Cardinal.{0} => strOf κ.out) (2 ^ Cardinal.sum F)
  have h1 : Cardinal.mk (Car (2 ^ Cardinal.sum F : Cardinal.{0}).out) ≤ Cardinal.sum F :=
    hb ⟨_, hA⟩
  have h2 : (2 ^ Cardinal.sum F : Cardinal.{0}) ≤
      Cardinal.mk (Car (2 ^ Cardinal.sum F : Cardinal.{0}).out) := by
    calc (2 ^ Cardinal.sum F : Cardinal.{0})
        = Cardinal.mk (2 ^ Cardinal.sum F : Cardinal.{0}).out := (Cardinal.mk_out _).symm
      _ ≤ Cardinal.mk (Car (2 ^ Cardinal.sum F : Cardinal.{0}).out) :=
          Cardinal.mk_le_of_injective Sum.inl_injective
  exact absurd (h2.trans h1) (not_le.2 (Cardinal.cantor _))

/-! Formulas -/

def rr {α : Type} {n : ℕ} (t₁ t₂ : binLang.Term (α ⊕ Fin n)) : binLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (BinRel.rel : binLang.Relations 2) t₁ t₂

def bv {k : ℕ} : binLang.Term (Fin k ⊕ Fin 1) := Term.var (Sum.inr 0)

def fv {k : ℕ} (i : Fin k) : binLang.Term (Fin k ⊕ Fin 1) := Term.var (Sum.inl i)

theorem realize_rr {W : Type} {α : Type} {n : ℕ} (t₁ t₂ : binLang.Term (α ⊕ Fin n))
    (v : α → Car W) (xs : Fin n → Car W) :
    (rr t₁ t₂).Realize v xs ↔
      carRel W (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  first
  | exact Iff.rfl
  | (simp only [rr, BoundedFormula.realize_rel₂]; exact Iff.rfl)

theorem realize_bv {W : Type} {k : ℕ} (v : Fin k → Car W) (xs : Fin 0 → Car W) (x : Car W) :
    Term.realize (Sum.elim v (Fin.snoc xs x)) (bv : binLang.Term (Fin k ⊕ Fin 1)) = x := by
  first
  | rfl
  | exact Fin.snoc_last (α := fun _ => Car W) xs x
  | simp [bv, Fin.snoc]

theorem realize_fv {W : Type} {k : ℕ} (i : Fin k) (v : Fin k → Car W) (xs : Fin 1 → Car W) :
    Term.realize (Sum.elim v xs) (fv i : binLang.Term (Fin k ⊕ Fin 1)) = v i := rfl

/-- `∀ x, R x v₀ → R x x → x = v₀`: the marker `v₀` has no other predecessor. -/
def startF : binLang.Formula (Fin 1) :=
  BoundedFormula.all ((rr bv (fv 0)).imp ((rr bv bv).imp (Term.bdEqual bv (fv 0))))

/-- `∀ z, ¬ R z z → ¬ R z v₀`: the fibre `v₀` is empty. -/
def emptyF : binLang.Formula (Fin 1) :=
  BoundedFormula.all ((rr bv bv).not.imp (rr bv (fv 0)).not)

/-- `∀ z, ¬ R z z → R z v₁ → R z v₂ → R z v₀`. -/
def andF : binLang.Formula (Fin 3) :=
  BoundedFormula.all ((rr bv bv).not.imp ((rr bv (fv 1)).imp ((rr bv (fv 2)).imp (rr bv (fv 0)))))

/-- `∀ z, ¬ R z z → R z v₀ → z = v₁`. -/
def singF : binLang.Formula (Fin 2) :=
  BoundedFormula.all ((rr bv bv).not.imp ((rr bv (fv 0)).imp (Term.bdEqual bv (fv 1))))

theorem real_start {W : Type} (v : Fin 1 → Car W) :
    startF.Realize v ↔ ∀ x : Car W, carRel W x (v 0) → carRel W x x → x = v 0 := by
  first
  | exact Iff.rfl
  | simp only [startF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, realize_rr, realize_bv, realize_fv]

theorem real_empty {W : Type} (v : Fin 1 → Car W) :
    emptyF.Realize v ↔ ∀ z : Car W, ¬ carRel W z z → ¬ carRel W z (v 0) := by
  first
  | exact Iff.rfl
  | simp only [emptyF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, realize_rr, realize_bv, realize_fv]

theorem real_and {W : Type} (v : Fin 3 → Car W) :
    andF.Realize v ↔ ∀ z : Car W, ¬ carRel W z z → carRel W z (v 1) → carRel W z (v 2) →
      carRel W z (v 0) := by
  first
  | exact Iff.rfl
  | simp only [andF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, realize_rr, realize_bv, realize_fv]

theorem real_sing {W : Type} (v : Fin 2 → Car W) :
    singF.Realize v ↔ ∀ z : Car W, ¬ carRel W z z → carRel W z (v 0) → z = v 1 := by
  first
  | exact Iff.rfl
  | simp only [singF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_rr, realize_bv,
      realize_fv]

/-! The embedding -/

theorem atom {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z)) (x y : Car Y) :
    carRel Z (f x) (f y) ↔ carRel Y x y := by
  first
  | exact f.map_rel (BinRel.rel : binLang.Relations 2) ![x, y]
  | exact f.toEmbedding.map_rel (BinRel.rel : binLang.Relations 2) ![x, y]
  | exact f.map_formula (rr (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) :
      binLang.Formula (Fin 2)) ![x, y]

theorem img_inl {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z)) (y : Y) :
    ∃ z : Z, f (Sum.inl y) = Sum.inl z := by
  rcases h : f (Sum.inl y) with z | q
  · exact ⟨z, by first | rfl | exact h⟩
  · exfalso
    have hl : carRel Z (f (Sum.inl y)) (f (Sum.inl y)) := by
      rw [h]; exact Or.inl rfl
    exact (atom f (Sum.inl y) (Sum.inl y)).1 hl

theorem img_inr {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z))
    (p : ℕ × (Y → ℕ)) : ∃ q : ℕ × (Z → ℕ), f (Sum.inr p) = Sum.inr q := by
  rcases h : f (Sum.inr p) with z | q
  · exfalso
    have hl : carRel Z (f (Sum.inr p)) (f (Sum.inr p)) :=
      (atom f (Sum.inr p) (Sum.inr p)).2 (Or.inl rfl)
    rw [h] at hl
    exact hl
  · exact ⟨q, by first | rfl | exact h⟩

theorem start_zero {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z)) (g : Y → ℕ)
    (q : ℕ × (Z → ℕ)) (hq : f (Sum.inr (0, g)) = Sum.inr q) : q.1 = 0 := by
  have hA : startF.Realize (fun _ : Fin 1 => (Sum.inr (0, g) : Car Y)) := by
    refine (real_start _).2 ?_
    intro x hx hxx
    rcases x with y | r
    · exact (hxx : False).elim
    · have hx' : r = (0, g) ∨ (g = r.2 ∧ 0 = r.1 + 1) := hx
      rcases hx' with e | ⟨_, e⟩
      · subst e
        rfl
      · omega
  have hB : ∀ x : Car Z, carRel Z x (f (Sum.inr (0, g))) → carRel Z x x →
      x = f (Sum.inr (0, g)) :=
    (real_start _).1 ((f.map_formula startF _).2 hA)
  rw [hq] at hB
  obtain ⟨k, h⟩ := q
  cases k with
  | zero => rfl
  | succ k =>
    exfalso
    have e1 := hB (Sum.inr (k, h)) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
    have e2 : k = k + 1 := congrArg Prod.fst (Sum.inr_injective e1)
    omega

theorem fib_img {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z)) (g : Y → ℕ) :
    ∃ h : Z → ℕ, ∀ n : ℕ, f (Sum.inr (n, g)) = Sum.inr (n, h) := by
  obtain ⟨q, hq⟩ := img_inr f (0, g)
  have hq0 := start_zero f g q hq
  refine ⟨q.2, fun n => ?_⟩
  induction n with
  | zero =>
    rw [hq]
    obtain ⟨k, h⟩ := q
    have hk : k = 0 := hq0
    subst hk
    rfl
  | succ n ih =>
    obtain ⟨r, hr⟩ := img_inr f (n + 1, g)
    have hR : carRel Z (f (Sum.inr (n, g))) (f (Sum.inr (n + 1, g))) :=
      (atom f (Sum.inr (n, g)) (Sum.inr (n + 1, g))).2 (Or.inr ⟨rfl, rfl⟩)
    rw [ih, hr] at hR
    have hR' : (n, q.2) = r ∨ (r.2 = q.2 ∧ r.1 = n + 1) := hR
    rcases hR' with e | ⟨e2, e1⟩
    · exfalso
      have e3 : f (Sum.inr (n, g)) = f (Sum.inr (n + 1, g)) := by rw [ih, hr, e]
      have e4 : n = n + 1 := congrArg Prod.fst (Sum.inr_injective (f.injective e3))
      omega
    · rw [hr]
      obtain ⟨r1, r2⟩ := r
      have e1' : r1 = n + 1 := e1
      have e2' : r2 = q.2 := e2
      subst e1' e2'
      rfl

theorem card_le_of_emb {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z)) :
    Cardinal.mk Y ≤ Cardinal.mk Z := by
  choose jY hjY using img_inl f
  refine Cardinal.mk_le_of_injective (f := jY) ?_
  intro y y' h
  have e : f (Sum.inl y) = f (Sum.inl y') := by rw [hjY, hjY, h]
  exact Sum.inl_injective (f.injective e)

theorem card_ge_of_surj {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z))
    (hs : ∀ z : Z, ∃ y : Y, f (Sum.inl y) = Sum.inl z) : Cardinal.mk Z ≤ Cardinal.mk Y := by
  choose s hs' using hs
  refine Cardinal.mk_le_of_injective (f := s) ?_
  intro z z' h
  have e : (Sum.inl z : Car Z) = Sum.inl z' := by rw [← hs' z, ← hs' z', h]
  exact Sum.inl_injective e

/-! The derived ultrafilter -/

theorem pair_inj {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) : a = c ∧ b = d := by
  have h' := congrArg Nat.unpair h
  rw [Nat.unpair_pair, Nat.unpair_pair] at h'
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

def typeFilter {Y Z : Type} (hat : (Y → ℕ) → (Z → ℕ)) (a : Z)
    (P2 : ∀ (g g₁ g₂ : Y → ℕ) (n n₁ n₂ : ℕ), (∀ y, g₁ y = n₁ → g₂ y = n₂ → g y = n) →
      hat g₁ a = n₁ → hat g₂ a = n₂ → hat g a = n) : Filter Y where
  sets := {S | ∃ g : Y → ℕ, g ⁻¹' {hat g a} ⊆ S}
  univ_sets := ⟨fun _ => 0, Set.subset_univ _⟩
  sets_of_superset := by
    intro S T hS hST
    obtain ⟨g, hg⟩ := hS
    exact ⟨g, Set.Subset.trans hg hST⟩
  inter_sets := by
    intro S T hS hT
    obtain ⟨g₁, h₁⟩ := hS
    obtain ⟨g₂, h₂⟩ := hT
    refine ⟨fun y => Nat.pair (g₁ y) (g₂ y), ?_⟩
    have key : hat (fun y => Nat.pair (g₁ y) (g₂ y)) a = Nat.pair (hat g₁ a) (hat g₂ a) :=
      P2 _ g₁ g₂ _ (hat g₁ a) (hat g₂ a)
        (fun y e1 e2 => by
          show Nat.pair (g₁ y) (g₂ y) = _
          rw [e1, e2]) rfl rfl
    intro y hy
    have hy0 : Nat.pair (g₁ y) (g₂ y) = hat (fun y => Nat.pair (g₁ y) (g₂ y)) a := hy
    have hy1 := pair_inj (hy0.trans key)
    exact ⟨h₁ (show y ∈ g₁ ⁻¹' {hat g₁ a} from hy1.1),
      h₂ (show y ∈ g₂ ⁻¹' {hat g₂ a} from hy1.2)⟩

theorem result_of_data {Y Z : Type} (jY : Y → Z) (hat : (Y → ℕ) → (Z → ℕ)) (a : Z)
    (P0 : ∀ (g : Y → ℕ) (n : ℕ), (∀ y, g y ≠ n) → hat g a ≠ n)
    (P2 : ∀ (g g₁ g₂ : Y → ℕ) (n n₁ n₂ : ℕ), (∀ y, g₁ y = n₁ → g₂ y = n₂ → g y = n) →
      hat g₁ a = n₁ → hat g₂ a = n₂ → hat g a = n)
    (P4 : ∀ (g : Y → ℕ) (n : ℕ) (y : Y), (∀ z, g z = n → z = y) → hat g a = n → a = jY y)
    (Pa : ∀ y, jY y ≠ a) : Result := by
  classical
  have hmem : ∀ S, S ∈ typeFilter hat a P2 ↔ ∃ g : Y → ℕ, g ⁻¹' {hat g a} ⊆ S :=
    fun S => Iff.rfl
  have hempty : (∅ : Set Y) ∉ typeFilter hat a P2 := by
    intro h
    obtain ⟨g, hg⟩ := (hmem ∅).1 h
    refine P0 g (hat g a) (fun y hy => ?_) rfl
    have := hg (show y ∈ g ⁻¹' {hat g a} from hy)
    simp at this
  have hultra : ∀ S : Set Y, S ∈ typeFilter hat a P2 ∨ Sᶜ ∈ typeFilter hat a P2 := by
    intro S
    let g : Y → ℕ := fun y => if y ∈ S then 1 else 0
    by_cases h1 : hat g a = 1
    · left
      refine (hmem S).2 ⟨g, ?_⟩
      intro y hy
      have hy' : (if y ∈ S then 1 else 0) = hat g a := hy
      by_contra hyS
      rw [if_neg hyS, h1] at hy'
      omega
    · right
      refine (hmem Sᶜ).2 ⟨g, ?_⟩
      intro y hy
      have hy' : (if y ∈ S then 1 else 0) = hat g a := hy
      show y ∉ S
      intro hyS
      rw [if_pos hyS] at hy'
      exact h1 hy'.symm
  have hnot : ∀ S : Set Y, S ∈ typeFilter hat a P2 → Sᶜ ∈ typeFilter hat a P2 → False := by
    intro S h1 h2
    apply hempty
    have h3 := Filter.inter_mem h1 h2
    rwa [Set.inter_compl_self] at h3
  have hcompl : ∀ S : Set Y, Sᶜ ∉ typeFilter hat a P2 ↔ S ∈ typeFilter hat a P2 :=
    fun S => ⟨fun h => (hultra S).resolve_right h, fun h h' => hnot S h h'⟩
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter Y, ∀ S, S ∈ U ↔ S ∈ typeFilter hat a P2 := by
    first
    | exact ⟨Ultrafilter.ofComplNotMemIff (typeFilter hat a P2) hcompl, fun S => Iff.rfl⟩
    | exact ⟨{ toFilter := typeFilter hat a P2
               neBot' := ⟨fun h => hempty (by rw [h]; exact Filter.mem_bot)⟩
               le_of_le := by
                 intro g hg hle s hs
                 rcases hultra s with h | h
                 · exact h
                 · exfalso
                   have h2 : sᶜ ∈ g := hle h
                   have h3 : s ∩ sᶜ ∈ g := Filter.inter_mem hs h2
                   rw [Set.inter_compl_self] at h3
                   exact hg.ne (Filter.empty_mem_iff_bot.1 h3) }, fun S => Iff.rfl⟩
  refine ⟨Y, U, ?_, ?_⟩
  · intro y hy
    obtain ⟨g, hg⟩ := (hmem {y}).1 ((hU {y}).1 hy)
    refine Pa y (P4 g (hat g a) y (fun z hz => ?_) rfl).symm
    have := hg (show z ∈ g ⁻¹' {hat g a} from hz)
    simpa using this
  · intro g
    exact ⟨hat g a, (hU _).2 ((hmem _).2 ⟨g, fun _ h => h⟩)⟩

theorem data_of_emb {Y Z : Type} (f : binLang.ElementaryEmbedding (Car Y) (Car Z))
    (hns : ¬ ∀ z : Z, ∃ y : Y, f (Sum.inl y) = Sum.inl z) : Result := by
  choose jY hjY using img_inl f
  choose hat hhat using fib_img f
  push_neg at hns
  obtain ⟨a, ha⟩ := hns
  have Pa : ∀ y, jY y ≠ a := fun y h => ha y (by rw [hjY, h])
  have P0 : ∀ (g : Y → ℕ) (n : ℕ), (∀ y, g y ≠ n) → hat g a ≠ n := by
    intro g n hg
    have hA : emptyF.Realize (fun _ : Fin 1 => (Sum.inr (n, g) : Car Y)) := by
      refine (real_empty _).2 ?_
      intro z hz hzp
      rcases z with y | r
      · exact hg y hzp
      · exact hz (Or.inl rfl)
    have hB : ∀ z : Car Z, ¬ carRel Z z z → ¬ carRel Z z (f (Sum.inr (n, g))) :=
      (real_empty _).1 ((f.map_formula emptyF _).2 hA)
    rw [hhat] at hB
    exact hB (Sum.inl a) (fun h => h)
  have P2 : ∀ (g g₁ g₂ : Y → ℕ) (n n₁ n₂ : ℕ), (∀ y, g₁ y = n₁ → g₂ y = n₂ → g y = n) →
      hat g₁ a = n₁ → hat g₂ a = n₂ → hat g a = n := by
    intro g g₁ g₂ n n₁ n₂ hg h1 h2
    have hA : andF.Realize
        (![Sum.inr (n, g), Sum.inr (n₁, g₁), Sum.inr (n₂, g₂)] : Fin 3 → Car Y) := by
      refine (real_and _).2 ?_
      intro z hz hz1 hz2
      rcases z with y | r
      · exact hg y hz1 hz2
      · exact (hz (Or.inl rfl)).elim
    have hB : ∀ z : Car Z, ¬ carRel Z z z → carRel Z z (f (Sum.inr (n₁, g₁))) →
        carRel Z z (f (Sum.inr (n₂, g₂))) → carRel Z z (f (Sum.inr (n, g))) :=
      (real_and _).1 ((f.map_formula andF _).2 hA)
    simp only [hhat] at hB
    exact hB (Sum.inl a) (fun h => h) h1 h2
  have P4 : ∀ (g : Y → ℕ) (n : ℕ) (y : Y), (∀ z, g z = n → z = y) → hat g a = n →
      a = jY y := by
    intro g n y hg hn
    have hA : singF.Realize (![Sum.inr (n, g), Sum.inl y] : Fin 2 → Car Y) := by
      refine (real_sing _).2 ?_
      intro z hz hzp
      rcases z with z | r
      · have e : z = y := hg z hzp
        subst e
        exact rfl
      · exact (hz (Or.inl rfl)).elim
    have hB : ∀ w : Car Z, ¬ carRel Z w w → carRel Z w (f (Sum.inr (n, g))) →
        w = f (Sum.inl y) :=
      (real_sing _).1 ((f.map_formula singF _).2 hA)
    rw [hhat, hjY] at hB
    exact Sum.inl_injective (hB (Sum.inl a) (fun h => h) hn)
  exact result_of_data jY hat a P0 P2 P4 Pa

theorem main : Hypothesis → Result := by
  intro hyp
  obtain ⟨A, hA, B, hB, hne, ⟨f⟩⟩ := hyp bigClass bigClass_not_small
  obtain ⟨κ, rfl⟩ := hA
  obtain ⟨μ, rfl⟩ := hB
  have f' : binLang.ElementaryEmbedding (Car κ.out) (Car μ.out) := f
  refine data_of_emb f' ?_
  intro hs
  apply hne
  have h1 := card_le_of_emb f'
  have h2 := card_ge_of_surj f' hs
  rw [Cardinal.mk_out] at h1 h2
  rw [Cardinal.mk_out] at h1 h2
  exact congrArg (fun c : Cardinal.{0} => strOf c.out) (le_antisymm h1 h2)
