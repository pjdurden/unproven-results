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
/-- In every non-small family of groups, some member embeds (as a subgroup, via an
injective homomorphism) into a member with a different index. -/
def Result : Prop :=
  ∀ (ι : Type 1), ¬ Small.{0} ι → ∀ (G : ι → Type) [∀ i, Group (G i)],
    ∃ i j : ι, i ≠ j ∧ ∃ f : G i →* G j, Function.Injective f

-- @@ Proof
/-- Vertices of the graph encoding a group. -/
inductive Code (G : Type) : Type
  | elt : G → Code G
  | pair : G → G → Code G
  | prod : G → G → Code G

/-- Edge relation of the encoding graph. -/
def codeRel (G : Type) [Group G] : Code G → Code G → Prop
  | .elt a, .elt b => a = b
  | .elt a, .pair b _ => a = b
  | .elt _, .prod _ _ => False
  | .pair _ b, .elt c => b = c
  | .pair _ _, .pair _ _ => False
  | .pair a b, .prod c d => a = c ∧ b = d
  | .prod a b, .elt c => a * b = c
  | .prod _ _, .pair _ _ => False
  | .prod _ _, .prod _ _ => False

def getElt {H : Type} : Code H → H
  | .elt c => c
  | .pair a _ => a
  | .prod a _ => a

def mkStr (X : Type) (R : X → X → Prop) : binLang.Structure X where
  funMap := fun {n} f _ => Empty.elim f
  RelMap := fun {n} _ x => ∃ h : 1 < n, R (x ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩) (x ⟨1, h⟩)

def encStr (G : Type) [Group G] : BinStr := ⟨Code G, mkStr (Code G) (codeRel G)⟩

def relOf (A : BinStr) (a b : A.carrier) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := binLang) BinRel.rel ![a, b]

lemma relOf_emb (A B : BinStr)
    (e : FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)
    (a b : A.carrier) : relOf B (e a) (e b) ↔ relOf A a b := by
  have hc : ((⇑e) ∘ ![a, b]) = ![e a, e b] := by
    funext k
    fin_cases k <;> first | rfl | simp
  unfold relOf
  rw [← hc]
  first
    | exact e.map_rel _ _
    | exact e.toEmbedding.map_rel _ _

lemma relOf_enc (G : Type) [Group G] (x y : Code G) :
    relOf (encStr G) x y ↔ codeRel G x y := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact Exists.intro Nat.one_lt_two h

lemma emb_of_eq {A B : BinStr} (h : A = B) :
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  first
    | exact ⟨⟨id, by intros; exact Iff.rfl⟩⟩
    | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang _⟩

lemma loop_elt {H : Type} [Group H] (x : Code H) (h : codeRel H x x) :
    x = Code.elt (getElt x) := by
  cases x with
  | elt c => rfl
  | pair a b => exact False.elim h
  | prod a b => exact False.elim h

lemma pair_of {H : Type} [Group H] (x : Code H) (u v : H)
    (h1 : codeRel H (Code.elt u) x) (h2 : codeRel H x (Code.elt v))
    (h3 : ¬ codeRel H x x) : x = Code.pair u v := by
  cases x with
  | elt c => exact absurd (rfl : c = c) h3
  | pair c d =>
    have e1 : u = c := h1
    have e2 : d = v := h2
    rw [e1, e2]
  | prod c d => exact False.elim h1

lemma prod_of {H : Type} [Group H] (y : Code H) (u v : H)
    (h1 : codeRel H (Code.pair u v) y) (h3 : ¬ codeRel H y y) :
    y = Code.prod u v := by
  cases y with
  | elt c => exact absurd (rfl : c = c) h3
  | pair c d => exact False.elim h1
  | prod c d =>
    obtain ⟨e1, e2⟩ : u = c ∧ v = d := h1
    rw [e1, e2]

theorem decode (G H : Type) [Group G] [Group H]
    (e : FirstOrder.Language.ElementaryEmbedding binLang (encStr G).carrier (encStr H).carrier) :
    ∃ f : G →* H, Function.Injective f := by
  let F : Code G → Code H := fun x => e x
  have hrel : ∀ x y, codeRel H (F x) (F y) ↔ codeRel G x y := fun x y =>
    (relOf_enc H (F x) (F y)).symm.trans ((relOf_emb _ _ e x y).trans (relOf_enc G x y))
  have hF : Function.Injective F := by
    first
      | exact e.injective
      | exact e.toEmbedding.injective
  let φ : G → H := fun a => getElt (F (Code.elt a))
  have hE : ∀ a, F (Code.elt a) = Code.elt (φ a) := fun a =>
    loop_elt (F (Code.elt a)) ((hrel (Code.elt a) (Code.elt a)).2 rfl)
  have noloop : ∀ x : Code G, ¬ codeRel G x x → ¬ codeRel H (F x) (F x) :=
    fun x h h' => h ((hrel x x).1 h')
  have hP : ∀ a b, F (Code.pair a b) = Code.pair (φ a) (φ b) := by
    intro a b
    apply pair_of
    · rw [← hE a]
      exact (hrel (Code.elt a) (Code.pair a b)).2 rfl
    · rw [← hE b]
      exact (hrel (Code.pair a b) (Code.elt b)).2 rfl
    · exact noloop (Code.pair a b) (fun h => h)
  have hQ : ∀ a b, F (Code.prod a b) = Code.prod (φ a) (φ b) := by
    intro a b
    apply prod_of
    · rw [← hP a b]
      exact (hrel (Code.pair a b) (Code.prod a b)).2 (And.intro rfl rfl)
    · exact noloop (Code.prod a b) (fun h => h)
  have hmul : ∀ a b, φ (a * b) = φ a * φ b := by
    intro a b
    have h := (hrel (Code.prod a b) (Code.elt (a * b))).2 rfl
    rw [hQ a b, hE (a * b)] at h
    exact Eq.symm h
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 : F (Code.elt a) = F (Code.elt b) := by rw [hE a, hE b, hab]
    have h2 := hF h1
    exact Code.elt.inj h2
  have h1 : φ 1 = 1 := by
    have h : φ 1 * φ 1 = φ 1 * 1 := by rw [mul_one, ← hmul, mul_one]
    exact mul_left_cancel h
  refine ⟨{ toFun := φ, map_one' := h1, map_mul' := hmul }, ?_⟩
  intro x y hxy
  first
    | exact hφinj hxy
    | exact hφinj (by simpa using hxy)

theorem main : Hypothesis → Result := by
  intro hV
  unfold Hypothesis at hV
  unfold Result
  intro ι hι G _
  have key : ∃ i j : ι, i ≠ j ∧ Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
      (encStr (G i)).carrier (encStr (G j)).carrier) := by
    by_cases hinj : Function.Injective (fun i => encStr (G i))
    · have hS : ¬ Small.{0} ↥(Set.range (fun i => encStr (G i))) := by
        intro hs
        apply hι
        have hg : Function.Injective
            (fun i => (⟨encStr (G i), i, rfl⟩ : ↥(Set.range (fun i => encStr (G i))))) := by
          intro a b hab
          exact hinj (congrArg Subtype.val hab)
        haveI := hs
        exact small_of_injective hg
      obtain ⟨A, ⟨i, rfl⟩, B, ⟨j, rfl⟩, hAB, he⟩ := hV _ hS
      refine ⟨i, j, ?_, he⟩
      rintro rfl
      exact hAB rfl
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j : ι, encStr (G i) = encStr (G j) ∧ i ≠ j := by
        by_contra hcon
        apply hinj
        intro a b hab
        by_contra hne
        exact hcon ⟨a, b, hab, hne⟩
      exact ⟨i, j, hne, emb_of_eq hij⟩
  obtain ⟨i, j, hij, ⟨e⟩⟩ := key
  exact ⟨i, j, hij, decode (G i) (G j) e⟩
