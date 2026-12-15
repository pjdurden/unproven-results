-- @@ Hyp
open FirstOrder FirstOrder.Language in
/-- Countable models (carrier in `Type 0`) of a theory `T`. -/
def CountableModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  {M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T // Countable M}

open FirstOrder FirstOrder.Language in
/-- Isomorphism of countable models, as L-structures. -/
def CountableModelIsoRel {L : FirstOrder.Language.{0, 0}} (T : L.Theory)
    (M N : CountableModel T) : Prop :=
  Nonempty (M.1 ≃[L] N.1)

/-- Isomorphism classes of countable models of `T`. (`Quot` of an equivalence
relation is the usual quotient.) -/
def CountableModelClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  Quot (CountableModelIsoRel T)

/-- Vaught's conjecture: a complete first-order theory in a countable language has
either at most countably many or exactly continuum many countable models, counted
up to isomorphism. -/
def Hypothesis : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Stmt
/-- Two `n`-tuples lie in the same orbit of the permutation group `G`. -/
def SameOrbit (G : Subgroup (Equiv.Perm ℕ)) {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∃ g ∈ G, ∀ i, g (x i) = y i

/-- `G` has finitely many orbits on `n`-tuples, for every `n`. -/
def Oligomorphic (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ n : ℕ, ∃ s : Finset (Fin n → ℕ), ∀ x : Fin n → ℕ, ∃ y ∈ s, SameOrbit G y x

/-- `G` is closed in the topology of pointwise convergence: a permutation which agrees on
every finite set with a member of `G` belongs to `G`. -/
def ClosedGroup (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ f : Equiv.Perm ℕ, (∀ s : Finset ℕ, ∃ g ∈ G, ∀ a ∈ s, g a = f a) → f ∈ G

/-- Append one more point to a tuple. -/
def addPoint {M : Type} {m : ℕ} (x : Fin m → M) (a : M) : Fin (m + 1) → M :=
  Fin.snoc (α := fun _ => M) x a

/-- The tuples `x` and `y` are in the same `G`-orbit, and the relation `A` looks the same
on `x` as the relation `B` does on `y`. -/
def SameLook (G : Subgroup (Equiv.Perm ℕ)) {k m : ℕ} (A B : Set (Fin k → ℕ))
    (x y : Fin m → ℕ) : Prop :=
  SameOrbit G x y ∧
    ∀ σ : Fin k → Fin m, ((fun i => x (σ i)) ∈ A ↔ (fun i => y (σ i)) ∈ B)

/-- The second player can survive `r` more rounds of the comparison game between `A` and `B`
from the position `(x, y)`. In a round the first player adds a point on either side and the
second player answers on the other side. -/
def Survives (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (A B : Set (Fin k → ℕ)) :
    ℕ → (m : ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Prop
  | 0, _, x, y => SameLook G A B x y
  | r + 1, m, x, y => SameLook G A B x y ∧
      (∀ a : ℕ, ∃ b : ℕ, Survives G A B r (m + 1) (addPoint x a) (addPoint y b)) ∧
      (∀ b : ℕ, ∃ a : ℕ, Survives G A B r (m + 1) (addPoint x a) (addPoint y b))

/-- The second player can survive every game of finite length between `A` and `B`, starting
from the empty position (`x` and `y` are the empty tuple). -/
def Indist (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (A B : Set (Fin k → ℕ)) : Prop :=
  ∀ (r : ℕ) (x y : Fin 0 → ℕ), Survives G A B r 0 x y

/-- Some member of `G` carries the relation `B` onto the relation `C`. -/
def Moved (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (B C : Set (Fin k → ℕ)) : Prop :=
  ∃ g ∈ G, ∀ x : Fin k → ℕ, (x ∈ B ↔ (fun i => g (x i)) ∈ C)

/-- The `G`-orbits of relations indistinguishable from `A`. -/
def RelationOrbits (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (A : Set (Fin k → ℕ)) : Type :=
  Quot (fun B C : {B : Set (Fin k → ℕ) // Indist G A B} => Moved G B.1 C.1)

/-- For a closed oligomorphic permutation group `G` of `ℕ` and any `k`-ary relation `A`, the
relations that no finite comparison game separates from `A` form at most countably many, or
exactly continuum many, `G`-orbits. -/
def Result : Prop :=
  ∀ G : Subgroup (Equiv.Perm ℕ), ClosedGroup G → Oligomorphic G →
    ∀ (k : ℕ) (A : Set (Fin k → ℕ)),
      Cardinal.mk (RelationOrbits G A) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (RelationOrbits G A) = Cardinal.continuum

-- @@ Proof
open FirstOrder
open FirstOrder.Language (BoundedFormula Sentence)

variable {G : Subgroup (Equiv.Perm ℕ)} {k : ℕ}

/-! ### Orbits of tuples -/

theorem so_refl {n : ℕ} (x : Fin n → ℕ) : SameOrbit G x x :=
  ⟨1, G.one_mem, fun _ => rfl⟩

theorem so_symm {n : ℕ} {x y : Fin n → ℕ} (h : SameOrbit G x y) : SameOrbit G y x := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g⁻¹, G.inv_mem hg, fun i => ?_⟩
  rw [← h i]
  exact g.symm_apply_apply (x i)

theorem so_trans {n : ℕ} {x y z : Fin n → ℕ} (h : SameOrbit G x y) (h' : SameOrbit G y z) :
    SameOrbit G x z := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  refine ⟨g' * g, G.mul_mem hg' hg, fun i => ?_⟩
  rw [Equiv.Perm.mul_apply, h i, h' i]

def orbSetoid (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : Setoid (Fin n → ℕ) where
  r := SameOrbit G
  iseqv := ⟨so_refl, so_symm, so_trans⟩

abbrev OrbQ (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : Type := Quotient (orbSetoid G n)

def cls (G : Subgroup (Equiv.Perm ℕ)) {n : ℕ} (x : Fin n → ℕ) : OrbQ G n :=
  Quotient.mk (orbSetoid G n) x

theorem cls_eq {n : ℕ} {x y : Fin n → ℕ} (h : SameOrbit G x y) : cls G x = cls G y := by
  unfold cls
  apply Quotient.sound
  exact h

theorem cls_exact {n : ℕ} {x y : Fin n → ℕ} (h : cls G x = cls G y) : SameOrbit G x y := by
  unfold cls at h
  exact Quotient.exact h

theorem addPoint_last {M : Type} {m : ℕ} (x : Fin m → M) (a : M) :
    addPoint x a (Fin.last m) = a := by
  simp [addPoint]

theorem addPoint_cast {M : Type} {m : ℕ} (x : Fin m → M) (a : M) (i : Fin m) :
    addPoint x a i.castSucc = x i := by
  simp [addPoint]

theorem so_snoc {n : ℕ} {x x' : Fin n → ℕ} (a : ℕ) (h : SameOrbit G x x') :
    ∃ b : ℕ, SameOrbit G (addPoint x b) (addPoint x' a) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g.symm a, g, hg, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [addPoint_last, addPoint_last]
    exact g.apply_symm_apply a
  · rw [addPoint_cast, addPoint_cast]
    exact h j

/-! ### The language and the structures -/

inductive OrbRel (G : Subgroup (Equiv.Perm ℕ)) (k : ℕ) : ℕ → Type
  | orb {n : ℕ} (q : OrbQ G n) : OrbRel G k n
  | mem : OrbRel G k k

def orbLang (G : Subgroup (Equiv.Perm ℕ)) (k : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := OrbRel G k

theorem symbols_countable (G : Subgroup (Equiv.Perm ℕ)) (k : ℕ) :
    Countable (orbLang G k).Symbols := by
  haveI hq : ∀ n, Countable (OrbQ G n) := fun n =>
    Function.Surjective.countable (f := Quotient.mk (orbSetoid G n))
      (fun q => Quotient.inductionOn q (fun x => ⟨x, rfl⟩))
  haveI h1 : Countable (Σ n, (orbLang G k).Relations n) := by
    let f : ((Σ n, OrbQ G n) ⊕ Unit) → Σ n, (orbLang G k).Relations n := fun s =>
      match s with
      | Sum.inl p => ⟨p.1, OrbRel.orb p.2⟩
      | Sum.inr _ => ⟨k, OrbRel.mem⟩
    have hf : Function.Surjective f := by
      rintro ⟨n, (r : OrbRel G k n)⟩
      cases r with
      | orb q => exact ⟨Sum.inl ⟨n, q⟩, rfl⟩
      | mem => exact ⟨Sum.inr (), rfl⟩
    exact hf.countable
  haveI h2 : IsEmpty (Σ n, (orbLang G k).Functions n) := ⟨fun p => Empty.elim p.2⟩
  unfold FirstOrder.Language.Symbols
  infer_instance

def relInterp (B : Set (Fin k → ℕ)) : {n : ℕ} → OrbRel G k n → (Fin n → ℕ) → Prop
  | _, OrbRel.orb q, x => cls G x = q
  | _, OrbRel.mem, x => x ∈ B

/-- A copy of `ℕ` that carries the structure attached to the relation `B`. -/
def Car (_G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (_B : Set (Fin k → ℕ)) : Type := ℕ

instance carCountable (B : Set (Fin k → ℕ)) : Countable (Car G B) :=
  inferInstanceAs (Countable ℕ)

instance carNonempty (B : Set (Fin k → ℕ)) : Nonempty (Car G B) :=
  inferInstanceAs (Nonempty ℕ)

instance carStructure (B : Set (Fin k → ℕ)) : (orbLang G k).Structure (Car G B) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r x => relInterp (G := G) B r x

def Holds (N : Type) [(orbLang G k).Structure N] {l : ℕ} (R : OrbRel G k l)
    (x : Fin l → N) : Prop :=
  @FirstOrder.Language.Structure.RelMap (orbLang G k) N _ l R x

/-- Atomic formula: the symbol `R` applied to the variables selected by `σ`. -/
def atom {m l : ℕ} (R : OrbRel G k l) (σ : Fin l → Fin m) :
    (orbLang G k).BoundedFormula Empty m :=
  BoundedFormula.rel (l := l) R (fun i => FirstOrder.Language.Term.var (Sum.inr (σ i)))

/-- Atomic formula: two variables are equal. -/
def eqF {m : ℕ} (i j : Fin m) : (orbLang G k).BoundedFormula Empty m :=
  BoundedFormula.equal (FirstOrder.Language.Term.var (Sum.inr i))
    (FirstOrder.Language.Term.var (Sum.inr j))

theorem exists_conj {L : FirstOrder.Language.{0, 0}} {ι : Type} [Finite ι] {m : ℕ}
    (f : ι → L.BoundedFormula Empty m) :
    ∃ θ : L.BoundedFormula Empty m, ∀ (M : Type) [L.Structure M] (v : Empty → M)
      (xs : Fin m → M), θ.Realize v xs ↔ ∀ i, (f i).Realize v xs := by
  have key : ∀ l : List ι, ∃ θ : L.BoundedFormula Empty m,
      ∀ (M : Type) [L.Structure M] (v : Empty → M) (xs : Fin m → M),
        θ.Realize v xs ↔ ∀ i ∈ l, (f i).Realize v xs := by
    intro l
    induction l with
    | nil =>
      refine ⟨⊤, ?_⟩
      intro M _ v xs
      simp
    | cons a l ih =>
      obtain ⟨θ, hθ⟩ := ih
      refine ⟨f a ⊓ θ, ?_⟩
      intro M _ v xs
      rw [BoundedFormula.realize_inf, hθ M v xs, List.forall_mem_cons]
  haveI := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := key (Finset.univ : Finset ι).toList
  refine ⟨θ, ?_⟩
  intro M _ v xs
  refine (hθ M v xs).trans ⟨fun h i => h i ?_, fun h i _ => h i⟩
  exact Finset.mem_toList.2 (Finset.mem_univ i)

/-! ### Transfer of sentences to another structure -/

/-- `N` satisfies every sentence true in the structure of `A`. -/
def Agrees (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (A : Set (Fin k → ℕ)) (N : Type)
    [(orbLang G k).Structure N] : Prop :=
  ∀ φ : (orbLang G k).Sentence, Sentence.Realize (Car G A) φ → Sentence.Realize N φ

theorem transfer {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    (hN : Agrees G A N) {m : ℕ} (φ : (orbLang G k).BoundedFormula Empty m)
    (h : ∀ xs : Fin m → Car G A, φ.Realize default xs) :
    ∀ xs : Fin m → N, φ.Realize default xs := by
  have h1 : Sentence.Realize (Car G A) φ.alls := BoundedFormula.realize_alls.2 h
  exact BoundedFormula.realize_alls.1 (hN _ h1)

theorem n_total {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    (hO : Oligomorphic G) (hN : Agrees G A N) {n : ℕ} (y : Fin n → N) :
    ∃ x : Fin n → ℕ, Holds N (OrbRel.orb (k := k) (cls G x)) y := by
  obtain ⟨s, hs⟩ := hO n
  obtain ⟨θ, hθ⟩ := exists_conj (L := orbLang G k)
    (fun i : {x : Fin n → ℕ // x ∈ s} => (atom (OrbRel.orb (k := k) (cls G i.1)) id).not)
  have h := transfer hN θ.not (fun xs => by
    refine BoundedFormula.realize_not.2 fun hc0 => ?_
    have hc := (hθ _ _ _).1 hc0
    obtain ⟨x, hx, hxy⟩ := hs xs
    have e := cls_eq (so_symm hxy)
    exact (BoundedFormula.realize_not.1 (hc ⟨x, hx⟩)) e) y
  by_contra hc
  exact (BoundedFormula.realize_not.1 h)
    ((hθ _ _ _).2 fun i => BoundedFormula.realize_not.2 fun hi => hc ⟨i.1, hi⟩)

theorem n_unique {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    (hN : Agrees G A N) {n : ℕ} {q q' : OrbQ G n} {y : Fin n → N}
    (h : Holds N (OrbRel.orb (k := k) q) y) (h' : Holds N (OrbRel.orb (k := k) q') y) :
    q = q' := by
  by_contra hne
  have h1 := transfer hN
    ((atom (OrbRel.orb (k := k) q) id).imp (atom (OrbRel.orb (k := k) q') id).not)
    (fun xs => BoundedFormula.realize_imp.2 fun h1 => BoundedFormula.realize_not.2 fun h2 => by
      have e1 : cls G (n := n) xs = q := h1
      have e2 : cls G (n := n) xs = q' := h2
      exact hne (e1.symm.trans e2)) y
  exact BoundedFormula.realize_not.1 (BoundedFormula.realize_imp.1 h1 h) h'

theorem cls_reindex {m n : ℕ} (σ : Fin m → Fin n) {x y : Fin n → ℕ} (h : SameOrbit G x y) :
    cls G (fun i => x (σ i)) = cls G (fun i => y (σ i)) := by
  obtain ⟨g, hg, h⟩ := h
  exact cls_eq ⟨g, hg, fun i => h (σ i)⟩

theorem n_reindex {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    (hN : Agrees G A N) {m n : ℕ} (σ : Fin m → Fin n) (x : Fin n → ℕ) (y : Fin n → N)
    (h : Holds N (OrbRel.orb (k := k) (cls G x)) y) :
    Holds N (OrbRel.orb (k := k) (cls G (fun i => x (σ i)))) (fun i => y (σ i)) := by
  have h1 := transfer hN
    ((atom (OrbRel.orb (k := k) (cls G x)) id).imp
      (atom (OrbRel.orb (k := k) (cls G (fun i => x (σ i)))) σ))
    (fun xs => BoundedFormula.realize_imp.2 fun h1 => by
      have e1 : cls G (n := n) xs = cls G x := h1
      have e2 := cls_reindex σ (cls_exact e1)
      exact e2) y
  exact BoundedFormula.realize_imp.1 h1 h

theorem n_ext {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    (hN : Agrees G A N) {n : ℕ} (x : Fin n → ℕ) (a : ℕ) (y : Fin n → N)
    (h : Holds N (OrbRel.orb (k := k) (cls G x)) y) :
    ∃ b : N, Holds N (OrbRel.orb (k := k) (cls G (addPoint x a))) (addPoint y b) := by
  have h1 := transfer hN
    ((atom (OrbRel.orb (k := k) (cls G x)) id).imp
      (atom (OrbRel.orb (k := k) (cls G (addPoint x a))) id).ex)
    (fun xs => BoundedFormula.realize_imp.2 fun h1 => by
      have e1 : cls G (n := n) xs = cls G x := h1
      obtain ⟨b, hb⟩ := so_snoc a (cls_exact e1)
      have hb' := cls_eq hb
      exact BoundedFormula.realize_ex.2 ⟨b, hb'⟩) y
  obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.1 (BoundedFormula.realize_imp.1 h1 h)
  exact ⟨b, hb⟩

theorem n_eq {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    (hN : Agrees G A N) {n : ℕ} (x : Fin n → ℕ) (y : Fin n → N)
    (h : Holds N (OrbRel.orb (k := k) (cls G x)) y) (i j : Fin n) :
    x i = x j ↔ y i = y j := by
  by_cases hx : x i = x j
  · have h1 := transfer hN
      ((atom (OrbRel.orb (k := k) (cls G x)) id).imp (eqF i j))
      (fun xs => BoundedFormula.realize_imp.2 fun h1 => by
        have e1 : cls G (n := n) xs = cls G x := h1
        obtain ⟨g, -, hg⟩ := cls_exact e1
        have e2 : xs i = xs j := g.injective ((hg i).trans (hx.trans (hg j).symm))
        exact e2) y
    have h2 : y i = y j := BoundedFormula.realize_imp.1 h1 h
    exact ⟨fun _ => h2, fun _ => hx⟩
  · have h1 := transfer hN
      ((atom (OrbRel.orb (k := k) (cls G x)) id).imp (eqF i j).not)
      (fun xs => BoundedFormula.realize_imp.2 fun h1 => BoundedFormula.realize_not.2 fun h2 => by
        have e1 : cls G (n := n) xs = cls G x := h1
        obtain ⟨g, -, hg⟩ := cls_exact e1
        have e2 : xs i = xs j := h2
        exact hx ((hg i).symm.trans ((congrArg g e2).trans (hg j)))) y
    have h2 : ¬ (y i = y j) := fun e =>
      BoundedFormula.realize_not.1 (BoundedFormula.realize_imp.1 h1 h) e
    exact ⟨fun e => absurd e hx, fun e => absurd e h2⟩

/-! ### Back and forth -/

theorem chain {γ : Type} [DecidableEq γ] [Nonempty γ] (Good : Finset γ → Prop)
    (h0 : Good ∅) (D : ℕ → γ → Prop)
    (hs : ∀ s, Good s → ∀ j, ∃ c, D j c ∧ Good (insert c s)) :
    ∃ u : ℕ → Finset γ, Monotone u ∧ (∀ j, Good (u j)) ∧ ∀ j, ∃ c ∈ u (j + 1), D j c := by
  have hs' : ∀ (s : Finset γ) (j : ℕ), ∃ c, Good s → D j c ∧ Good (insert c s) := by
    intro s j
    by_cases h : Good s
    · obtain ⟨c, hc⟩ := hs s h j
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Classical.arbitrary γ, fun h' => absurd h' h⟩
  choose f hf using hs'
  let u : ℕ → Finset γ := fun n =>
    Nat.rec (motive := fun _ => Finset γ) ∅ (fun j s => insert (f s j) s) n
  have hsucc : ∀ j, u (j + 1) = insert (f (u j) j) (u j) := fun _ => rfl
  have hg : ∀ j, Good (u j) := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      rw [hsucc]
      exact (hf _ _ ih).2
  refine ⟨u, monotone_nat_of_le_succ fun j => ?_, hg,
    fun j => ⟨f (u j) j, ?_, (hf _ _ (hg j)).1⟩⟩
  · rw [hsucc]
    exact Finset.subset_insert _ _
  · rw [hsucc]
    exact Finset.mem_insert_self _ _

theorem enum {γ : Type} (s : Finset γ) :
    ∃ (n : ℕ) (p : Fin n → γ), (∀ i, p i ∈ s) ∧ ∀ c ∈ s, ∃ i, p i = c :=
  ⟨s.card, fun i => (s.equivFin.symm i).1, fun i => (s.equivFin.symm i).2,
    fun c hc => ⟨s.equivFin ⟨c, hc⟩, by simp⟩⟩

/-- A finite set of pairs all of whose tuples match orbit symbols. -/
def GoodSet (G : Subgroup (Equiv.Perm ℕ)) (k : ℕ) (N : Type) [(orbLang G k).Structure N]
    (s : Finset (ℕ × N)) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℕ × N), (∀ i, p i ∈ s) →
    Holds N (OrbRel.orb (k := k) (cls G (fun i => (p i).1))) (fun i => (p i).2)

theorem good_empty {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    (hO : Oligomorphic G) (hN : Agrees G A N) : GoodSet G k N ∅ := by
  intro n p hp
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := n_total hO hN (fun i => (p i).2)
    have e : (fun i => (p i).1) = x := Subsingleton.elim _ _
    rw [e]
    exact hx
  | succ n => exact absurd (hp 0) (by simp)

theorem good_insert {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    [DecidableEq N] (hN : Agrees G A N) {s : Finset (ℕ × N)} {n : ℕ} (p : Fin n → ℕ × N)
    (hp : ∀ c ∈ s, ∃ i, p i = c) (a : ℕ) (b : N)
    (h : Holds N (OrbRel.orb (k := k) (cls G (addPoint (fun i => (p i).1) a)))
      (addPoint (fun i => (p i).2) b)) :
    GoodSet G k N (insert (a, b) s) := by
  intro m q hq
  have hσ : ∀ i, ∃ j, addPoint (fun i => (p i).1) a j = (q i).1 ∧
      addPoint (fun i => (p i).2) b j = (q i).2 := by
    intro i
    rcases Finset.mem_insert.1 (hq i) with h1 | h1
    · exact ⟨Fin.last n, (addPoint_last _ _).trans (congrArg Prod.fst h1.symm),
        (addPoint_last _ _).trans (congrArg Prod.snd h1.symm)⟩
    · obtain ⟨j, hj⟩ := hp _ h1
      exact ⟨j.castSucc, (addPoint_cast _ _ _).trans (congrArg Prod.fst hj),
        (addPoint_cast _ _ _).trans (congrArg Prod.snd hj)⟩
  choose σ h1 h2 using hσ
  have h3 := n_reindex hN σ _ _ h
  have e1 : (fun i => addPoint (fun i => (p i).1) a (σ i)) = fun i => (q i).1 := funext h1
  have e2 : (fun i => addPoint (fun i => (p i).2) b (σ i)) = fun i => (q i).2 := funext h2
  rw [e1, e2] at h3
  exact h3

theorem good_forth {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    [DecidableEq N] (hN : Agrees G A N) {s : Finset (ℕ × N)} (hs : GoodSet G k N s) (a : ℕ) :
    ∃ b : N, GoodSet G k N (insert (a, b) s) := by
  obtain ⟨n, p, hp1, hp2⟩ := enum s
  obtain ⟨b, hb⟩ := n_ext hN _ a _ (hs n p hp1)
  exact ⟨b, good_insert hN p hp2 a b hb⟩

theorem good_back {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    [DecidableEq N] (hO : Oligomorphic G) (hN : Agrees G A N) {s : Finset (ℕ × N)}
    (hs : GoodSet G k N s) (b : N) :
    ∃ a : ℕ, GoodSet G k N (insert (a, b) s) := by
  obtain ⟨n, p, hp1, hp2⟩ := enum s
  have h0 := hs n p hp1
  obtain ⟨x', hx'⟩ := n_total hO hN (addPoint (fun i => (p i).2) b)
  have h1 : Holds N (OrbRel.orb (k := k) (cls G (fun i : Fin n => x' i.castSucc)))
      (fun i : Fin n => addPoint (fun i => (p i).2) b i.castSucc) :=
    n_reindex hN (fun i : Fin n => i.castSucc) _ _ hx'
  have e : (fun i : Fin n => addPoint (fun i => (p i).2) b i.castSucc) = fun i => (p i).2 :=
    funext fun i => addPoint_cast _ _ _
  rw [e] at h1
  obtain ⟨g, hg, hgx⟩ := cls_exact (n_unique hN h1 h0)
  refine ⟨g (x' (Fin.last n)), good_insert hN p hp2 _ b ?_⟩
  have e3 : ∀ i, g (x' i) = addPoint (fun i => (p i).1) (g (x' (Fin.last n))) i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [addPoint_last]
    · rw [addPoint_cast]
      exact hgx j
  have e2 : cls G (addPoint (fun i => (p i).1) (g (x' (Fin.last n)))) = cls G x' :=
    cls_eq (so_symm ⟨g, hg, e3⟩)
  rw [e2]
  exact hx'

theorem exists_bij {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    [Countable N] [Nonempty N] (hO : Oligomorphic G) (hN : Agrees G A N) :
    ∃ f : ℕ ≃ N, ∀ (n : ℕ) (x : Fin n → ℕ),
      Holds N (OrbRel.orb (k := k) (cls G x)) (fun i => f (x i)) := by
  haveI : DecidableEq N := Classical.decEq N
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ ⊕ N)
  obtain ⟨u, hu, hg, hd⟩ := chain (γ := ℕ × N) (GoodSet G k N) (good_empty hO hN)
    (fun j c => e j = Sum.inl c.1 ∨ e j = Sum.inr c.2) (by
      intro s hs j
      rcases hj : e j with a | b
      · obtain ⟨b, hb⟩ := good_forth hN hs a
        exact ⟨(a, b), Or.inl rfl, hb⟩
      · obtain ⟨a, ha⟩ := good_back hO hN hs b
        exact ⟨(a, b), Or.inr rfl, ha⟩)
  have hU : ∀ (n : ℕ) (p : Fin n → ℕ × N), (∀ i, ∃ j, p i ∈ u j) →
      Holds N (OrbRel.orb (k := k) (cls G (fun i => (p i).1))) (fun i => (p i).2) := by
    intro n p hp
    choose κ hκ using hp
    exact hg (Finset.univ.sup κ) n p
      (fun i => hu (Finset.le_sup (f := κ) (Finset.mem_univ i)) (hκ i))
  have tot : ∀ a : ℕ, ∃ b : N, ∃ j, (a, b) ∈ u j := by
    intro a
    obtain ⟨j, hj⟩ := he (Sum.inl a)
    obtain ⟨⟨a', b'⟩, hc, hD⟩ := hd j
    rw [hj] at hD
    rcases hD with h | h
    · have h' : a = a' := Sum.inl.inj h
      subst h'
      exact ⟨b', j + 1, hc⟩
    · exact absurd h (by simp)
  have sur : ∀ b : N, ∃ a : ℕ, ∃ j, (a, b) ∈ u j := by
    intro b
    obtain ⟨j, hj⟩ := he (Sum.inr b)
    obtain ⟨⟨a', b'⟩, hc, hD⟩ := hd j
    rw [hj] at hD
    rcases hD with h | h
    · exact absurd h (by simp)
    · have h' : b = b' := Sum.inr.inj h
      subst h'
      exact ⟨a', j + 1, hc⟩
  have fn : ∀ c d : ℕ × N, (∃ j, c ∈ u j) → (∃ j, d ∈ u j) → (c.1 = d.1 ↔ c.2 = d.2) := by
    intro c d hc hd'
    have h2 : ∀ i : Fin 2, ∃ j, (![c, d] : Fin 2 → ℕ × N) i ∈ u j :=
      Fin.forall_fin_two.2 ⟨hc, hd'⟩
    exact n_eq hN _ _ (hU 2 ![c, d] h2) 0 1
  choose f hf using tot
  have hbij : Function.Bijective f := by
    constructor
    · intro a a' h
      exact (fn (a, f a) (a', f a') (hf a) (hf a')).2 h
    · intro b
      obtain ⟨a, ha⟩ := sur b
      exact ⟨a, (fn (a, f a) (a, b) (hf a) ha).1 rfl⟩
  exact ⟨Equiv.ofBijective f hbij,
    fun n x => hU n (fun i => (x i, f (x i))) (fun i => hf (x i))⟩

/-! ### Isomorphisms -/

def mkIso {M N : Type} [(orbLang G k).Structure M] [(orbLang G k).Structure N] (f : M ≃ N)
    (h : ∀ (l : ℕ) (R : OrbRel G k l) (x : Fin l → M),
      Holds N R (fun i => f (x i)) ↔ Holds M R x) : M ≃[orbLang G k] N where
  toEquiv := f
  map_fun' := fun c _ => Empty.elim c
  map_rel' := fun r x => h _ r x

theorem iso_holds {M N : Type} [(orbLang G k).Structure M] [(orbLang G k).Structure N]
    (e : M ≃[orbLang G k] N) {l : ℕ} (R : OrbRel G k l) (x : Fin l → M) :
    Holds N R (fun i => e.toEquiv (x i)) ↔ Holds M R x :=
  e.map_rel' R x

theorem iso_sentence {M N : Type} [(orbLang G k).Structure M] [(orbLang G k).Structure N]
    (e : M ≃[orbLang G k] N) (φ : (orbLang G k).Sentence) :
    Sentence.Realize M φ ↔ Sentence.Realize N φ := by
  first
    | exact FirstOrder.Language.StrongHomClass.realize_sentence e φ
    | exact FirstOrder.Language.Equiv.realize_sentence e φ
    | exact e.toElementaryEmbedding.map_sentence φ

theorem exists_iso {A : Set (Fin k → ℕ)} {N : Type} [(orbLang G k).Structure N]
    [Countable N] [Nonempty N] (hO : Oligomorphic G) (hN : Agrees G A N) :
    ∃ B : Set (Fin k → ℕ), Nonempty (Car G B ≃[orbLang G k] N) := by
  obtain ⟨f, hf⟩ := exists_bij hO hN
  refine ⟨{x | Holds N (OrbRel.mem (G := G) (k := k)) (fun i => f (x i))}, ⟨?_⟩⟩
  refine mkIso (show Car G _ ≃ N from f) ?_
  intro l R x
  cases R with
  | orb q =>
    constructor
    · intro h
      have e : cls G (n := l) x = q := n_unique hN (hf l x) h
      exact e
    · intro h
      have e : cls G (n := l) x = q := h
      rw [← e]
      exact hf l x
  | mem => exact Iff.rfl

theorem moved_of_iso (hG : ClosedGroup G) {B C : Set (Fin k → ℕ)}
    (e : Car G B ≃[orbLang G k] Car G C) : Moved G B C := by
  have hmem : (show Equiv.Perm ℕ from e.toEquiv) ∈ G := by
    apply hG
    intro s
    obtain ⟨n, x, -, hx⟩ := enum s
    have h1 : cls G (n := n) (fun i => e.toEquiv (x i)) = cls G x :=
      (iso_holds e (OrbRel.orb (k := k) (cls G x)) x).2 rfl
    obtain ⟨g, hg, hgx⟩ := so_symm (cls_exact h1)
    refine ⟨g, hg, fun a ha => ?_⟩
    obtain ⟨i, rfl⟩ := hx a ha
    exact hgx i
  exact ⟨_, hmem, fun x => (iso_holds e (OrbRel.mem (G := G) (k := k)) x).symm⟩

theorem iso_of_moved {B C : Set (Fin k → ℕ)} (h : Moved G B C) :
    Nonempty (Car G B ≃[orbLang G k] Car G C) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨mkIso (show Car G B ≃ Car G C from g) ?_⟩
  intro l R x
  cases R with
  | orb q =>
    have e : cls G (n := l) (fun i => g (x i)) = cls G (n := l) x :=
      cls_eq (so_symm ⟨g, hg, fun _ => rfl⟩)
    show cls G (n := l) (fun i => g (x i)) = q ↔ cls G (n := l) x = q
    rw [e]
  | mem => exact (h x).symm

/-! ### Finite games and sentences -/

theorem surv_succ {A B : Set (Fin k → ℕ)} {r m : ℕ} {x y : Fin m → ℕ} :
    Survives G A B (r + 1) m x y ↔ SameLook G A B x y ∧
      (∀ a : ℕ, ∃ b : ℕ, Survives G A B r (m + 1) (addPoint x a) (addPoint y b)) ∧
      (∀ b : ℕ, ∃ a : ℕ, Survives G A B r (m + 1) (addPoint x a) (addPoint y b)) :=
  Iff.rfl

theorem surv_look {A B : Set (Fin k → ℕ)} {r m : ℕ} {x y : Fin m → ℕ}
    (h : Survives G A B r m x y) : SameLook G A B x y := by
  cases r with
  | zero => exact h
  | succ r => exact (surv_succ.1 h).1

theorem term_var {m : ℕ} (t : (orbLang G k).Term (Empty ⊕ Fin m)) :
    ∃ i : Fin m, t = FirstOrder.Language.Term.var (Sum.inr i) := by
  cases t with
  | var a =>
    rcases a with a | i
    · exact a.elim
    · exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

theorem holds_inv {A B : Set (Fin k → ℕ)} {m l : ℕ} {x y : Fin m → ℕ} (R : OrbRel G k l)
    (σ : Fin l → Fin m) (h : SameLook G A B x y) :
    Holds (Car G A) R (fun i => x (σ i)) ↔ Holds (Car G B) R (fun i => y (σ i)) := by
  cases R with
  | orb q =>
    show cls G (fun i => x (σ i)) = q ↔ cls G (fun i => y (σ i)) = q
    rw [cls_reindex σ h.1]
  | mem => exact h.2 σ

theorem formula_inv {m : ℕ} (φ : (orbLang G k).BoundedFormula Empty m) :
    ∃ r0 : ℕ, ∀ r, r0 ≤ r → ∀ (A B : Set (Fin k → ℕ)) (x y : Fin m → ℕ)
      (v : Empty → Car G A) (w : Empty → Car G B), Survives G A B r m x y →
      (BoundedFormula.Realize (M := Car G A) φ v x ↔
        BoundedFormula.Realize (M := Car G B) φ w y) := by
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨i, hi⟩ := term_var t₁
    obtain ⟨j, hj⟩ := term_var t₂
    refine ⟨0, fun r _ A B x y v w h => ?_⟩
    rw [hi, hj]
    obtain ⟨g, -, hg⟩ := (surv_look h).1
    have e : x i = x j ↔ y i = y j :=
      ⟨fun e => (hg i).symm.trans ((congrArg g e).trans (hg j)),
        fun e => g.injective ((hg i).trans (e.trans (hg j).symm))⟩
    exact e
  | rel R ts =>
    choose σ hσ using fun i => term_var (ts i)
    have hts : ts = fun i => FirstOrder.Language.Term.var (Sum.inr (σ i)) := funext hσ
    refine ⟨0, fun r _ A B x y v w h => ?_⟩
    rw [hts]
    exact holds_inv R σ (surv_look h)
  | imp f₁ f₂ ih₁ ih₂ =>
    obtain ⟨r1, h1⟩ := ih₁
    obtain ⟨r2, h2⟩ := ih₂
    refine ⟨max r1 r2, fun r hr A B x y v w h => ?_⟩
    have e1 := h1 r (le_trans (le_max_left _ _) hr) A B x y v w h
    have e2 := h2 r (le_trans (le_max_right _ _) hr) A B x y v w h
    exact ⟨fun H => BoundedFormula.realize_imp.2 fun H1 =>
        e2.1 (BoundedFormula.realize_imp.1 H (e1.2 H1)),
      fun H => BoundedFormula.realize_imp.2 fun H1 =>
        e2.2 (BoundedFormula.realize_imp.1 H (e1.1 H1))⟩
  | all f ih =>
    obtain ⟨r1, h1⟩ := ih
    refine ⟨r1 + 1, fun r hr A B x y v w h => ?_⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨-, hf, hb⟩ := surv_succ.1 h
    constructor
    · intro H
      refine BoundedFormula.realize_all.2 fun b => ?_
      obtain ⟨a, ha⟩ := hb b
      exact (h1 r' (by omega) A B _ _ v w ha).1 (BoundedFormula.realize_all.1 H a)
    · intro H
      refine BoundedFormula.realize_all.2 fun a => ?_
      obtain ⟨b, hb'⟩ := hf a
      exact (h1 r' (by omega) A B _ _ v w hb').2 (BoundedFormula.realize_all.1 H b)

abbrev Sat (G : Subgroup (Equiv.Perm ℕ)) {k m : ℕ} (A : Set (Fin k → ℕ))
    (φ : (orbLang G k).BoundedFormula Empty m) (x : Fin m → ℕ) : Prop :=
  BoundedFormula.Realize (M := Car G A) φ default x

/-- The formula itself or its negation, according to a Boolean. -/
def signed {L : FirstOrder.Language.{0, 0}} {m : ℕ} (b : Bool)
    (φ : L.BoundedFormula Empty m) : L.BoundedFormula Empty m :=
  match b with
  | true => φ
  | false => φ.not

theorem realize_signed {L : FirstOrder.Language.{0, 0}} {m : ℕ} {M : Type} [L.Structure M]
    {b : Bool} {φ : L.BoundedFormula Empty m} {v : Empty → M} {xs : Fin m → M} :
    (signed b φ).Realize v xs ↔ (b = true ↔ φ.Realize v xs) := by
  cases b with
  | true =>
    show φ.Realize v xs ↔ (true = true ↔ φ.Realize v xs)
    exact ⟨fun h => ⟨fun _ => h, fun _ => rfl⟩, fun h => h.1 rfl⟩
  | false =>
    show φ.not.Realize v xs ↔ (false = true ↔ φ.Realize v xs)
    rw [BoundedFormula.realize_not]
    exact ⟨fun h => ⟨fun e => absurd e (by simp), fun h' => absurd h' h⟩,
      fun h h' => absurd (h.2 h') (by simp)⟩

theorem detect_look (hO : Oligomorphic G) (k m : ℕ) :
    ∃ (ι : Type) (_ : Finite ι) (f : ι → (orbLang G k).BoundedFormula Empty m),
      ∀ (A B : Set (Fin k → ℕ)) (x y : Fin m → ℕ),
        (∀ i, (Sat G A (f i) x ↔ Sat G B (f i) y)) → SameLook G A B x y := by
  obtain ⟨s, hs⟩ := hO m
  refine ⟨{x : Fin m → ℕ // x ∈ s} ⊕ (Fin k → Fin m), inferInstance,
    Sum.elim (fun q => atom (OrbRel.orb (k := k) (cls G q.1)) id)
      (fun σ => atom (OrbRel.mem (G := G) (k := k)) σ), ?_⟩
  intro A B x y h
  constructor
  · obtain ⟨z, hz, hzx⟩ := hs x
    have h0 : cls G x = cls G z := cls_eq (so_symm hzx)
    have h1 : cls G y = cls G z := (h (Sum.inl ⟨z, hz⟩)).1 h0
    exact cls_exact (h0.trans h1.symm)
  · intro σ
    exact h (Sum.inr σ)

theorem detect (hO : Oligomorphic G) (k r : ℕ) : ∀ m : ℕ,
    ∃ (ι : Type) (_ : Finite ι) (f : ι → (orbLang G k).BoundedFormula Empty m),
      ∀ (A B : Set (Fin k → ℕ)) (x y : Fin m → ℕ),
        (∀ i, (Sat G A (f i) x ↔ Sat G B (f i) y)) → Survives G A B r m x y := by
  induction r with
  | zero =>
    intro m
    obtain ⟨ι, hι, f, hf⟩ := detect_look hO k m
    exact ⟨ι, hι, f, fun A B x y h => hf A B x y h⟩
  | succ r ih =>
    intro m
    obtain ⟨ι₀, hι₀, f₀, hf₀⟩ := detect_look hO k m
    obtain ⟨ι, hι, f, hf⟩ := ih (m + 1)
    have hc : ∀ t : ι → Bool, ∃ θ : (orbLang G k).BoundedFormula Empty (m + 1),
        ∀ (M : Type) [(orbLang G k).Structure M] (v : Empty → M) (xs : Fin (m + 1) → M),
          θ.Realize v xs ↔ ∀ i, (signed (t i) (f i)).Realize v xs :=
      fun t => exists_conj (fun i => signed (t i) (f i))
    choose θ hθ using hc
    have key : ∀ (A B : Set (Fin k → ℕ)) (x y : Fin m → ℕ),
        (∀ t, Sat G A (θ t).ex x → Sat G B (θ t).ex y) →
        ∀ a : ℕ, ∃ b : ℕ, ∀ i,
          (Sat G A (f i) (addPoint x a) ↔ Sat G B (f i) (addPoint y b)) := by
      classical
      intro A B x y h a
      have h1 : Sat G A (θ (fun i => decide (Sat G A (f i) (addPoint x a)))).ex x :=
        BoundedFormula.realize_ex.2
          ⟨a, (hθ _ _ _ _).2 fun i => realize_signed.2 decide_eq_true_iff⟩
      obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.1 (h _ h1)
      refine ⟨b, fun i => ?_⟩
      have hi := realize_signed.1 ((hθ _ _ _ _).1 hb i)
      exact decide_eq_true_iff.symm.trans hi
    refine ⟨ι₀ ⊕ (ι → Bool), inferInstance, Sum.elim f₀ (fun t => (θ t).ex), ?_⟩
    intro A B x y h
    refine surv_succ.2 ⟨hf₀ A B x y (fun i => h (Sum.inl i)), fun a => ?_, fun b => ?_⟩
    · obtain ⟨b, hb⟩ := key A B x y (fun t => (h (Sum.inr t)).1) a
      exact ⟨b, hf A B _ _ hb⟩
    · obtain ⟨a, ha⟩ := key B A y x (fun t => (h (Sum.inr t)).2) b
      exact ⟨a, hf A B _ _ (fun i => (ha i).symm)⟩

theorem elem_of_indist {A B : Set (Fin k → ℕ)} (h : Indist G A B) : Agrees G A (Car G B) := by
  intro φ hφ
  obtain ⟨r, hr⟩ := formula_inv (m := 0) φ
  exact (hr r le_rfl A B _ _ _ _ (h r _ _)).1 hφ

theorem indist_of_elem (hO : Oligomorphic G) {A B : Set (Fin k → ℕ)}
    (h : Agrees G A (Car G B)) : Indist G A B := by
  intro r x y
  have key : ∀ φ : (orbLang G k).BoundedFormula Empty 0, Sat G A φ x → Sat G B φ y := by
    intro φ hφ
    have h1 : ∀ z : Fin 0 → Car G A, BoundedFormula.Realize (M := Car G A) φ default z := by
      intro z
      have e : z = x := Subsingleton.elim (α := Fin 0 → ℕ) z x
      rw [e]
      exact hφ
    exact transfer h φ h1 y
  obtain ⟨ι, _, f, hf⟩ := detect hO k r 0
  refine hf A B x y fun i => ⟨key _, fun hB => ?_⟩
  by_contra hA
  exact BoundedFormula.realize_not.1 (key (f i).not (BoundedFormula.realize_not.2 hA)) hB

/-! ### Counting -/

theorem quot_exact {α : Type 1} {r : α → α → Prop} (h : Equivalence r) {a b : α}
    (e : Quot.mk r a = Quot.mk r b) : r a b := by
  have e' : r a a = r a b :=
    congrArg (Quot.lift (fun c => r a c) (fun c d hcd =>
      propext ⟨fun h1 => h.trans h1 hcd, fun h1 => h.trans h1 (h.symm hcd)⟩)) e
  exact Eq.mp e' (h.refl a)

theorem isoRel_equivalence {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Equivalence (CountableModelIsoRel T) := by
  refine ⟨fun M => ?_, fun {M N} h => ?_, fun {M N P} h h' => ?_⟩
  · exact Nonempty.intro (FirstOrder.Language.Equiv.refl _ _)
  · obtain ⟨e⟩ := h
    exact Nonempty.intro e.symm
  · obtain ⟨e⟩ := h
    obtain ⟨e'⟩ := h'
    exact Nonempty.intro (e'.comp e)

def toModel (A : Set (Fin k → ℕ)) (B : {B : Set (Fin k → ℕ) // Indist G A B}) :
    CountableModel ((orbLang G k).completeTheory (Car G A)) :=
  haveI : FirstOrder.Language.Theory.Model (Car G B.1)
      ((orbLang G k).completeTheory (Car G A)) :=
    ⟨fun φ hφ => elem_of_indist B.2 φ hφ⟩
  (⟨FirstOrder.Language.Theory.ModelType.of _ (Car G B.1), carCountable B.1⟩ :
    {M : FirstOrder.Language.Theory.ModelType.{0, 0, 0}
      ((orbLang G k).completeTheory (Car G A)) // Countable M})

def toClass (A : Set (Fin k → ℕ)) :
    RelationOrbits G A → CountableModelClasses ((orbLang G k).completeTheory (Car G A)) :=
  Quot.lift
    (fun B => Quot.mk (CountableModelIsoRel ((orbLang G k).completeTheory (Car G A)))
      (toModel A B))
    (fun B C h => Quot.sound
      (show CountableModelIsoRel _ (toModel A B) (toModel A C) from
        iso_of_moved (B := B.1) (C := C.1) h))

theorem toClass_bijective (hG : ClosedGroup G) (hO : Oligomorphic G) (A : Set (Fin k → ℕ)) :
    Function.Bijective (toClass (G := G) A) := by
  constructor
  · rintro ⟨B⟩ ⟨C⟩ h
    have h1 : CountableModelIsoRel _ (toModel A B) (toModel A C) :=
      quot_exact (isoRel_equivalence _) h
    obtain ⟨e⟩ := h1
    exact Quot.sound (moved_of_iso (B := B.1) (C := C.1) hG e)
  · rintro ⟨N⟩
    haveI : Countable N.1.Carrier := N.2
    have hN : Agrees G A N.1.Carrier := fun φ hφ => N.1.is_model.realize_of_mem φ hφ
    obtain ⟨B, ⟨e⟩⟩ := exists_iso hO hN
    have hB : Indist G A B :=
      indist_of_elem hO (fun φ hφ => (iso_sentence e φ).2 (hN φ hφ))
    exact ⟨Quot.mk _ ⟨B, hB⟩, Quot.sound
      (show CountableModelIsoRel _ (toModel A ⟨B, hB⟩) N from Nonempty.intro e)⟩

theorem main : Hypothesis → Result := by
  intro hyp G hG hO k A
  haveI := symbols_countable G k
  have hT : ((orbLang G k).completeTheory (Car G A)).IsComplete :=
    (FirstOrder.Language.completeTheory.isMaximal (orbLang G k) (Car G A)).isComplete
  have hc : Cardinal.lift.{1} (Cardinal.mk (RelationOrbits G A)) =
      Cardinal.lift.{0} (Cardinal.mk
        (CountableModelClasses ((orbLang G k).completeTheory (Car G A)))) :=
    Cardinal.lift_mk_eq'.2 ⟨Equiv.ofBijective _ (toClass_bijective hG hO A)⟩
  rw [Cardinal.lift_uzero] at hc
  rcases hyp (orbLang G k) ((orbLang G k).completeTheory (Car G A)) hT with h | h
  · left
    have h1 : Cardinal.lift.{1} (Cardinal.mk (RelationOrbits G A)) ≤
        Cardinal.lift.{1} Cardinal.aleph0.{0} := by
      rw [hc, Cardinal.lift_aleph0]
      exact h
    exact Cardinal.lift_le.1 h1
  · right
    have h1 : Cardinal.lift.{1} (Cardinal.mk (RelationOrbits G A)) =
        Cardinal.lift.{1} Cardinal.continuum.{0} := by
      rw [hc, Cardinal.lift_continuum]
      exact h
    exact Cardinal.lift_injective h1
