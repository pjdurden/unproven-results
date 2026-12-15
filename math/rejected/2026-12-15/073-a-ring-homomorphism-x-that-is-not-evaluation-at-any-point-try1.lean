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
/-- There is a set `X` and a unital ring homomorphism from the ring of all integer valued
functions on `X` to the integers which is not evaluation at any point of `X`. -/
def Result : Prop :=
  ∃ (X : Type) (φ : (X → ℤ) →+* ℤ), ∀ x : X, ∃ f : X → ℤ, φ f ≠ f x

-- @@ Proof
/-- Points of `X` together with pairs (integer valued function, integer). -/
abbrev Car (X : Type) : Type := X ⊕ ((X → ℤ) × ℤ)

/-- The single binary relation. -/
def ER (X : Type) : Car X → Car X → Prop
  | Sum.inl x, Sum.inl y => x = y
  | Sum.inl x, Sum.inr q => q.1 x = q.2
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr p, Sum.inr q => q.1 = p.1 ∧ q.2 = p.2 + 1

theorem ER_ll (X : Type) (x y : X) : ER X (Sum.inl x) (Sum.inl y) ↔ x = y := Iff.rfl

theorem ER_lr (X : Type) (x : X) (q : (X → ℤ) × ℤ) :
    ER X (Sum.inl x) (Sum.inr q) ↔ q.1 x = q.2 := Iff.rfl

theorem ER_rr (X : Type) (p q : (X → ℤ) × ℤ) :
    ER X (Sum.inr p) (Sum.inr q) ↔ q.1 = p.1 ∧ q.2 = p.2 + 1 := Iff.rfl

theorem ER_irr (X : Type) (p : (X → ℤ) × ℤ) : ¬ ER X (Sum.inr p) (Sum.inr p) := by
  intro h
  have h2 : p.2 = p.2 + 1 := ((ER_rr X p p).1 h).2
  omega

def relInterp (X : Type) : (n : ℕ) → BinRel n → (Fin n → Car X) → Prop
  | _, BinRel.rel, v => ER X (v 0) (v 1)

def strOf (X : Type) : binLang.Structure (Car X) where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {n} r v => relInterp X n r v

def evalStr (X : Type) : BinStr := ⟨Car X, strOf X⟩

def relSym : binLang.Relations 2 := BinRel.rel

theorem rel_iff (X : Type) (v : Fin 2 → (evalStr X).carrier) :
    FirstOrder.Language.Structure.RelMap relSym v ↔ ER X (v 0) (v 1) := Iff.rfl

/-- Every point related to `a` and `b` is related to `d`. -/
def Chi (X : Type) (a b d : Car X) : Prop :=
  ∀ y : Car X, ER X y y → ER X y a → ER X y b → ER X y d

def tm (i : Fin 3) : binLang.Term (Fin 3 ⊕ Fin 1) :=
  FirstOrder.Language.Term.var (Sum.inl i)

def ty : binLang.Term (Fin 3 ⊕ Fin 1) :=
  FirstOrder.Language.Term.var (Sum.inr 0)

def atm (s t : binLang.Term (Fin 3 ⊕ Fin 1)) : binLang.BoundedFormula (Fin 3) 1 :=
  FirstOrder.Language.BoundedFormula.rel relSym ![s, t]

def chiF : binLang.Formula (Fin 3) :=
  FirstOrder.Language.BoundedFormula.all
    ((atm ty ty).imp ((atm ty (tm 0)).imp ((atm ty (tm 1)).imp (atm ty (tm 2)))))

theorem chiF_realize (X : Type) (v : Fin 3 → (evalStr X).carrier) :
    chiF.Realize v ↔ Chi X (v 0) (v 1) (v 2) := by
  exact Iff.rfl

/-- All that is used about the elementary embedding. -/
theorem transfer (X Y : Type)
    (j : FirstOrder.Language.ElementaryEmbedding binLang
      (evalStr X).carrier (evalStr Y).carrier) :
    ∃ J : Car X → Car Y, Function.Injective J ∧
      (∀ a b, ER Y (J a) (J b) ↔ ER X a b) ∧
      (∀ a b d, Chi X a b d → Chi Y (J a) (J b) (J d)) := by
  refine ⟨fun a => j a, ?_, ?_, ?_⟩
  · intro a b h
    exact j.injective h
  · intro a b
    have h := j.map_rel relSym ![a, b]
    exact ((rel_iff Y (j ∘ ![a, b])).symm.trans h).trans (rel_iff X ![a, b])
  · intro a b d h
    have h1 := (chiF_realize X ![a, b, d]).2 h
    have h2 := (j.map_formula chiF ![a, b, d]).2 h1
    exact (chiF_realize Y (j ∘ ![a, b, d])).1 h2

/-- A point missed by the embedding gives the exotic ring homomorphism. -/
theorem hom_of_transfer {X Y : Type} (J : Car X → Car Y)
    (hR : ∀ a b, ER Y (J a) (J b) ↔ ER X a b)
    (hC : ∀ a b d, Chi X a b d → Chi Y (J a) (J b) (J d))
    (c : Y) (hc : ∀ x : X, J (Sum.inl x) ≠ Sum.inl c) :
    ∃ φ : (X → ℤ) →+* ℤ, ∀ x : X, ∃ f : X → ℤ, φ f ≠ f x := by
  classical
  have h1 : ∀ (f : X → ℤ) (n : ℤ), ∃ q : (Y → ℤ) × ℤ,
      J (Sum.inr (f, n)) = Sum.inr q := by
    intro f n
    obtain ⟨z, hz⟩ : ∃ z, z = J (Sum.inr (f, n)) := ⟨_, rfl⟩
    rcases z with y | q
    · exfalso
      have hh : ER Y (Sum.inl y) (Sum.inl y) := (ER_ll Y y y).2 rfl
      rw [hz] at hh
      exact ER_irr X (f, n) ((hR _ _).1 hh)
    · exact ⟨q, hz.symm⟩
  choose Q hQ using h1
  have hstep : ∀ (f : X → ℤ) (n : ℤ),
      (Q f (n + 1)).1 = (Q f n).1 ∧ (Q f (n + 1)).2 = (Q f n).2 + 1 := by
    intro f n
    have h : ER X (Sum.inr (f, n)) (Sum.inr (f, n + 1)) :=
      (ER_rr X (f, n) (f, n + 1)).2 ⟨rfl, rfl⟩
    have h2 := (hR _ _).2 h
    rw [hQ f n, hQ f (n + 1)] at h2
    exact (ER_rr Y _ _).1 h2
  have hQn : ∀ (f : X → ℤ) (n : ℤ),
      (Q f n).1 = (Q f 0).1 ∧ (Q f n).2 = (Q f 0).2 + n := by
    intro f n
    refine Int.induction_on n ?_ ?_ ?_
    · exact ⟨rfl, by simp⟩
    · intro k ih
      have h := hstep f (k : ℤ)
      have h3 := h.2
      have h4 := ih.2
      exact ⟨h.1.trans ih.1, by linarith⟩
    · intro k ih
      have h := hstep f (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      have h3 := h.2
      have h4 := ih.2
      exact ⟨h.1.symm.trans ih.1, by linarith⟩
  obtain ⟨V, hVdef⟩ : ∃ V : (X → ℤ) → ℤ, ∀ f, V f = (Q f 0).1 c - (Q f 0).2 :=
    ⟨fun f => (Q f 0).1 c - (Q f 0).2, fun _ => rfl⟩
  have hV : ∀ (f : X → ℤ) (n : ℤ),
      ER Y (Sum.inl c) (J (Sum.inr (f, n))) ↔ V f = n := by
    intro f n
    rw [hQ f n, ER_lr, (hQn f n).1, (hQn f n).2, hVdef f]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have key : ∀ (f g h : X → ℤ) (n m k : ℤ),
      (∀ x, f x = n → g x = m → h x = k) → V f = n → V g = m → V h = k := by
    intro f g h n m k H hf hg
    have hchi : Chi X (Sum.inr (f, n)) (Sum.inr (g, m)) (Sum.inr (h, k)) := by
      intro y hy h1 h2
      rcases y with x | p
      · exact (ER_lr X x (h, k)).2
          (H x ((ER_lr X x (f, n)).1 h1) ((ER_lr X x (g, m)).1 h2))
      · exact absurd hy (ER_irr X p)
    have hd := hC _ _ _ hchi
    exact (hV h k).1
      (hd (Sum.inl c) ((ER_ll Y c c).2 rfl) ((hV f n).2 hf) ((hV g m).2 hg))
  have hone : V 1 = 1 := key 1 1 1 (V 1) (V 1) 1 (fun _ _ _ => rfl) rfl rfl
  have hzero : V 0 = 0 := key 0 0 0 (V 0) (V 0) 0 (fun _ _ _ => rfl) rfl rfl
  have hadd : ∀ f g : X → ℤ, V (f + g) = V f + V g := fun f g =>
    key f g (f + g) (V f) (V g) (V f + V g)
      (fun x h1 h2 => by rw [Pi.add_apply, h1, h2]) rfl rfl
  have hmul : ∀ f g : X → ℤ, V (f * g) = V f * V g := fun f g =>
    key f g (f * g) (V f) (V g) (V f * V g)
      (fun x h1 h2 => by rw [Pi.mul_apply, h1, h2]) rfl rfl
  refine ⟨{ toFun := V, map_one' := hone, map_mul' := hmul,
            map_zero' := hzero, map_add' := hadd }, ?_⟩
  intro x
  obtain ⟨f0, hf0⟩ : ∃ f0 : X → ℤ, ∀ y, f0 y = if y = x then (1 : ℤ) else 0 :=
    ⟨fun y => if y = x then (1 : ℤ) else 0, fun _ => rfl⟩
  refine ⟨f0, ?_⟩
  intro h
  have hv1 : V f0 = 1 := by
    have h2 : V f0 = f0 x := h
    rw [h2, hf0, if_pos rfl]
  have hchi : Chi X (Sum.inr (f0, 1)) (Sum.inr (f0, 1)) (Sum.inl x) := by
    intro y hy h2 _
    rcases y with z | p
    · have h3 : f0 z = 1 := (ER_lr X z (f0, 1)).1 h2
      refine (ER_ll X z x).2 ?_
      by_contra hne
      rw [hf0, if_neg hne] at h3
      exact zero_ne_one h3
    · exact absurd hy (ER_irr X p)
  have hd := hC _ _ _ hchi
  have h4 := hd (Sum.inl c) ((ER_ll Y c c).2 rfl) ((hV f0 1).2 hv1) ((hV f0 1).2 hv1)
  have h5 : ER Y (J (Sum.inl x)) (J (Sum.inl x)) := (hR _ _).2 ((ER_ll X x x).2 rfl)
  obtain ⟨z, hz⟩ : ∃ z, z = J (Sum.inl x) := ⟨_, rfl⟩
  rcases z with y | q
  · rw [← hz] at h4
    have hcy : c = y := (ER_ll Y c y).1 h4
    exact hc x (hz.symm.trans (congrArg Sum.inl hcy.symm))
  · rw [← hz] at h5
    exact ER_irr Y q h5

/-- A set of each cardinality. -/
def rep (c : Cardinal.{0}) : Type := c.out

theorem mk_rep (c : Cardinal.{0}) : Cardinal.mk (rep c) = c := Cardinal.mk_out c

theorem bound_of_small (S : Set BinStr) (h : Small.{0} ↥S) :
    ∃ T : Type, ∀ A ∈ S, Cardinal.mk A.carrier ≤ Cardinal.mk T := by
  haveI := h
  obtain ⟨e⟩ : Nonempty (↥S ≃ Shrink.{0} ↥S) := ⟨equivShrink ↥S⟩
  refine ⟨Σ t : Shrink.{0} ↥S, (e.symm t).1.carrier, ?_⟩
  intro A hA
  obtain ⟨t, ht⟩ := e.symm.surjective ⟨A, hA⟩
  have hc : A = (e.symm t).1 := (congrArg Subtype.val ht).symm
  rw [hc]
  refine Cardinal.mk_le_of_injective
    (f := fun x : (e.symm t).1.carrier =>
      (Sigma.mk t x : Σ t : Shrink.{0} ↥S, (e.symm t).1.carrier)) ?_
  intro x y hxy
  exact eq_of_heq (Sigma.mk.inj hxy).2

theorem le_car (X : Type) : Cardinal.mk X ≤ Cardinal.mk (evalStr X).carrier :=
  Cardinal.mk_le_of_injective (f := (Sum.inl : X → Car X)) Sum.inl_injective

theorem not_small_class :
    ¬ Small.{0} ↥(Set.range fun c : Cardinal.{0} => evalStr (rep c)) := by
  intro h
  obtain ⟨T, hT⟩ := bound_of_small _ h
  have h1 := hT (evalStr (rep ((2 : Cardinal.{0}) ^ Cardinal.mk T))) ⟨_, rfl⟩
  have h2 := le_car (rep ((2 : Cardinal.{0}) ^ Cardinal.mk T))
  have h3 := (mk_rep ((2 : Cardinal.{0}) ^ Cardinal.mk T)).ge
  exact absurd (h3.trans (h2.trans h1)) (not_le_of_gt (Cardinal.cantor (Cardinal.mk T)))

theorem main : Hypothesis → Result := by
  intro H
  obtain ⟨A, hA, B, hB, hAB, ⟨j⟩⟩ :=
    H (Set.range fun c : Cardinal.{0} => evalStr (rep c)) not_small_class
  obtain ⟨c, rfl⟩ := hA
  obtain ⟨d, rfl⟩ := hB
  have hcd : c ≠ d := by
    intro h
    apply hAB
    subst h
    rfl
  obtain ⟨J, hJ, hR, hC⟩ := transfer (rep c) (rep d) j
  have hpt : ∀ x : rep c, ∃ y : rep d, J (Sum.inl x) = Sum.inl y := by
    intro x
    have h5 : ER (rep d) (J (Sum.inl x)) (J (Sum.inl x)) :=
      (hR _ _).2 ((ER_ll (rep c) x x).2 rfl)
    obtain ⟨z, hz⟩ : ∃ z, z = J (Sum.inl x) := ⟨_, rfl⟩
    rcases z with y | q
    · exact ⟨y, hz.symm⟩
    · rw [← hz] at h5
      exact absurd h5 (ER_irr (rep d) q)
  choose p hp using hpt
  have hpi : Function.Injective p := by
    intro a b h
    have h2 : J (Sum.inl a) = J (Sum.inl b) := by
      rw [hp a, hp b, h]
    exact Sum.inl.inj (hJ h2)
  have hns : ¬ Function.Surjective p := by
    intro hs
    have h := Cardinal.mk_congr (Equiv.ofBijective p ⟨hpi, hs⟩)
    rw [mk_rep, mk_rep] at h
    exact hcd h
  obtain ⟨y, hy⟩ : ∃ y : rep d, ∀ x : rep c, p x ≠ y := by
    by_contra hcon
    apply hns
    intro y
    by_contra hy
    exact hcon ⟨y, fun x hx => hy ⟨x, hx⟩⟩
  obtain ⟨φ, hφ⟩ := hom_of_transfer J hR hC y
    (fun x hx => hy x (Sum.inl.inj ((hp x).symm.trans hx)))
  exact ⟨rep c, φ, hφ⟩
