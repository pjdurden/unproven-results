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
/-- There is a set `I` and a map `v` from `ℕ`-valued functions on `I` to `ℕ` that commutes
with post-composition by every function `ℕ → ℕ` but is not evaluation at any point of `I`. -/
def Result : Prop :=
  ∃ (I : Type) (v : (I → ℕ) → ℕ),
    (∀ (f : ℕ → ℕ) (g : I → ℕ), v (f ∘ g) = f (v g)) ∧
    ∀ i : I, ∃ g : I → ℕ, v g ≠ g i

-- @@ Proof
open FirstOrder FirstOrder.Language

inductive Elt (I : Type) : Type
  | pt : I → Elt I
  | nat : ℕ → Elt I
  | fn : (I → ℕ) → Elt I
  | fib : (I → ℕ) → ℕ → Elt I

def ER {I : Type} : Elt I → Elt I → Prop
  | .pt i, .fib g n => g i = n
  | .nat a, .nat b => b = a ∨ b = a + 1
  | .nat a, .fib _ n => n = a
  | .fib g _, .fn h => h = g
  | .fn g, .fn h => h = g
  | _, _ => False

def relAux {I : Type} : {n : ℕ} → BinRel n → (Fin n → Elt I) → Prop
  | _, .rel, xs => ER (xs 0) (xs 1)

def eltStr (I : Type) : binLang.Structure (Elt I) where
  funMap := fun f => Empty.elim f
  RelMap := fun r xs => relAux r xs

def mkStr (I : Type) : BinStr := ⟨Elt I, eltStr I⟩

def rr : binLang.Relations 2 := BinRel.rel

def wX : binLang.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
def wY : binLang.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
def vX : binLang.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
def vY : binLang.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
def vQ : binLang.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr (Fin.last 0))

def at2 (a b : binLang.Term (Fin 2 ⊕ Fin 1)) : binLang.BoundedFormula (Fin 2) 1 :=
  BoundedFormula.rel rr ![a, b]

def fAt : binLang.Formula (Fin 2) := BoundedFormula.rel rr ![wX, wY]
def fEq : binLang.Formula (Fin 2) := BoundedFormula.equal wX wY

def fSub : binLang.Formula (Fin 2) :=
  BoundedFormula.all (BoundedFormula.imp (BoundedFormula.not (at2 vQ vQ))
    (BoundedFormula.imp (at2 vQ vX) (at2 vQ vY)))

def fZero : binLang.Formula (Fin 2) :=
  BoundedFormula.all (BoundedFormula.imp (at2 vQ vX) (BoundedFormula.equal vQ vX))

def fSing : binLang.Formula (Fin 2) :=
  BoundedFormula.all (BoundedFormula.imp (BoundedFormula.not (at2 vQ vQ))
    (BoundedFormula.imp (at2 vQ vX) (BoundedFormula.equal vQ vY)))

theorem realize_at (K : Type) (v : Fin 2 → (mkStr K).carrier) :
    Formula.Realize fAt v ↔ ER (v 0) (v 1) := Iff.rfl

theorem realize_eq (K : Type) (v : Fin 2 → (mkStr K).carrier) :
    Formula.Realize fEq v ↔ v 0 = v 1 := Iff.rfl

theorem realize_sub (K : Type) (v : Fin 2 → (mkStr K).carrier) :
    Formula.Realize fSub v ↔ ∀ q : Elt K, ¬ ER q q → ER q (v 0) → ER q (v 1) := Iff.rfl

theorem realize_zero (K : Type) (v : Fin 2 → (mkStr K).carrier) :
    Formula.Realize fZero v ↔ ∀ q : Elt K, ER q (v 0) → q = v 0 := Iff.rfl

theorem realize_sing (K : Type) (v : Fin 2 → (mkStr K).carrier) :
    Formula.Realize fSing v ↔ ∀ q : Elt K, ¬ ER q q → ER q (v 0) → q = v 1 := Iff.rfl

theorem er_fn_left {K : Type} {g : K → ℕ} {y : Elt K} (hr : ER (Elt.fn g) y) :
    y = Elt.fn g := by
  cases y with
  | pt k => exact (show False from hr).elim
  | nat b => exact (show False from hr).elim
  | fn h' => exact congrArg Elt.fn (show h' = g from hr)
  | fib h' m => exact (show False from hr).elim

theorem er_fib_left {K : Type} {g : K → ℕ} {m : ℕ} {y : Elt K} (hr : ER (Elt.fib g m) y) :
    y = Elt.fn g := by
  cases y with
  | pt k => exact (show False from hr).elim
  | nat b => exact (show False from hr).elim
  | fn h' => exact congrArg Elt.fn (show h' = g from hr)
  | fib h' m' => exact (show False from hr).elim

theorem er_nat_left {K : Type} {a : ℕ} {y : Elt K} (hr : ER (Elt.nat a) y) :
    y = Elt.nat a ∨ y = Elt.nat (a + 1) ∨ ∃ h : K → ℕ, y = Elt.fib h a := by
  cases y with
  | pt k => exact (show False from hr).elim
  | nat b =>
    rcases (show b = a ∨ b = a + 1 from hr) with hb | hb
    · exact Or.inl (by rw [hb])
    · exact Or.inr (Or.inl (by rw [hb]))
  | fn h' => exact (show False from hr).elim
  | fib h' m => exact Or.inr (Or.inr ⟨h', by rw [show m = a from hr]⟩)

theorem er_to_fib {K : Type} {f : K → ℕ} {n : ℕ} {y : Elt K} (hr : ER y (Elt.fib f n)) :
    (∃ k : K, y = Elt.pt k ∧ f k = n) ∨ y = Elt.nat n := by
  cases y with
  | pt k => exact Or.inl ⟨k, rfl, hr⟩
  | nat a => exact Or.inr (by rw [show n = a from hr])
  | fn h' => exact (show False from hr).elim
  | fib h' m => exact (show False from hr).elim

theorem er_to_nat {K : Type} {b : ℕ} {y : Elt K} (hr : ER y (Elt.nat b)) :
    ∃ a : ℕ, y = Elt.nat a ∧ (b = a ∨ b = a + 1) := by
  cases y with
  | pt k => exact (show False from hr).elim
  | nat a => exact ⟨a, rfl, hr⟩
  | fn h' => exact (show False from hr).elim
  | fib h' m => exact (show False from hr).elim

def vSet : Set BinStr := {A | ∃ κ : Cardinal.{0}, A = mkStr (Quotient.out κ)}

theorem vSet_not_small : ¬ Small.{0} (↥vSet) := by
  intro hs
  haveI := hs
  have hb : BddAbove ((fun A : BinStr => Cardinal.mk A.carrier) '' vSet) := by
    first
      | exact Cardinal.bddAbove_of_small _
      | exact Cardinal.bddAbove_iff_small.mpr inferInstance
  obtain ⟨b, hb⟩ := hb
  have hmem : mkStr (Quotient.out ((2 : Cardinal.{0}) ^ b)) ∈ vSet :=
    show ∃ κ : Cardinal.{0}, mkStr (Quotient.out ((2 : Cardinal.{0}) ^ b)) = mkStr (Quotient.out κ)
      from ⟨_, rfl⟩
  have h1 := hb (Set.mem_image_of_mem (fun A : BinStr => Cardinal.mk A.carrier) hmem)
  have h2 : (2 : Cardinal.{0}) ^ b ≤ Cardinal.mk (Elt (Quotient.out ((2 : Cardinal.{0}) ^ b))) :=
    (Cardinal.mk_out ((2 : Cardinal.{0}) ^ b)).symm.le.trans
      (Cardinal.mk_le_of_injective (f := Elt.pt) (fun a c h => Elt.pt.inj h))
  exact absurd (h2.trans h1) (not_le.mpr (Cardinal.cantor b))

theorem vop_core {I J : Type}
    (e : FirstOrder.Language.ElementaryEmbedding binLang (mkStr I).carrier (mkStr J).carrier) :
    Cardinal.mk I = Cardinal.mk J ∨
      ∃ v : (I → ℕ) → ℕ, (∀ (f : ℕ → ℕ) (g : I → ℕ), v (f ∘ g) = f (v g)) ∧
        ∀ i : I, ∃ g : I → ℕ, v g ≠ g i := by
  classical
  let jf : Elt I → Elt J := fun x => e x
  have hR : ∀ a b : Elt I, ER (jf a) (jf b) ↔ ER a b := by
    intro a b
    have h := e.map_formula fAt ![a, b]
    exact (realize_at J (jf ∘ ![a, b])).symm.trans (h.trans (realize_at I ![a, b]))
  have hinj : Function.Injective jf := by
    intro a b hab
    have h := e.map_formula fEq ![a, b]
    exact (realize_eq I ![a, b]).mp (h.mp ((realize_eq J (jf ∘ ![a, b])).mpr hab))
  have tSub : ∀ x y : Elt I, (∀ q : Elt I, ¬ ER q q → ER q x → ER q y) →
      ∀ q : Elt J, ¬ ER q q → ER q (jf x) → ER q (jf y) := fun x y h =>
    (realize_sub J (jf ∘ ![x, y])).mp
      ((e.map_formula fSub ![x, y]).mpr ((realize_sub I ![x, y]).mpr h))
  have tZero : ∀ x : Elt I, (∀ q : Elt I, ER q x → q = x) →
      ∀ q : Elt J, ER q (jf x) → q = jf x := fun x h =>
    (realize_zero J (jf ∘ ![x, x])).mp
      ((e.map_formula fZero ![x, x]).mpr ((realize_zero I ![x, x]).mpr h))
  have tSing : ∀ x y : Elt I, (∀ q : Elt I, ¬ ER q q → ER q x → q = y) →
      ∀ q : Elt J, ¬ ER q q → ER q (jf x) → q = jf y := fun x y h =>
    (realize_sing J (jf ∘ ![x, y])).mp
      ((e.map_formula fSing ![x, y]).mpr ((realize_sing I ![x, y]).mpr h))
  have hnat : ∀ n : ℕ, jf (Elt.nat n) = Elt.nat n := by
    have isnat : ∀ n : ℕ, ∃ m : ℕ, jf (Elt.nat n) = Elt.nat m := by
      intro n
      have hl : ER (jf (Elt.nat n)) (jf (Elt.nat n)) := (hR _ _).mpr (Or.inl rfl)
      have hs : ER (jf (Elt.nat n)) (jf (Elt.nat (n + 1))) := (hR _ _).mpr (Or.inr rfl)
      rcases hx : jf (Elt.nat n) with k | m | g | ⟨g, m⟩
      · rw [hx] at hl; exact (show False from hl).elim
      · exact ⟨m, by first | exact hx | rfl⟩
      · rw [hx] at hs
        exact absurd (Elt.nat.inj (hinj ((er_fn_left hs).trans hx.symm))) (by omega)
      · rw [hx] at hl; exact (show False from hl).elim
    have z0 : jf (Elt.nat 0) = Elt.nat 0 := by
      obtain ⟨c, hc⟩ := isnat 0
      have hA : ∀ q : Elt I, ER q (Elt.nat 0) → q = Elt.nat 0 := by
        intro q hq
        obtain ⟨a, rfl, ha⟩ := er_to_nat hq
        rcases ha with ha | ha
        · rw [ha]
        · exact absurd ha (by omega)
      have hz := tZero (Elt.nat 0) hA
      rw [hc] at hz
      rw [hc]
      cases c with
      | zero => rfl
      | succ c' =>
        have h' := hz (Elt.nat c') (Or.inr rfl)
        exact absurd (Elt.nat.inj h') (by omega)
    intro n
    induction n with
    | zero => exact z0
    | succ n ih =>
      obtain ⟨m, hm⟩ := isnat (n + 1)
      have hs : ER (jf (Elt.nat n)) (jf (Elt.nat (n + 1))) := (hR _ _).mpr (Or.inr rfl)
      rw [ih, hm] at hs
      rcases (show m = n ∨ m = n + 1 from hs) with h | h
      · subst h
        exact absurd (Elt.nat.inj (hinj (hm.trans ih.symm))) (by omega)
      · rw [hm, h]
  have hfib : ∀ g : I → ℕ, ∃ H : J → ℕ, jf (Elt.fn g) = Elt.fn H ∧
      ∀ n : ℕ, jf (Elt.fib g n) = Elt.fib H n := by
    intro g
    have key : ∀ n : ℕ, ∃ H : J → ℕ,
        jf (Elt.fib g n) = Elt.fib H n ∧ jf (Elt.fn g) = Elt.fn H := by
      intro n
      have h1 : ER (jf (Elt.nat n)) (jf (Elt.fib g n)) := (hR _ _).mpr rfl
      have h2 : ER (jf (Elt.fib g n)) (jf (Elt.fn g)) := (hR _ _).mpr rfl
      have h3 : ¬ ER (jf (Elt.fib g n)) (jf (Elt.fib g n)) :=
        fun h => (show False from (hR _ _).mp h)
      rw [hnat] at h1
      rcases er_nat_left h1 with h | h | ⟨H, h⟩
      · rw [h] at h3; exact (h3 (Or.inl rfl)).elim
      · rw [h] at h3; exact (h3 (Or.inl rfl)).elim
      · rw [h] at h2
        exact ⟨H, h, er_fib_left h2⟩
    obtain ⟨H, -, hH⟩ := key 0
    refine ⟨H, hH, fun n => ?_⟩
    obtain ⟨H', h1, h2⟩ := key n
    rw [hH] at h2
    obtain rfl := Elt.fn.inj h2
    exact h1
  have hpt : ∀ i : I, ∃ k : J, jf (Elt.pt i) = Elt.pt k := by
    intro i
    obtain ⟨H, -, hH⟩ := hfib (fun _ => 0)
    have h1 : ER (jf (Elt.pt i)) (jf (Elt.fib (fun _ => 0) 0)) := (hR _ _).mpr rfl
    have h3 : ¬ ER (jf (Elt.pt i)) (jf (Elt.pt i)) :=
      fun h => (show False from (hR _ _).mp h)
    rw [hH] at h1
    rcases er_to_fib h1 with ⟨k, hk, -⟩ | h
    · exact ⟨k, hk⟩
    · rw [h] at h3; exact (h3 (Or.inl rfl)).elim
  choose φ hφ using hpt
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h : jf (Elt.pt a) = jf (Elt.pt b) := by rw [hφ a, hφ b, hab]
    exact Elt.pt.inj (hinj h)
  by_cases hsurj : Function.Surjective φ
  · exact Or.inl (Cardinal.mk_congr (Equiv.ofBijective φ ⟨hφinj, hsurj⟩))
  · right
    simp only [Function.Surjective, not_forall, not_exists] at hsurj
    obtain ⟨p, hp⟩ := hsurj
    choose Hf hHfn hHfib using hfib
    refine ⟨fun g => Hf g p, ?_, ?_⟩
    · intro f g
      show Hf (f ∘ g) p = f (Hf g p)
      have hA : ∀ q : Elt I, ¬ ER q q → ER q (Elt.fib g (Hf g p)) →
          ER q (Elt.fib (f ∘ g) (f (Hf g p))) := by
        intro q hq h
        rcases er_to_fib h with ⟨k, rfl, hk⟩ | rfl
        · show f (g k) = f (Hf g p)
          rw [hk]
        · exact (hq (Or.inl rfl)).elim
      have hp1 : ER (Elt.pt p) (jf (Elt.fib g (Hf g p))) := by
        rw [hHfib]; first | exact rfl | skip
      have hB := tSub _ _ hA (Elt.pt p) (fun h => h) hp1
      rw [hHfib] at hB
      exact hB
    · intro i
      refine ⟨fun x => if x = i then 1 else 0, fun hv => ?_⟩
      have hv' : Hf (fun x => if x = i then 1 else 0) p = 1 := by simpa using hv
      have hA : ∀ q : Elt I, ¬ ER q q →
          ER q (Elt.fib (fun x => if x = i then 1 else 0) 1) → q = Elt.pt i := by
        intro q hq h
        rcases er_to_fib h with ⟨k, rfl, hk⟩ | rfl
        · by_cases hki : k = i
          · rw [hki]
          · simp [hki] at hk
        · exact (hq (Or.inl rfl)).elim
      have hp1 : ER (Elt.pt p) (jf (Elt.fib (fun x => if x = i then 1 else 0) 1)) := by
        rw [hHfib]; first | exact hv' | skip
      have hB := tSing _ _ hA (Elt.pt p) (fun h => h) hp1
      rw [hφ i] at hB
      exact hp i (Elt.pt.inj hB).symm

theorem main : Hypothesis → Result := by
  intro hV
  obtain ⟨A, hA, B, hB, hne, ⟨e⟩⟩ := hV vSet vSet_not_small
  obtain ⟨κ, rfl⟩ : ∃ κ : Cardinal.{0}, A = mkStr (Quotient.out κ) := hA
  obtain ⟨μ, rfl⟩ : ∃ μ : Cardinal.{0}, B = mkStr (Quotient.out μ) := hB
  rcases vop_core e with h | h
  · rw [Cardinal.mk_out, Cardinal.mk_out] at h
    subst h
    exact absurd rfl hne
  · obtain ⟨v, hv1, hv2⟩ := h
    exact ⟨Quotient.out κ, v, hv1, hv2⟩
