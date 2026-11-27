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
/-- Some set carries a countably additive, two-valued probability measure that is defined
on all of its subsets and vanishes on points. -/
def Result : Prop :=
  ∃ (X : Type) (μ : Set X → ℝ),
    μ Set.univ = 1 ∧
    (∀ x : X, μ ({x} : Set X) = 0) ∧
    (∀ S : Set X, μ S = 0 ∨ μ S = 1) ∧
    ∀ A : ℕ → Set X, (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      HasSum (fun i => μ (A i)) (μ (⋃ i, A i))

-- @@ Proof
/-- Concrete codes for first-order formulas in one binary relation. -/
inductive Fm : Type
  | fls : Fm
  | rel : ℕ → ℕ → Fm
  | imp : Fm → Fm → Fm
  | all : Fm → Fm

def vcons {M : Type} (a : M) (v : ℕ → M) : ℕ → M
  | 0 => a
  | k + 1 => v k

def vsat {M : Type} (R : M → M → Prop) : Fm → (ℕ → M) → Prop
  | Fm.fls, _ => False
  | Fm.rel i j, v => R (v i) (v j)
  | Fm.imp p q, v => vsat R p v → vsat R q v
  | Fm.all p, v => ∀ a, vsat R p (vcons a v)

def relSym : binLang.Relations 2 := BinRel.rel

def shiftEnv {n : ℕ} (env : ℕ → ℕ ⊕ Fin n) : ℕ → ℕ ⊕ Fin (n + 1)
  | 0 => Sum.inr (Fin.last n)
  | k + 1 => Sum.map id Fin.castSucc (env k)

def atomTs {n : ℕ} (s t : ℕ ⊕ Fin n) : Fin 2 → binLang.Term (ℕ ⊕ Fin n) :=
  ![FirstOrder.Language.Term.var s, FirstOrder.Language.Term.var t]

def vatom {n : ℕ} (s t : ℕ ⊕ Fin n) : binLang.BoundedFormula ℕ n :=
  FirstOrder.Language.BoundedFormula.rel relSym (atomTs s t)

def toBF : Fm → (n : ℕ) → (ℕ → ℕ ⊕ Fin n) → binLang.BoundedFormula ℕ n
  | Fm.fls, _, _ => FirstOrder.Language.BoundedFormula.falsum
  | Fm.rel i j, _, env => vatom (env i) (env j)
  | Fm.imp p q, n, env =>
      FirstOrder.Language.BoundedFormula.imp (toBF p n env) (toBF q n env)
  | Fm.all p, n, env =>
      FirstOrder.Language.BoundedFormula.all (toBF p (n + 1) (shiftEnv env))

def relOf (A : BinStr) (a b : A.carrier) : Prop :=
  FirstOrder.Language.Structure.RelMap relSym ![a, b]

theorem realize_toBF (A : BinStr) (p : Fm) :
    ∀ (n : ℕ) (env : ℕ → ℕ ⊕ Fin n) (v : ℕ → A.carrier) (xs : Fin n → A.carrier),
      (toBF p n env).Realize v xs ↔
        vsat (relOf A) p (fun k => Sum.elim v xs (env k)) := by
  induction p with
  | fls => intro n env v xs; exact Iff.rfl
  | rel i j =>
    intro n env v xs
    have h : (fun t => FirstOrder.Language.Term.realize (Sum.elim v xs)
        (atomTs (env i) (env j) t)) =
        ![Sum.elim v xs (env i), Sum.elim v xs (env j)] := by
      funext t
      fin_cases t <;> rfl
    show FirstOrder.Language.Structure.RelMap relSym
        (fun t => FirstOrder.Language.Term.realize (Sum.elim v xs)
          (atomTs (env i) (env j) t)) ↔
      FirstOrder.Language.Structure.RelMap relSym
        ![Sum.elim v xs (env i), Sum.elim v xs (env j)]
    rw [h]
  | imp p q ihp ihq =>
    intro n env v xs
    have h := imp_congr (ihp n env v xs) (ihq n env v xs)
    exact h
  | all p ih =>
    intro n env v xs
    have key : ∀ a : A.carrier,
        (toBF p (n + 1) (shiftEnv env)).Realize v
          (Fin.snoc (α := fun _ => A.carrier) xs a) ↔
        vsat (relOf A) p (vcons a (fun k => Sum.elim v xs (env k))) := by
      intro a
      have e : (fun k => Sum.elim v (Fin.snoc (α := fun _ => A.carrier) xs a)
          (shiftEnv env k)) = vcons a (fun k => Sum.elim v xs (env k)) := by
        funext k
        cases k with
        | zero =>
          show Fin.snoc (α := fun _ => A.carrier) xs a (Fin.last n) = a
          simp
        | succ k =>
          show Sum.elim v (Fin.snoc (α := fun _ => A.carrier) xs a)
            (Sum.map id Fin.castSucc (env k)) = Sum.elim v xs (env k)
          cases env k with
          | inl m => rfl
          | inr m =>
            show Fin.snoc (α := fun _ => A.carrier) xs a (Fin.castSucc m) = xs m
            simp
      rw [← e]
      exact ih _ _ _ _
    have h := forall_congr' key
    exact h

theorem transfer {A B : BinStr}
    (j : FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)
    (p : Fm) (v : ℕ → A.carrier) (h : vsat (relOf A) p v) :
    vsat (relOf B) p (fun k => j (v k)) := by
  have h1 : (toBF p 0 Sum.inl).Realize v (Fin.elim0 : Fin 0 → A.carrier) :=
    (realize_toBF A p 0 Sum.inl v _).mpr h
  have h2 := (j.map_boundedFormula (toBF p 0 Sum.inl) v
    (Fin.elim0 : Fin 0 → A.carrier)).mpr h1
  exact (realize_toBF B p 0 Sum.inl _ _).mp h2

abbrev Car (X : Type) : Type := (X × ℕ) ⊕ (X → ℕ)

def vE {X : Type} : Car X → Car X → Prop
  | Sum.inl p, Sum.inl q => p.1 = q.1 ∧ p.2 ≤ q.2
  | Sum.inr f, Sum.inl p => f p.1 = p.2
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inr _ => False

def pt {X : Type} (x : X) (n : ℕ) : Car X := Sum.inl (x, n)
def fn {X : Type} (f : X → ℕ) : Car X := Sum.inr f

theorem E_pp {X : Type} {x y : X} {a b : ℕ} :
    vE (pt x a) (pt y b) ↔ x = y ∧ a ≤ b := Iff.rfl

theorem E_fp {X : Type} {f : X → ℕ} {x : X} {a : ℕ} :
    vE (fn f) (pt x a) ↔ f x = a := Iff.rfl

theorem E_xf {X : Type} (a : Car X) (f : X → ℕ) : ¬ vE a (fn f) := by
  rcases a with p | g
  · exact fun h => h
  · exact fun h => h

theorem fp {X : Type} {f : X → ℕ} {e : Car X} (h : vE (fn f) e) :
    ∃ x, e = pt x (f x) := by
  rcases e with ⟨x, a⟩ | g
  · have h' : f x = a := h
    subst h'
    exact ⟨x, rfl⟩
  · exact False.elim h

theorem pe {X : Type} {x : X} {a : ℕ} {e : Car X} (h : vE (pt x a) e) :
    ∃ b, e = pt x b ∧ a ≤ b := by
  rcases e with ⟨y, b⟩ | g
  · have h' : x = y ∧ a ≤ b := h
    obtain ⟨h1, h2⟩ := h'
    subst h1
    exact ⟨b, rfl, h2⟩
  · exact False.elim h

theorem loop {X : Type} {z : Car X} (h : vE z z) : ∃ x a, z = pt x a := by
  rcases z with ⟨x, a⟩ | g
  · exact ⟨x, a, rfl⟩
  · exact False.elim h

def relInterp {M : Type} (R : M → M → Prop) : (n : ℕ) → BinRel n → (Fin n → M) → Prop
  | _, BinRel.rel, a => R (a 0) (a 1)

def mkStr (X : Type) : BinStr where
  carrier := Car X
  str :=
    { funMap := fun {_} f _ => Empty.elim f
      RelMap := fun {n} r a => relInterp vE n r a }

theorem relOf_eq (X : Type) : (relOf (mkStr X) : Car X → Car X → Prop) = vE := by
  funext a b
  rfl

theorem transferE {X Y : Type}
    (j : FirstOrder.Language.ElementaryEmbedding binLang
      (mkStr X).carrier (mkStr Y).carrier)
    (p : Fm) (v : ℕ → Car X) (h : vsat vE p v) :
    vsat (M := Car Y) vE p (fun k => j (v k)) := by
  have h1 : vsat (M := Car X) (relOf (mkStr X)) p v := by
    rw [relOf_eq]; exact h
  have h3 : vsat (M := Car Y) (relOf (mkStr Y)) p (fun k => j (v k)) :=
    transfer j p v h1
  rw [relOf_eq] at h3
  exact h3

open Classical in
def ind {X : Type} (S : Set X) (x : X) : ℕ := if x ∈ S then 1 else 0

theorem ind_pos {X : Type} {S : Set X} {x : X} (h : x ∈ S) : ind S x = 1 := by
  unfold ind; exact if_pos h

theorem ind_neg {X : Type} {S : Set X} {x : X} (h : x ∉ S) : ind S x = 0 := by
  unfold ind; exact if_neg h

theorem ind_one {X : Type} {S : Set X} {x : X} (h : ind S x = 1) : x ∈ S := by
  by_contra hx
  rw [ind_neg hx] at h
  exact absurd h (by decide)

/-- Combinatorial extraction: from an elementary map to a "generalized point". -/
theorem core {X Y : Type} (J : Car X → Car Y)
    (hs : ∀ (p : Fm) (v : ℕ → Car X), vsat vE p v → vsat vE p (fun k => J (v k)))
    (hb : ¬ ∃ φ : X → Y, Function.Bijective φ) :
    ∃ P : (X → ℕ) → ℕ,
      (∀ (f h : X → ℕ) (n m : ℕ), (∀ x, f x = n → h x = m) → P f = n → P h = m) ∧
      ∀ x : X, P (ind {x}) ≠ 1 := by
  have hR : ∀ a b : Car X, vE a b → vE (J a) (J b) := fun a b h =>
    hs (Fm.rel 0 1) (vcons a (fun _ => b)) h
  have hN : ∀ a b : Car X, ¬ vE a b → ¬ vE (J a) (J b) := fun a b h =>
    hs (Fm.imp (Fm.rel 0 1) Fm.fls) (vcons a (fun _ => b)) h
  have hl : ∀ x : X, ∃ y b, J (pt x 0) = pt y b := fun x =>
    loop (hR _ _ (E_pp.mpr ⟨rfl, le_rfl⟩))
  have hr : ∀ f : X → ℕ, ∃ g, J (fn f) = fn g := by
    intro f
    have hn := hN (fn f) (fn f) (E_xf _ _)
    rcases hq : J (fn f) with q | g
    · rw [hq] at hn
      have hq2 : vE (Sum.inl q : Car Y) (Sum.inl q) :=
        (show q.1 = q.1 ∧ q.2 ≤ q.2 from ⟨rfl, le_rfl⟩)
      exact absurd hq2 hn
    · exact ⟨g, by first | rfl | exact hq⟩
  choose F hF using hr
  choose φ b hφ using hl
  have hinj : Function.Injective φ := by
    intro x x' hxx
    by_contra hne
    have h1 := hN (pt x 0) (pt x' 0) (fun h => hne (E_pp.mp h).1)
    have h2 := hN (pt x' 0) (pt x 0) (fun h => hne (E_pp.mp h).1.symm)
    rw [hφ, hφ] at h1 h2
    rcases le_total (b x) (b x') with h | h
    · exact h1 (E_pp.mpr ⟨hxx, h⟩)
    · exact h2 (E_pp.mpr ⟨hxx.symm, h⟩)
  have hns : ¬ Function.Surjective φ := fun h => hb ⟨φ, hinj, h⟩
  obtain ⟨y0, hy0⟩ := not_forall.mp hns
  have hfp : ∀ (f : X → ℕ) (y : Y), vE (J (fn f)) (pt y (F f y)) := by
    intro f y
    rw [hF]
    exact E_fp.mpr rfl
  have hpf : ∀ (f : X → ℕ) (y : Y) (a : ℕ), vE (J (fn f)) (pt y a) → F f y = a := by
    intro f y a h
    rw [hF] at h
    exact E_fp.mp h
  have K : ∀ n : ℕ, F (fun _ => n) y0 = n := by
    intro n
    induction n with
    | zero =>
      have src : ∀ e z : Car X, vE (fn (fun _ => 0)) e → vE z z → vE z e → vE e z := by
        intro e z h1 h2 h3
        obtain ⟨x, rfl⟩ := fp h1
        obtain ⟨y, c, rfl⟩ := loop h2
        have h4 := E_pp.mp h3
        exact E_pp.mpr ⟨h4.1.symm, Nat.zero_le c⟩
      have tgt : ∀ e z : Car Y, vE (J (fn (fun _ => 0))) e → vE z z → vE z e → vE e z :=
        hs (Fm.all (Fm.all (Fm.imp (Fm.rel 2 1) (Fm.imp (Fm.rel 0 0)
          (Fm.imp (Fm.rel 0 1) (Fm.rel 1 0))))))
          (fun _ => fn (fun _ => 0)) src
      have h := tgt (pt y0 (F (fun _ => 0) y0)) (pt y0 0) (hfp _ y0)
        (E_pp.mpr ⟨rfl, le_rfl⟩) (E_pp.mpr ⟨rfl, Nat.zero_le _⟩)
      exact Nat.le_zero.mp (E_pp.mp h).2
    | succ n ih =>
      have src1 : ∀ e e' : Car X, vE (fn (fun _ => n)) e → vE (fn (fun _ => n + 1)) e' →
          vE e' e → False := by
        intro e e' h1 h2 h3
        obtain ⟨x, rfl⟩ := fp h1
        obtain ⟨x', rfl⟩ := fp h2
        exact Nat.not_succ_le_self n (E_pp.mp h3).2
      have tgt1 : ∀ e e' : Car Y, vE (J (fn (fun _ => n))) e →
          vE (J (fn (fun _ => n + 1))) e' → vE e' e → False :=
        hs (Fm.all (Fm.all (Fm.imp (Fm.rel 2 1) (Fm.imp (Fm.rel 3 0)
          (Fm.imp (Fm.rel 0 1) Fm.fls)))))
          (vcons (fn (fun _ => n)) (fun _ => fn (fun _ => n + 1))) src1
      have src2 : ∀ e e' z : Car X, vE (fn (fun _ => n)) e →
          vE (fn (fun _ => n + 1)) e' → vE e z → vE z e' → (vE e' z → False) →
          vE z e := by
        intro e e' z h1 h2 h3 h4 h5
        obtain ⟨x, rfl⟩ := fp h1
        obtain ⟨x', rfl⟩ := fp h2
        obtain ⟨c, rfl, hc⟩ := pe h3
        have h6 := E_pp.mp h4
        have h7 : ¬ (n + 1 ≤ c) := fun h => h5 (E_pp.mpr ⟨h6.1.symm, h⟩)
        have h8 : c ≤ n := by omega
        exact E_pp.mpr ⟨rfl, h8⟩
      have tgt2 : ∀ e e' z : Car Y, vE (J (fn (fun _ => n))) e →
          vE (J (fn (fun _ => n + 1))) e' → vE e z → vE z e' → (vE e' z → False) →
          vE z e :=
        hs (Fm.all (Fm.all (Fm.all (Fm.imp (Fm.rel 3 2) (Fm.imp (Fm.rel 4 1)
          (Fm.imp (Fm.rel 2 0) (Fm.imp (Fm.rel 0 1)
            (Fm.imp (Fm.imp (Fm.rel 1 0) Fm.fls) (Fm.rel 0 2)))))))))
          (vcons (fn (fun _ => n)) (fun _ => fn (fun _ => n + 1))) src2
      have e1 : vE (J (fn (fun _ => n))) (pt y0 n) := by
        have h := hfp (fun _ => n) y0
        rw [ih] at h
        exact h
      obtain ⟨k, hk⟩ : ∃ k, F (fun _ => n + 1) y0 = k := ⟨_, rfl⟩
      have e2 : vE (J (fn (fun _ => n + 1))) (pt y0 k) := by
        have h := hfp (fun _ => n + 1) y0
        rw [hk] at h
        exact h
      rw [hk]
      have a1 : ¬ k ≤ n := fun h => tgt1 _ _ e1 e2 (E_pp.mpr ⟨rfl, h⟩)
      by_contra hne
      have hk1 : n + 1 ≤ k := by omega
      have hk2 : ¬ k ≤ n + 1 := by omega
      have a2 := tgt2 _ _ (pt y0 (n + 1)) e1 e2 (E_pp.mpr ⟨rfl, Nat.le_succ n⟩)
        (E_pp.mpr ⟨rfl, hk1⟩) (fun h => hk2 (E_pp.mp h).2)
      exact Nat.not_succ_le_self n (E_pp.mp a2).2
  have e0 : ∀ n : ℕ, vE (J (fn (fun _ => n))) (pt y0 n) := by
    intro n
    have h := hfp (fun _ => n) y0
    rw [K n] at h
    exact h
  refine ⟨fun f => F f y0, ?_, ?_⟩
  · intro f h n m hyp hf
    have hf' : F f y0 = n := hf
    show F h y0 = m
    have src1 : ∀ e e' : Car X, vE (fn f) e → vE (fn (fun _ => n)) e → vE (fn h) e' →
        vE e e' → vE (fn (fun _ => m)) e' := by
      intro e e' h1 h2 h3 h4
      obtain ⟨x, rfl⟩ := fp h1
      obtain ⟨x', rfl⟩ := fp h3
      have h5 : n = f x := E_fp.mp h2
      have h6 : x = x' := (E_pp.mp h4).1
      subst h6
      exact E_fp.mpr (hyp x h5.symm).symm
    have src2 : ∀ e e' : Car X, vE (fn f) e → vE (fn (fun _ => n)) e → vE (fn h) e' →
        vE e' e → vE (fn (fun _ => m)) e' := by
      intro e e' h1 h2 h3 h4
      obtain ⟨x, rfl⟩ := fp h1
      obtain ⟨x', rfl⟩ := fp h3
      have h5 : n = f x := E_fp.mp h2
      have h6 : x' = x := (E_pp.mp h4).1
      subst h6
      exact E_fp.mpr (hyp _ h5.symm).symm
    have tgt1 : ∀ e e' : Car Y, vE (J (fn f)) e → vE (J (fn (fun _ => n))) e →
        vE (J (fn h)) e' → vE e e' → vE (J (fn (fun _ => m))) e' :=
      hs (Fm.all (Fm.all (Fm.imp (Fm.rel 2 1) (Fm.imp (Fm.rel 3 1)
        (Fm.imp (Fm.rel 4 0) (Fm.imp (Fm.rel 1 0) (Fm.rel 5 0)))))))
        (vcons (fn f) (vcons (fn (fun _ => n)) (vcons (fn h)
          (fun _ => fn (fun _ => m))))) src1
    have tgt2 : ∀ e e' : Car Y, vE (J (fn f)) e → vE (J (fn (fun _ => n))) e →
        vE (J (fn h)) e' → vE e' e → vE (J (fn (fun _ => m))) e' :=
      hs (Fm.all (Fm.all (Fm.imp (Fm.rel 2 1) (Fm.imp (Fm.rel 3 1)
        (Fm.imp (Fm.rel 4 0) (Fm.imp (Fm.rel 0 1) (Fm.rel 5 0)))))))
        (vcons (fn f) (vcons (fn (fun _ => n)) (vcons (fn h)
          (fun _ => fn (fun _ => m))))) src2
    have e1 : vE (J (fn f)) (pt y0 n) := by
      have h1 := hfp f y0
      rw [hf'] at h1
      exact h1
    have fin : vE (J (fn (fun _ => m))) (pt y0 (F h y0)) := by
      rcases le_total n (F h y0) with hle | hle
      · exact tgt1 _ _ e1 (e0 n) (hfp h y0) (E_pp.mpr ⟨rfl, hle⟩)
      · exact tgt2 _ _ e1 (e0 n) (hfp h y0) (E_pp.mpr ⟨rfl, hle⟩)
    have h1 := hpf _ _ _ fin
    exact h1.symm.trans (K m)
  · intro x hx
    have hx' : F (ind {x}) y0 = 1 := hx
    have src : ∀ e : Car X, vE (fn (ind {x})) e → vE (fn (fun _ => 1)) e →
        vE (pt x 0) e := by
      intro e h1 h2
      obtain ⟨z, rfl⟩ := fp h1
      have h3 : 1 = ind {x} z := E_fp.mp h2
      have h4 : z = x := ind_one h3.symm
      exact E_pp.mpr ⟨h4.symm, Nat.zero_le _⟩
    have tgt : ∀ e : Car Y, vE (J (fn (ind {x}))) e → vE (J (fn (fun _ => 1))) e →
        vE (J (pt x 0)) e :=
      hs (Fm.all (Fm.imp (Fm.rel 1 0) (Fm.imp (Fm.rel 2 0) (Fm.rel 3 0))))
        (vcons (fn (ind {x})) (vcons (fn (fun _ => 1)) (fun _ => pt x 0))) src
    have e1 : vE (J (fn (ind {x}))) (pt y0 1) := by
      have h1 := hfp (ind {x}) y0
      rw [hx'] at h1
      exact h1
    have h2 := tgt _ e1 (e0 1)
    rw [hφ] at h2
    exact hy0 ⟨x, (E_pp.mp h2).1⟩

open Classical in
def mu {X : Type} (P : (X → ℕ) → ℕ) (S : Set X) : ℝ := if P (ind S) = 1 then 1 else 0

theorem mu_pos {X : Type} {P : (X → ℕ) → ℕ} {S : Set X} (h : P (ind S) = 1) :
    mu P S = 1 := by
  unfold mu; exact if_pos h

theorem mu_neg {X : Type} {P : (X → ℕ) → ℕ} {S : Set X} (h : ¬ P (ind S) = 1) :
    mu P S = 0 := by
  unfold mu; exact if_neg h

theorem fromP {X : Type} (P : (X → ℕ) → ℕ)
    (hP : ∀ (f h : X → ℕ) (n m : ℕ), (∀ x, f x = n → h x = m) → P f = n → P h = m)
    (hx : ∀ x : X, P (ind {x}) ≠ 1) : Result := by
  refine ⟨X, mu P, ?_, ?_, ?_, ?_⟩
  · exact mu_pos (hP (ind Set.univ) (ind Set.univ) _ 1
      (fun x _ => ind_pos (Set.mem_univ x)) rfl)
  · intro x
    exact mu_neg (hx x)
  · intro S
    by_cases h : P (ind S) = 1
    · exact Or.inr (mu_pos h)
    · exact Or.inl (mu_neg h)
  · intro A hA
    by_cases h : P (ind (⋃ i, A i)) = 1
    · have hex : ∀ x : X, ∃ n : ℕ, (n = 0 ∧ x ∉ ⋃ i, A i) ∨ ∃ i, n = i + 1 ∧ x ∈ A i := by
        intro x
        by_cases hxA : x ∈ ⋃ i, A i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxA
          exact ⟨i + 1, Or.inr ⟨i, rfl, hi⟩⟩
        · exact ⟨0, Or.inl ⟨rfl, hxA⟩⟩
      choose f hf using hex
      have hi : ∃ i, P (ind (A i)) = 1 := by
        rcases hn : P f with _ | i
        · exfalso
          have h0 : P (ind (⋃ i, A i)) = 0 := by
            refine hP f _ 0 0 ?_ hn
            intro x hx0
            rcases hf x with ⟨_, h2⟩ | ⟨i, h1, _⟩
            · exact ind_neg h2
            · omega
          omega
        · refine ⟨i, hP f _ (i + 1) 1 ?_ hn⟩
          intro x hx1
          rcases hf x with ⟨h1, _⟩ | ⟨k, h1, h2⟩
          · omega
          · have hki : k = i := by omega
            subst hki
            exact ind_pos h2
      obtain ⟨i, hi⟩ := hi
      have z : ∀ k, k ≠ i → mu P (A k) = 0 := by
        intro k hk
        refine mu_neg (fun hk1 => ?_)
        have h0 : P (ind (A k)) = 0 := by
          refine hP (ind (A i)) _ 1 0 ?_ hi
          intro x hx1
          refine ind_neg (fun hxk => ?_)
          exact Set.disjoint_left.mp (hA k i hk) hxk (ind_one hx1)
        omega
      have e : mu P (⋃ i, A i) = mu P (A i) := (mu_pos h).trans (mu_pos hi).symm
      rw [e]
      exact hasSum_single i z
    · have z : (fun i => mu P (A i)) = fun _ => (0 : ℝ) := by
        funext k
        refine mu_neg (fun hk => h ?_)
        refine hP (ind (A k)) _ 1 1 ?_ hk
        intro x hx1
        exact ind_pos (Set.mem_iUnion.mpr ⟨k, ind_one hx1⟩)
      rw [z, mu_neg h]
      exact hasSum_zero

def big (κ : Cardinal.{0}) : BinStr := mkStr κ.out

theorem inj_into (X : Type) (B : BinStr) (h : B = mkStr X) :
    ∃ g : X → B.carrier, Function.Injective g := by
  subst h
  refine ⟨fun x => pt x 0, ?_⟩
  intro x y hxy
  have h1 : (Sum.inl (x, 0) : Car X) = Sum.inl (y, 0) := hxy
  exact congrArg Prod.fst (Sum.inl.inj h1)

theorem sig_inj {I : Type} (C : I → Type) {X : Type} (i : I) (g : X → C i)
    (hg : Function.Injective g) :
    Function.Injective (fun x => (Sigma.mk i (g x) : Sigma C)) := by
  intro x y hxy
  have h : (Sigma.mk i (g x) : Sigma C) = Sigma.mk i (g y) := hxy
  first
    | exact hg (eq_of_heq (Sigma.mk.inj h).2)
    | exact hg (sigma_mk_injective (β := C) (i := i) h)

theorem not_small_big : ¬ Small.{0} (↥(Set.range big)) := by
  intro hsm
  let W : Type := Σ i : Shrink.{0} (↥(Set.range big)),
    ((equivShrink (↥(Set.range big))).symm i).1.carrier
  let κ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.mk W
  let i : Shrink.{0} (↥(Set.range big)) :=
    equivShrink (↥(Set.range big)) ⟨big κ, ⟨κ, rfl⟩⟩
  have hi : ((equivShrink (↥(Set.range big))).symm i).1 = mkStr κ.out :=
    congrArg Subtype.val
      ((equivShrink (↥(Set.range big))).symm_apply_apply ⟨big κ, ⟨κ, rfl⟩⟩)
  obtain ⟨g, hg⟩ := inj_into _ _ hi
  have hle : Cardinal.mk κ.out ≤ Cardinal.mk W :=
    Cardinal.mk_le_of_injective
      (sig_inj (fun i : Shrink.{0} (↥(Set.range big)) =>
        ((equivShrink (↥(Set.range big))).symm i).1.carrier) i g hg)
  have hle2 : κ ≤ Cardinal.mk W := le_of_eq_of_le (Cardinal.mk_out κ).symm hle
  exact absurd hle2 (not_le.mpr (Cardinal.cantor (Cardinal.mk W)))

theorem main : Hypothesis → Result := by
  intro hyp
  obtain ⟨A, ⟨κ, hκ⟩, B, ⟨l, hl⟩, hne, ⟨j⟩⟩ := hyp _ not_small_big
  subst hκ
  subst hl
  have hb : ¬ ∃ φ : κ.out → l.out, Function.Bijective φ := by
    rintro ⟨φ, hφ⟩
    apply hne
    have h : κ = l := (Cardinal.mk_out κ).symm.trans
      ((Cardinal.mk_congr (Equiv.ofBijective φ hφ)).trans (Cardinal.mk_out l))
    rw [h]
  have j' : FirstOrder.Language.ElementaryEmbedding binLang
      (mkStr κ.out).carrier (mkStr l.out).carrier := j
  obtain ⟨P, hP, hx⟩ := core (X := κ.out) (Y := l.out) (fun a => j' a)
    (fun p v h => transferE j' p v h) hb
  exact fromP P hP hx
