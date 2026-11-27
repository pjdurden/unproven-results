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
/-- `k` is an uncountable regular strong limit, written out directly. -/
def Inacc (k : Ordinal.{0}) : Prop :=
  Ordinal.omega0 < k ∧
  (∀ t < k, ∀ f : Ordinal.{0} → Ordinal.{0}, (∀ x < t, f x < k) →
    ∃ b < k, ∀ x < t, f x < b) ∧
  ∀ l < k, ∀ g : Set (Set.Iio l) → Ordinal.{0}, (∀ X, g X < k) →
    ∃ b < k, ∀ X, g X < b

/-- `C` is closed and unbounded in `k`. -/
def Club (C : Set Ordinal.{0}) (k : Ordinal.{0}) : Prop :=
  (∀ b < k, ∃ x ∈ C, b < x ∧ x < k) ∧
  ∀ d < k, 0 < d → (∀ b < d, ∃ x ∈ C, b < x ∧ x < d) → d ∈ C

/-- The description of `k` by `R`, cut off at `a`, is the description of `a`. -/
def Coheres (R : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop)
    (a k : Ordinal.{0}) : Prop :=
  ∀ x < a, ∀ y < a, (R x y a ↔ R x y k)

/-- For every ternary relation on ordinals there is an inaccessible `k` such that the
inaccessibles below `k` cohering with `k` meet every closed unbounded subset of `k`. -/
def Result : Prop :=
  ∀ R : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop,
    ∃ k, Inacc k ∧ ∀ C : Set Ordinal.{0}, Club C k →
      ∃ a ∈ C, a < k ∧ Inacc a ∧ Coheres R a k

-- @@ Proof
open Ordinal Cardinal in
theorem nso : ¬ Small.{0} Ordinal.{0} := not_small_ordinal.{0, 0}

theorem oz (x : Ordinal.{0}) : 0 ≤ x := by
  first
    | exact Ordinal.zero_le _
    | exact zero_le _
    | exact bot_le
    | simp

abbrev Q4 := Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop

abbrev vShr (al : Ordinal.{0}) : Type := Shrink.{0} (Set.Iic al)

def vVal (al : Ordinal.{0}) (s : vShr al) : Ordinal.{0} :=
  ((equivShrink (Set.Iic al)).symm s).1

def vMk (al x : Ordinal.{0}) (h : x ≤ al) : vShr al :=
  equivShrink (Set.Iic al) ⟨x, h⟩

theorem vVal_mk (al x : Ordinal.{0}) (h : x ≤ al) : vVal al (vMk al x h) = x := by
  simp [vVal, vMk]

theorem vVal_inj {al : Ordinal.{0}} {a b : vShr al} (h : vVal al a = vVal al b) : a = b :=
  (equivShrink (Set.Iic al)).symm.injective (Subtype.ext h)

theorem vVal_le (al : Ordinal.{0}) (s : vShr al) : vVal al s ≤ al :=
  ((equivShrink (Set.Iic al)).symm s).2

abbrev vCar (al : Ordinal.{0}) : Type := vShr al ⊕ (vShr al × vShr al)

def vE (T : Q4) (al : Ordinal.{0}) : vCar al → vCar al → Prop
  | Sum.inl x, Sum.inl y => vVal al x < vVal al y
  | Sum.inl x, Sum.inr p => vVal al x = vVal al p.1
  | Sum.inr p, Sum.inl x => vVal al x = vVal al p.2
  | Sum.inr p, Sum.inr q =>
      p = q ∨ T (vVal al p.1) (vVal al p.2) (vVal al q.1) (vVal al q.2)

theorem E_ll (T : Q4) (al : Ordinal.{0}) (x y : vShr al) :
    vE T al (Sum.inl x) (Sum.inl y) ↔ vVal al x < vVal al y := Iff.rfl

theorem E_lr (T : Q4) (al : Ordinal.{0}) (x : vShr al) (p : vShr al × vShr al) :
    vE T al (Sum.inl x) (Sum.inr p) ↔ vVal al x = vVal al p.1 := Iff.rfl

theorem E_rl (T : Q4) (al : Ordinal.{0}) (x : vShr al) (p : vShr al × vShr al) :
    vE T al (Sum.inr p) (Sum.inl x) ↔ vVal al x = vVal al p.2 := Iff.rfl

theorem E_rr (T : Q4) (al : Ordinal.{0}) (p q : vShr al × vShr al) :
    vE T al (Sum.inr p) (Sum.inr q) ↔
      (p = q ∨ T (vVal al p.1) (vVal al p.2) (vVal al q.1) (vVal al q.2)) := Iff.rfl

def relFn (T : Q4) (al : Ordinal.{0}) : ∀ n : ℕ, BinRel n → (Fin n → vCar al) → Prop
  | _, BinRel.rel, x => vE T al (x 0) (x 1)

def vStr (T : Q4) (al : Ordinal.{0}) : binLang.Structure (vCar al) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun {n} r x => relFn T al n r x

def vM (T : Q4) (al : Ordinal.{0}) : BinStr := ⟨vCar al, vStr T al⟩

theorem emb_fun (T T' : Q4) (al be : Ordinal.{0})
    (h : Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
      (vM T al).carrier (vM T' be).carrier)) :
    ∃ φ : vCar al → vCar be, Function.Injective φ ∧
      ∀ u v, vE T' be (φ u) (φ v) ↔ vE T al u v := by
  obtain ⟨φ⟩ := h
  refine ⟨fun u => φ u, fun a b hab => φ.injective hab, fun u v => ?_⟩
  have h := φ.map_rel (BinRel.rel : binLang.Relations 2)
    (![u, v] : Fin 2 → (vM T al).carrier)
  exact h

theorem ord_map {T T' : Q4} {al be : Ordinal.{0}} (φ : vCar al → vCar be)
    (inj : Function.Injective φ)
    (hφ : ∀ u v, vE T' be (φ u) (φ v) ↔ vE T al u v) :
    ∃ j : Ordinal.{0} → Ordinal.{0}, (∀ x, x ≤ al → j x ≤ be) ∧
      (∀ x y, y ≤ al → x < y → j x < j y) ∧
      ∀ w x y z, w ≤ al → x ≤ al → y ≤ al → z ≤ al → (w ≠ y ∨ x ≠ z) →
        (T w x y z ↔ T' (j w) (j x) (j y) (j z)) := by
  classical
  have A : ∀ a, ∃ a', φ (Sum.inl a) = Sum.inl a' := by
    intro a
    rcases h : φ (Sum.inl a) with a' | p
    · first
        | exact ⟨a', rfl⟩
        | exact ⟨a', h⟩
    · exfalso
      have h1 : vE T' be (φ (Sum.inl a)) (φ (Sum.inl a)) := by
        rw [h]
        exact (E_rr T' be p p).2 (Or.inl rfl)
      exact lt_irrefl _ ((E_ll T al a a).1 ((hφ _ _).1 h1))
  choose J hJ using A
  have B : ∀ a b, φ (Sum.inr (a, b)) = Sum.inr (J a, J b) := by
    intro a b
    have hs : vE T' be (φ (Sum.inr (a, b))) (φ (Sum.inr (a, b))) :=
      (hφ _ _).2 ((E_rr T al (a, b) (a, b)).2 (Or.inl rfl))
    have h1 : vE T' be (φ (Sum.inl a)) (φ (Sum.inr (a, b))) :=
      (hφ _ _).2 ((E_lr T al a (a, b)).2 rfl)
    have h2 : vE T' be (φ (Sum.inr (a, b))) (φ (Sum.inl b)) :=
      (hφ _ _).2 ((E_rl T al b (a, b)).2 rfl)
    rw [hJ a] at h1
    rw [hJ b] at h2
    generalize φ (Sum.inr (a, b)) = w at hs h1 h2 ⊢
    rcases w with c | q
    · exact (lt_irrefl _ ((E_ll T' be c c).1 hs)).elim
    · obtain ⟨q1, q2⟩ := q
      have e1 : J a = q1 := vVal_inj ((E_lr T' be (J a) (q1, q2)).1 h1)
      have e2 : J b = q2 := vVal_inj ((E_rl T' be (J b) (q1, q2)).1 h2)
      rw [e1, e2]
  obtain ⟨j, hj⟩ : ∃ j : Ordinal.{0} → Ordinal.{0},
      ∀ x (h : x ≤ al), j x = vVal be (J (vMk al x h)) :=
    ⟨fun x => if h : x ≤ al then vVal be (J (vMk al x h)) else 0, fun x h => dif_pos h⟩
  refine ⟨j, fun x hx => ?_, fun x y hy hxy => ?_, fun w x y z hw hx hy hz hne => ?_⟩
  · rw [hj x hx]
    exact vVal_le _ _
  · have hx : x ≤ al := hxy.le.trans hy
    have h1 : vE T' be (φ (Sum.inl (vMk al x hx))) (φ (Sum.inl (vMk al y hy))) :=
      (hφ _ _).2 ((E_ll T al _ _).2 (by rw [vVal_mk, vVal_mk]; exact hxy))
    rw [hJ (vMk al x hx), hJ (vMk al y hy)] at h1
    rw [hj x hx, hj y hy]
    exact (E_ll T' be _ _).1 h1
  · have hp : ((vMk al w hw, vMk al x hx) : vShr al × vShr al)
        ≠ (vMk al y hy, vMk al z hz) := by
      intro h
      rcases hne with h' | h'
      · apply h'
        have q := congrArg (fun p : vShr al × vShr al => vVal al p.1) h
        simpa only [vVal_mk] using q
      · apply h'
        have q := congrArg (fun p : vShr al × vShr al => vVal al p.2) h
        simpa only [vVal_mk] using q
    have key := hφ (Sum.inr (vMk al w hw, vMk al x hx)) (Sum.inr (vMk al y hy, vMk al z hz))
    have hq : φ (Sum.inr (vMk al w hw, vMk al x hx))
        ≠ φ (Sum.inr (vMk al y hy, vMk al z hz)) := fun h => hp (Sum.inr.inj (inj h))
    rw [B (vMk al w hw) (vMk al x hx), B (vMk al y hy) (vMk al z hz)] at key hq
    simp only [E_rr, vVal_mk] at key
    rw [hj w hw, hj x hx, hj y hy, hj z hz]
    constructor
    · intro h
      rcases key.2 (Or.inr h) with h | h
      · exact (hq (congrArg Sum.inr h)).elim
      · exact h
    · intro h
      rcases key.1 (Or.inr h) with h | h
      · exact (hp h).elim
      · exact h

theorem le_j {al : Ordinal.{0}} {j : Ordinal.{0} → Ordinal.{0}}
    (hm : ∀ x y, y ≤ al → x < y → j x < j y) : ∀ x, x ≤ al → x ≤ j x := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro hx
    by_contra h
    have h' : j x < x := not_le.1 h
    have h1 := ih (j x) h' (h'.le.trans hx)
    have h2 := hm (j x) x hx h'
    exact absurd h1 (not_le.2 h2)

theorem vM_le {T T' : Q4} {al be : Ordinal.{0}}
    (h : Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
      (vM T al).carrier (vM T' be).carrier)) : al ≤ be := by
  obtain ⟨φ, inj, hφ⟩ := emb_fun T T' al be h
  obtain ⟨j, h1, h2, _⟩ := ord_map φ inj hφ
  exact (le_j h2 al le_rfl).trans (h1 al le_rfl)

theorem emb_of_eq {A B : BinStr} (h : A = B) :
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  first
    | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang A.carrier⟩
    | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl⟩
    | exact ⟨default⟩

theorem vM_inj {T T' : Q4} {al be : Ordinal.{0}} (h : vM T al = vM T' be) : al = be :=
  le_antisymm (vM_le (emb_of_eq h)) (vM_le (emb_of_eq h.symm))

def vClass (T : Ordinal.{0} → Q4) : Set BinStr :=
  {A | ∃ al : Ordinal.{0}, Ordinal.omega0 < al ∧ A = vM (T al) al}

theorem mem_vClass {T : Ordinal.{0} → Q4} {A : BinStr} :
    A ∈ vClass T ↔ ∃ al : Ordinal.{0}, Ordinal.omega0 < al ∧ A = vM (T al) al := Iff.rfl

theorem vClass_big (T : Ordinal.{0} → Q4) : ¬ Small.{0} (↥(vClass T)) := by
  intro hs
  have h0 : ∀ A : ↥(vClass T), ∃ al : Ordinal.{0},
      Ordinal.omega0 < al ∧ A.1 = vM (T al) al := fun A => mem_vClass.1 A.2
  choose a ha1 ha2 using h0
  apply nso
  have hg : Function.Surjective
      (Sum.elim (fun x => x.1) a :
        (Set.Iic (Ordinal.omega0 : Ordinal.{0})) ⊕ ↥(vClass T) → Ordinal.{0}) := by
    intro c
    by_cases h : c ≤ Ordinal.omega0
    · exact ⟨Sum.inl ⟨c, h⟩, rfl⟩
    · have hmem : vM (T c) c ∈ vClass T := mem_vClass.2 ⟨c, not_le.1 h, rfl⟩
      refine ⟨Sum.inr ⟨vM (T c) c, hmem⟩, ?_⟩
      have e := ha2 ⟨vM (T c) c, hmem⟩
      exact (vM_inj e).symm
  exact small_of_surjective hg

theorem vop (H : Hypothesis) (T : Ordinal.{0} → Q4) :
    ∃ al be : Ordinal.{0}, Ordinal.omega0 < al ∧ al < be ∧
      ∃ j : Ordinal.{0} → Ordinal.{0}, (∀ x y, y ≤ al → x < y → j x < j y) ∧
      ∀ w x y z, w ≤ al → x ≤ al → y ≤ al → z ≤ al → (w ≠ y ∨ x ≠ z) →
        (T al w x y z ↔ T be (j w) (j x) (j y) (j z)) := by
  obtain ⟨A, hA, B, hB, hne, hemb⟩ := H (vClass T) (vClass_big T)
  obtain ⟨al, hal, rfl⟩ := mem_vClass.1 hA
  obtain ⟨be, hbe, rfl⟩ := mem_vClass.1 hB
  have hle : al ≤ be := vM_le hemb
  have hlt : al < be := by
    refine lt_of_le_of_ne hle ?_
    intro e
    apply hne
    rw [e]
  obtain ⟨φ, inj, hφ⟩ := emb_fun _ _ _ _ hemb
  obtain ⟨j, _, h2, h3⟩ := ord_map φ inj hφ
  exact ⟨al, be, hal, hlt, j, h2, h3⟩

def vT (S : Q4) (al w x y z : Ordinal.{0}) : Prop :=
  (w = x ∧ x = y ∧ z < y ∧ y = al) ∨
  (x = y ∧ y = z ∧ z < w ∧ z = 0) ∨
  (w = x ∧ y = z ∧ z < w ∧ z = Ordinal.omega0) ∨
  (x = y ∧ y = z ∧ w < z ∧ ∀ c, c < z → c ≤ w) ∨
  (w < z ∧ x < z ∧ y < z ∧ S w x y z)

theorem pat1 (S : Q4) (al : Ordinal.{0}) {a b : Ordinal.{0}} (h : b < a) :
    vT S al a a a b ↔ a = al := by
  unfold vT
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1)
    · exact h1.2.2.2
    · exact absurd h1.2.1 h.ne'
    · exact absurd h1.2.1 h.ne'
    · exact absurd h1.2.1 h.ne'
    · exact absurd h1.1 (lt_asymm h)
  · exact fun e => Or.inl ⟨rfl, rfl, h, e⟩

theorem pat2 (S : Q4) (al : Ordinal.{0}) {a b : Ordinal.{0}} (h : b < a) :
    vT S al a b b b ↔ b = 0 := by
  unfold vT
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1)
    · exact absurd h1.2.2.1 (lt_irrefl _)
    · exact h1.2.2.2
    · exact absurd h1.1 h.ne'
    · exact absurd h1.2.2.1 (lt_asymm h)
    · exact absurd h1.2.1 (lt_irrefl _)
  · exact fun e => Or.inr (Or.inl ⟨rfl, rfl, h, e⟩)

theorem pat3 (S : Q4) (al : Ordinal.{0}) {a b : Ordinal.{0}} (h : b < a) :
    vT S al a a b b ↔ b = Ordinal.omega0 := by
  unfold vT
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1)
    · exact absurd h1.2.2.1 (lt_irrefl _)
    · exact absurd h1.1 h.ne'
    · exact h1.2.2.2
    · exact absurd h1.1 h.ne'
    · exact absurd h1.1 (lt_asymm h)
  · exact fun e => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h, e⟩))

theorem pat4 (S : Q4) (al : Ordinal.{0}) {a b : Ordinal.{0}} (h : b < a) :
    vT S al b a a a ↔ ∀ c, c < a → c ≤ b := by
  unfold vT
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1)
    · exact absurd h1.2.2.1 (lt_irrefl _)
    · exact absurd h1.2.2.1 (lt_asymm h)
    · exact absurd h1.1 h.ne
    · exact h1.2.2.2
    · exact absurd h1.2.1 (lt_irrefl _)
  · exact fun e => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h, e⟩)))

theorem pat5 (S : Q4) (al : Ordinal.{0}) {w x y z : Ordinal.{0}}
    (hw : w < z) (hx : x < z) (hy : y < z) :
    vT S al w x y z ↔ S w x y z := by
  unfold vT
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1)
    · exact absurd h1.2.2.1 (lt_asymm hy)
    · exact absurd h1.2.1 hy.ne
    · exact absurd h1.2.1 hy.ne
    · exact absurd h1.2.1 hy.ne
    · exact h1.2.2.2
  · exact fun e => Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hx, hy, e⟩)))

theorem twin (H : Hypothesis) (S : Q4) :
    ∃ k m : Ordinal.{0}, Ordinal.omega0 < k ∧ k < m ∧
      ∀ w, w < k → ∀ x, x < k → ∀ y, y < k → (S w x y k ↔ S w x y m) := by
  obtain ⟨al, be, hal, hab, j, hm, hT'⟩ := vop H (fun al => vT S al)
  have hT : ∀ w x y z, w ≤ al → x ≤ al → y ≤ al → z ≤ al → (w ≠ y ∨ x ≠ z) →
      (vT S al w x y z ↔ vT S be (j w) (j x) (j y) (j z)) := hT'
  have hal0 : 0 < al := lt_of_le_of_lt (oz _) hal
  have h0 : j 0 = 0 := by
    have t := (hT al 0 0 0 le_rfl hal0.le hal0.le hal0.le (Or.inl hal0.ne')).1
      ((pat2 S al hal0).2 rfl)
    exact (pat2 S be (hm 0 al le_rfl hal0)).1 t
  have hom : j Ordinal.omega0 = Ordinal.omega0 := by
    have t := (hT al al Ordinal.omega0 Ordinal.omega0 le_rfl le_rfl hal.le hal.le
      (Or.inl hal.ne')).1 ((pat3 S al hal).2 rfl)
    exact (pat3 S be (hm _ al le_rfl hal)).1 t
  have htop : j al = be := by
    have t := (hT al al al 0 le_rfl le_rfl le_rfl hal0.le (Or.inr hal0.ne')).1
      ((pat1 S al hal0).2 rfl)
    exact (pat1 S be (hm 0 al le_rfl hal0)).1 t
  have hne : ({x : Ordinal.{0} | x ≤ al ∧ j x ≠ x}).Nonempty := by
    refine ⟨al, le_rfl, ?_⟩
    rw [htop]
    exact hab.ne'
  obtain ⟨k, hkk, hmin⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min _ hne
  have hkal : k ≤ al := hkk.1
  have hk : j k ≠ k := hkk.2
  have hfix : ∀ x, x < k → j x = x := by
    intro x hx
    by_contra h
    exact hmin x ⟨hx.le.trans hkal, h⟩ hx
  have hkm : k < j k := lt_of_le_of_ne (le_j hm k hkal) (Ne.symm hk)
  have nosucc : ∀ b, b < k → ¬ ∀ c, c < k → c ≤ b := by
    intro b hb h
    have t := (hT b k k k (hb.le.trans hkal) hkal hkal hkal (Or.inl hb.ne)).1
      ((pat4 S al hb).2 h)
    have t2 := (pat4 S be (hm b k hkal hb)).1 t k hkm
    rw [hfix b hb] at t2
    exact absurd t2 (not_le.2 hb)
  have hk0 : k ≠ 0 := by
    intro e
    rw [e] at hk
    exact hk h0
  have hkom : Ordinal.omega0 < k := by
    by_contra h
    rcases lt_or_eq_of_le (not_lt.1 h) with hlt | heq
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hlt
      cases n with
      | zero =>
        apply hk0
        simpa using hn
      | succ q =>
        refine nosucc (q : Ordinal.{0}) ?_ ?_
        · rw [hn]
          first
            | exact Nat.cast_lt.2 (Nat.lt_succ_self q)
            | exact_mod_cast Nat.lt_succ_self q
        · intro c hc
          obtain ⟨r, hr⟩ := Ordinal.lt_omega0.1 (hc.trans hlt)
          rw [hr, hn] at hc
          have hc' : r < q + 1 := by
            first
              | exact Nat.cast_lt.1 hc
              | exact_mod_cast hc
          have hc2 : r ≤ q := by omega
          rw [hr]
          first
            | exact Nat.cast_le.2 hc2
            | exact_mod_cast hc2
    · rw [heq] at hk
      exact hk hom
  refine ⟨k, j k, hkom, hkm, fun w hw x hx y hy => ?_⟩
  have t : vT S al w x y k ↔ vT S be (j w) (j x) (j y) (j k) :=
    hT w x y k (hw.le.trans hkal) (hx.le.trans hkal) (hy.le.trans hkal) hkal (Or.inr hx.ne)
  rw [hfix w hw, hfix x hx, hfix y hy] at t
  exact (pat5 S al hw hx hy).symm.trans
    (t.trans (pat5 S be (hw.trans hkm) (hx.trans hkm) (hy.trans hkm)))

theorem twins (H : Hypothesis)
    (S : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop) :
    ∃ k m : Ordinal.{0}, Ordinal.omega0 < k ∧ k < m ∧
      ∀ n x, x < k → ∀ y, y < k → (S n x y k ↔ S n x y m) := by
  obtain ⟨k, m, h1, h2, h3⟩ :=
    twin H (fun w x y z => ∃ n : ℕ, w = (n : Ordinal.{0}) ∧ S n x y z)
  refine ⟨k, m, h1, h2, fun n x hx y hy => ?_⟩
  have e : ∀ z, (∃ n' : ℕ, (n : Ordinal.{0}) = (n' : Ordinal.{0}) ∧ S n' x y z)
      ↔ S n x y z := by
    intro z
    constructor
    · rintro ⟨n', hn, h⟩
      have hnn : n = n' := by
        first
          | exact Nat.cast_injective hn
          | exact_mod_cast hn
      rw [hnn]
      exact h
    · intro h
      exact ⟨n, rfl, h⟩
  have hn : (n : Ordinal.{0}) < k := (Ordinal.lt_omega0.2 ⟨n, rfl⟩).trans h1
  exact (e k).symm.trans ((h3 (n : Ordinal.{0}) hn x hx y hy).trans (e m))

theorem enumT (t : Type 1) [Small.{0} t] :
    ∃ (c : Ordinal.{0}) (e : t → Ordinal.{0}), Function.Injective e ∧
      (∀ a, e a < c) ∧ ∀ o, o < c → ∃ a, e a = o := by
  obtain ⟨e0⟩ : Nonempty (t ↪ Ordinal.{0}) := by
    rcases Function.Embedding.total t Ordinal.{0} with h | h
    · exact h
    · obtain ⟨g⟩ := h
      exact (nso (small_of_injective g.injective)).elim
  have hwf : WellFounded (fun b a : t => e0 b < e0 a) := InvImage.wf e0 wellFounded_lt
  have bounded : ∀ f : t → Ordinal.{0}, ∃ o, ∀ b, f b < o := by
    intro f
    by_contra h
    have h' : ∀ o, ∃ b, o ≤ f b := by
      intro o
      by_contra hh
      exact h ⟨o, fun b => not_le.1 (fun hb => hh ⟨b, hb⟩)⟩
    apply nso
    have hs : Function.Surjective
        (fun p : (Σ b : t, Set.Iic (f b)) => (p.2.1 : Ordinal.{0})) := by
      intro o
      obtain ⟨b, hb⟩ := h' o
      exact ⟨⟨b, ⟨o, hb⟩⟩, rfl⟩
    exact small_of_surjective hs
  obtain ⟨e, he⟩ : ∃ e : t → Ordinal.{0},
      ∀ a, e a = sInf {o : Ordinal.{0} | ∀ b, e0 b < e0 a → e b < o} :=
    ⟨hwf.fix (fun a (ih : ∀ b, e0 b < e0 a → Ordinal.{0}) =>
        sInf {o : Ordinal.{0} | ∀ b (h : e0 b < e0 a), ih b h < o}),
      fun a => hwf.fix_eq _ a⟩
  have hmono : ∀ a b, e0 b < e0 a → e b < e a := by
    intro a b hab
    have hn : ({o : Ordinal.{0} | ∀ b, e0 b < e0 a → e b < o}).Nonempty := by
      obtain ⟨o, ho⟩ := bounded e
      exact ⟨o, fun b _ => ho b⟩
    have h2 : ∀ b, e0 b < e0 a →
        e b < sInf {o : Ordinal.{0} | ∀ b, e0 b < e0 a → e b < o} := csInf_mem hn
    exact lt_of_lt_of_eq (h2 b hab) (he a).symm
  have hn : ({o : Ordinal.{0} | ∀ b, e b < o}).Nonempty := by
    obtain ⟨o, ho⟩ := bounded e
    exact ⟨o, ho⟩
  have hc : ∀ b, e b < sInf {o : Ordinal.{0} | ∀ b, e b < o} := csInf_mem hn
  refine ⟨sInf {o : Ordinal.{0} | ∀ b, e b < o}, e, ?_, hc, ?_⟩
  · intro a b hab
    rcases lt_trichotomy (e0 a) (e0 b) with h | h | h
    · exact ((hmono b a h).ne hab).elim
    · exact e0.injective h
    · exact ((hmono a b h).ne' hab).elim
  · intro o ho
    have hex : ({b : t | o ≤ e b}).Nonempty := by
      by_contra hh
      have hall : ∀ b, e b < o := fun b => not_le.1 (fun hb => hh ⟨b, hb⟩)
      have hle : sInf {o : Ordinal.{0} | ∀ b, e b < o} ≤ o :=
        csInf_le' (show o ∈ {o : Ordinal.{0} | ∀ b, e b < o} from hall)
      exact absurd hle (not_le.2 ho)
    obtain ⟨b, hb, hbmin⟩ := hwf.has_min _ hex
    refine ⟨b, le_antisymm ?_ hb⟩
    have hmem : ∀ d, e0 d < e0 b → e d < o :=
      fun d hd => not_le.1 (fun h => hbmin d h hd)
    have hle : sInf {o : Ordinal.{0} | ∀ d, e0 d < e0 b → e d < o} ≤ o :=
      csInf_le' (show o ∈ {o : Ordinal.{0} | ∀ d, e0 d < e0 b → e d < o} from hmem)
    exact le_of_eq_of_le (he b) hle

def vReg (k : Ordinal.{0}) : Prop :=
  ∀ t < k, ∀ f : Ordinal.{0} → Ordinal.{0}, (∀ x < t, f x < k) →
    ∃ b < k, ∀ x < t, f x < b

def vBad (R : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop) (z : Ordinal.{0}) : Prop :=
  ∃ C : Set Ordinal.{0}, Club C z ∧ ∀ a ∈ C, a < z → Inacc a → ¬ Coheres R a z

theorem main : Hypothesis → Result := by
  intro H R
  have henum : ∀ l : Ordinal.{0}, ∃ (c : Ordinal.{0}) (e : Set (Set.Iio l) → Ordinal.{0}),
      Function.Injective e ∧ (∀ a, e a < c) ∧ ∀ o, o < c → ∃ a, e a = o :=
    fun l => enumT (Set (Set.Iio l))
  choose c e einj elt esurj using henum
  have hNR : ∀ z : Ordinal.{0}, ∃ (t : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}),
      ¬ vReg z → (t < z ∧ (∀ x < t, f x < z) ∧ ∀ b < z, ∃ x < t, b ≤ f x) := by
    intro z
    by_cases h : vReg z
    · exact ⟨0, id, fun h' => (h' h).elim⟩
    · unfold vReg at h
      push_neg at h
      obtain ⟨t, ht, f, hf, hb⟩ := h
      exact ⟨t, f, fun _ => ⟨ht, hf, hb⟩⟩
  choose t f htf using hNR
  have hBad : ∀ z : Ordinal.{0}, ∃ C : Set Ordinal.{0}, vBad R z →
      (Club C z ∧ ∀ a ∈ C, a < z → Inacc a → ¬ Coheres R a z) := by
    intro z
    by_cases h : vBad R z
    · obtain ⟨C, hC⟩ := h
      exact ⟨C, fun _ => hC⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose C hC using hBad
  obtain ⟨k, m, hom, hkm, hS⟩ := twins H (fun n x y z =>
    match n with
    | 0 => ¬ vReg z ∧ x = t z
    | 1 => ¬ vReg z ∧ f z x = y
    | 2 => z < c y
    | 3 => ∃ a : Set (Set.Iio y), e y a = z ∧ ∃ h : x < y, (⟨x, h⟩ : Set.Iio y) ∈ a
    | 4 => c x = z
    | 5 => R x y z
    | 6 => vBad R z
    | _ => x ∈ C z)
  have s0 : ∀ x, x < k → ∀ y, y < k →
      ((¬ vReg k ∧ x = t k) ↔ (¬ vReg m ∧ x = t m)) := hS 0
  have s1 : ∀ x, x < k → ∀ y, y < k →
      ((¬ vReg k ∧ f k x = y) ↔ (¬ vReg m ∧ f m x = y)) := hS 1
  have s2 : ∀ x, x < k → ∀ y, y < k → (k < c y ↔ m < c y) := hS 2
  have s3 : ∀ x, x < k → ∀ y, y < k →
      ((∃ a : Set (Set.Iio y), e y a = k ∧ ∃ h : x < y, (⟨x, h⟩ : Set.Iio y) ∈ a) ↔
       (∃ a : Set (Set.Iio y), e y a = m ∧ ∃ h : x < y, (⟨x, h⟩ : Set.Iio y) ∈ a)) := hS 3
  have s4 : ∀ x, x < k → ∀ y, y < k → (c x = k ↔ c x = m) := hS 4
  have s5 : ∀ x, x < k → ∀ y, y < k → (R x y k ↔ R x y m) := hS 5
  have s6 : ∀ x, x < k → ∀ y, y < k → (vBad R k ↔ vBad R m) := hS 6
  have s7 : ∀ x, x < k → ∀ y, y < k → (x ∈ C k ↔ x ∈ C m) := hS 7
  have hpos : 0 < k := lt_of_le_of_lt (oz _) hom
  have hreg : vReg k := by
    by_contra h
    obtain ⟨h1, h2, _⟩ := htf k h
    have q := (s0 (t k) h1 (t k) h1).1 ⟨h, rfl⟩
    obtain ⟨_, _, g3⟩ := htf m q.1
    obtain ⟨x, hx, hxb⟩ := g3 k hkm
    rw [← q.2] at hx
    have u := (s1 x (hx.trans h1) (f k x) (h2 x hx)).1 ⟨h, rfl⟩
    rw [u.2] at hxb
    exact absurd (h2 x hx) (not_lt.2 hxb)
  have hc : ∀ l, l < k → c l < k := by
    intro l hl
    rcases lt_trichotomy (c l) k with h | h | h
    · exact h
    · have h' := (s4 l hl l hl).1 h
      exact (hkm.ne (h.symm.trans h')).elim
    · exfalso
      have h' : m < c l := (s2 l hl l hl).1 h
      obtain ⟨a, ha⟩ := esurj l k h
      obtain ⟨a', ha'⟩ := esurj l m h'
      have haa : a = a' := by
        apply Set.ext
        rintro ⟨x, hx⟩
        have hx' : x < l := hx
        have q := s3 x (hx'.trans hl) l hl
        constructor
        · intro hm
          obtain ⟨a2, h2, h3, h4⟩ := q.1 ⟨a, ha, hx', hm⟩
          have h5 : a2 = a' := einj l (h2.trans ha'.symm)
          rw [← h5]
          exact h4
        · intro hm
          obtain ⟨a2, h2, h3, h4⟩ := q.2 ⟨a', ha', hx', hm⟩
          have h5 : a2 = a := einj l (h2.trans ha.symm)
          rw [← h5]
          exact h4
      exact hkm.ne (ha.symm.trans ((congrArg (e l) haa).trans ha'))
  have hI : Inacc k := by
    refine ⟨hom, hreg, fun l hl g hg => ?_⟩
    obtain ⟨b, hb, h⟩ := hreg (c l) (hc l hl)
      (fun o => g (Function.invFun (e l) o)) (fun x _ => hg _)
    refine ⟨b, hb, fun X => ?_⟩
    have h' : g (Function.invFun (e l) (e l X)) < b := h (e l X) (elt l X)
    have q : Function.invFun (e l) (e l X) = X := Function.leftInverse_invFun (einj l) X
    rw [q] at h'
    exact h'
  refine ⟨k, hI, fun D hD => ?_⟩
  by_contra hno
  have hbad : vBad R k := ⟨D, hD, fun a ha h1 h2 h3 => hno ⟨a, ha, h1, h2, h3⟩⟩
  have hbadm : vBad R m := (s6 0 hpos 0 hpos).1 hbad
  obtain ⟨⟨u1, _⟩, _⟩ := hC k hbad
  obtain ⟨⟨_, v2⟩, v3⟩ := hC m hbadm
  have hmem : k ∈ C m := by
    refine v2 k hkm hpos (fun b hb => ?_)
    obtain ⟨x, hx, h1, h2⟩ := u1 b hb
    exact ⟨x, (s7 x h2 x h2).1 hx, h1, h2⟩
  exact v3 k hmem hkm hI (fun x hx y hy => s5 x hx y hy)
