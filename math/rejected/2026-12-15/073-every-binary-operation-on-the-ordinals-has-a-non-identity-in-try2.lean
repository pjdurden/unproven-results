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
/-- For every binary operation `F` on the class of all ordinals and every cardinal `μ`
there is a cardinal `κ` above `μ`, closed under `F`, and a map `j` which on the ordinals
below `κ` is strictly increasing, commutes with `F`, and is not the identity. -/
def Result : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (μ : Cardinal.{0}),
    ∃ κ : Cardinal.{0}, μ < κ ∧
      (∀ a < κ.ord, ∀ b < κ.ord, F a b < κ.ord) ∧
      ∃ j : Ordinal.{0} → Ordinal.{0},
        (∀ a < κ.ord, ∀ b < κ.ord, a < b → j a < j b) ∧
        (∀ a < κ.ord, ∀ b < κ.ord, j (F a b) = F (j a) (j b)) ∧
        ∃ a < κ.ord, j a ≠ a

-- @@ Proof
/-- A small copy of the ordinals below `κ`. -/
theorem exT (κ : Cardinal.{0}) : ∃ (S : Type) (v : S → Ordinal.{0}),
    (∀ x y, v x = v y → x = y) ∧ (∀ x, v x < κ.ord) ∧
      ∀ a, a < κ.ord → ∃ x, v x = a := by
  have hs : Small.{0} (Set.Iio κ.ord) := inferInstance
  obtain ⟨S, ⟨e⟩⟩ := hs.equiv_small
  exact ⟨S, fun s => (e.symm s).1,
    fun x y h => e.symm.injective (Subtype.ext h),
    fun x => (e.symm x).2,
    fun a h => ⟨e ⟨a, h⟩, by simp⟩⟩

def T (κ : Cardinal.{0}) : Type := (exT κ).choose

def val (κ : Cardinal.{0}) : T κ → Ordinal.{0} := (exT κ).choose_spec.choose

theorem val_inj (κ : Cardinal.{0}) : ∀ x y, val κ x = val κ y → x = y :=
  (exT κ).choose_spec.choose_spec.1

theorem val_surj (κ : Cardinal.{0}) : ∀ a, a < κ.ord → ∃ x, val κ x = a :=
  (exT κ).choose_spec.choose_spec.2.2

theorem bdd (I : Type) (f : I → Ordinal.{0}) : ∃ u : Ordinal.{0}, ∀ i, f i ≤ u :=
  ⟨iSup f, fun i => Ordinal.le_iSup f i⟩

theorem step (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (c : Cardinal.{0}) :
    ∃ d : Cardinal.{0}, c < d ∧ ∀ a, a < c.ord → ∀ b, b < c.ord → F a b < d.ord := by
  obtain ⟨u, hu⟩ := bdd (T c × T c) (fun p => F (val c p.1) (val c p.2))
  refine ⟨Order.succ (max c u.card),
    lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _), ?_⟩
  intro a ha b hb
  obtain ⟨x, hx⟩ := val_surj c a ha
  obtain ⟨y, hy⟩ := val_surj c b hb
  have h1 : F a b ≤ u := by
    have h2 : F (val c x) (val c y) ≤ u := hu (x, y)
    rw [hx, hy] at h2
    exact h2
  exact Cardinal.lt_ord.2
    (lt_of_le_of_lt ((Ordinal.card_le_card h1).trans (le_max_right _ _)) (Order.lt_succ _))

theorem closed_above (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (o : Ordinal.{0}) :
    ∃ κ : Cardinal.{0}, o < κ.ord ∧
      ∀ a, a < κ.ord → ∀ b, b < κ.ord → F a b < κ.ord := by
  choose d hd1 hd2 using step F
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℕ → Cardinal.{0},
      s 0 = Order.succ o.card ∧ ∀ n, s (n + 1) = d (s n) :=
    ⟨fun n => Nat.rec (Order.succ o.card) (fun _ c => d c) n, rfl, fun _ => rfl⟩
  have hmono : StrictMono s := strictMono_nat_of_lt_succ (fun n => by
    rw [hs1 n]
    exact hd1 (s n))
  have hne : ({c : Cardinal.{0} | ∀ n, s n ≤ c}).Nonempty :=
    ⟨Cardinal.sum s, fun n => Cardinal.le_sum s n⟩
  obtain ⟨κ, hκ, hmin⟩ :=
    (wellFounded_lt : WellFounded (fun a b : Cardinal.{0} => a < b)).has_min _ hne
  have hκ' : ∀ n, s n ≤ κ := hκ
  have hbelow : ∀ a : Ordinal.{0}, a < κ.ord → ∃ n, a < (s n).ord := by
    intro a ha
    by_contra hcon
    have hmem : ∀ n, s n ≤ a.card := by
      intro n
      by_contra hn
      exact hcon ⟨n, Cardinal.lt_ord.2 (not_le.1 hn)⟩
    exact hmin a.card hmem (Cardinal.lt_ord.1 ha)
  refine ⟨κ, ?_, ?_⟩
  · refine Cardinal.lt_ord.2 (lt_of_lt_of_le ?_ (hκ' 0))
    rw [hs0]
    exact Order.lt_succ _
  · intro a ha b hb
    obtain ⟨n, hn⟩ := hbelow a ha
    obtain ⟨k, hk⟩ := hbelow b hb
    have ha' : a < (s (max n k)).ord :=
      lt_of_lt_of_le hn (Cardinal.ord_le_ord.2 (hmono.monotone (le_max_left n k)))
    have hb' : b < (s (max n k)).ord :=
      lt_of_lt_of_le hk (Cardinal.ord_le_ord.2 (hmono.monotone (le_max_right n k)))
    have h1 := hd2 (s (max n k)) a ha' b hb'
    rw [← hs1 (max n k)] at h1
    exact lt_of_lt_of_le h1 (Cardinal.ord_le_ord.2 (hκ' (max n k + 1)))

/-- Nodes of the coding structure. -/
inductive Node (K : Type) : Type
  | pt : K → Node K
  | src : K → K → Node K
  | tgt : K → K → Node K
  | star : Node K

/-- The single binary relation coding the order, the operation and a marked ordinal. -/
def R {K : Type} (v : K → Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (m : Ordinal.{0}) : Node K → Node K → Prop
  | .pt a, .pt b => v a < v b
  | .pt a, .src b _ => a = b
  | .pt _, .tgt _ _ => False
  | .pt _, .star => True
  | .src _ b, .pt c => c = b
  | .src a b, .src c d => a = c ∧ b = d
  | .src a b, .tgt c d => a = c ∧ b = d
  | .src _ _, .star => False
  | .tgt a b, .pt c => v c = F (v a) (v b)
  | .tgt _ _, .src _ _ => False
  | .tgt a b, .tgt c d => a = c ∧ b = d
  | .tgt _ _, .star => False
  | .star, .pt c => v c = m
  | .star, .src _ _ => False
  | .star, .tgt _ _ => False
  | .star, .star => True

theorem key {K K' : Type} (v : K → Ordinal.{0}) (v' : K' → Ordinal.{0})
    (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (m m' : Ordinal.{0})
    (x0 x1 : K) (h01 : x0 ≠ x1)
    (g : Node K → Node K') (hinj : Function.Injective g)
    (hR : ∀ x y, R v' F m' (g x) (g y) ↔ R v F m x y) :
    ∃ h : K → K', (∀ a b, v a < v b → v' (h a) < v' (h b)) ∧
      (∀ a b c, v c = F (v a) (v b) → v' (h c) = F (v' (h a)) (v' (h b))) ∧
      (∀ a, v a = m → v' (h a) = m') := by
  have other : ∀ a : K, ∃ x, x ≠ a := by
    intro a
    by_cases h0 : x0 = a
    · exact ⟨x1, fun h => h01 (h0.trans h.symm)⟩
    · exact ⟨x0, h0⟩
  have hpt : ∀ a, ∃ b, g (Node.pt a) = Node.pt b := by
    intro a
    have h := hR (Node.pt a) (Node.pt a)
    obtain ⟨q, hg⟩ : ∃ q, g (Node.pt a) = q := ⟨_, rfl⟩
    rw [hg] at h
    rw [hg]
    cases q with
    | pt b => exact ⟨b, rfl⟩
    | src b c =>
      have h' : v a < v a := h.1 (show b = b ∧ c = c from ⟨rfl, rfl⟩)
      exact absurd h' (lt_irrefl _)
    | tgt b c =>
      have h' : v a < v a := h.1 (show b = b ∧ c = c from ⟨rfl, rfl⟩)
      exact absurd h' (lt_irrefl _)
    | star =>
      have h' : v a < v a := h.1 True.intro
      exact absurd h' (lt_irrefl _)
  choose h hh using hpt
  have hsrc : ∀ a b, g (Node.src a b) = Node.src (h a) (h b) := by
    intro a b
    have h1 := (hR (Node.pt a) (Node.src a b)).2 (show a = a from rfl)
    have h2 := (hR (Node.src a b) (Node.pt b)).2 (show b = b from rfl)
    have h3 := (hR (Node.src a b) (Node.src a b)).2
      (show a = a ∧ b = b from ⟨rfl, rfl⟩)
    obtain ⟨x, hx⟩ := other a
    have h4 := hR (Node.pt x) (Node.src a b)
    rw [hh a] at h1
    rw [hh b] at h2
    rw [hh x] at h4
    obtain ⟨q, hg⟩ : ∃ q, g (Node.src a b) = q := ⟨_, rfl⟩
    rw [hg] at h1 h2 h3 h4
    rw [hg]
    cases q with
    | pt c =>
      have h3' : v' c < v' c := h3
      exact absurd h3' (lt_irrefl _)
    | src c d =>
      have h1' : h a = c := h1
      have h2' : h b = d := h2
      rw [h1', h2']
    | tgt c d => exact False.elim h1
    | star =>
      have h4' : x = a := h4.1 True.intro
      exact absurd h4' hx
  have htgt : ∀ a b, g (Node.tgt a b) = Node.tgt (h a) (h b) := by
    intro a b
    have h1 := (hR (Node.src a b) (Node.tgt a b)).2
      (show a = a ∧ b = b from ⟨rfl, rfl⟩)
    have h3 := (hR (Node.tgt a b) (Node.tgt a b)).2
      (show a = a ∧ b = b from ⟨rfl, rfl⟩)
    rw [hsrc a b] at h1
    obtain ⟨q, hg⟩ : ∃ q, g (Node.tgt a b) = q := ⟨_, rfl⟩
    rw [hg] at h1 h3
    rw [hg]
    cases q with
    | pt c =>
      have h3' : v' c < v' c := h3
      exact absurd h3' (lt_irrefl _)
    | src c d =>
      have h1' : h a = c ∧ h b = d := h1
      have heq : g (Node.tgt a b) = g (Node.src a b) := by
        rw [hg, hsrc a b, h1'.1, h1'.2]
      have hbad := hinj heq
      cases hbad
    | tgt c d =>
      have h1' : h a = c ∧ h b = d := h1
      rw [h1'.1, h1'.2]
    | star => exact False.elim h1
  have hstar : g Node.star = Node.star := by
    have h1 := (hR (Node.pt x0) Node.star).2 True.intro
    have h2 := (hR (Node.pt x1) Node.star).2 True.intro
    have h3 := (hR Node.star Node.star).2 True.intro
    rw [hh x0] at h1
    rw [hh x1] at h2
    obtain ⟨q, hg⟩ : ∃ q, g Node.star = q := ⟨_, rfl⟩
    rw [hg] at h1 h2 h3
    rw [hg]
    cases q with
    | pt c =>
      have h3' : v' c < v' c := h3
      exact absurd h3' (lt_irrefl _)
    | src c d =>
      have h1' : h x0 = c := h1
      have h2' : h x1 = c := h2
      have heq : g (Node.pt x0) = g (Node.pt x1) := by
        rw [hh x0, hh x1, h1', h2']
      have hbad := hinj heq
      injection hbad with hbad'
      exact absurd hbad' h01
    | tgt c d => exact False.elim h1
    | star => rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := (hR (Node.pt a) (Node.pt b)).2 hab
    rw [hh a, hh b] at h1
    exact h1
  · intro a b c hc
    have h1 := (hR (Node.tgt a b) (Node.pt c)).2 hc
    rw [htgt a b, hh c] at h1
    exact h1
  · intro a ha
    have h1 := (hR Node.star (Node.pt a)).2 ha
    rw [hstar, hh a] at h1
    exact h1

def relInterp {K : Type} (r : K → K → Prop) : (n : ℕ) → BinRel n → (Fin n → K) → Prop
  | _, BinRel.rel, x => r (x 0) (x 1)

def mkStr (K : Type) (r : K → K → Prop) : BinStr where
  carrier := K
  str :=
    { funMap := fun {_} f _ => Empty.elim f
      RelMap := fun {n} s x => relInterp r n s x }

def St (κ : Cardinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (m : Ordinal.{0}) : BinStr :=
  mkStr (Node (T κ)) (R (val κ) F m)

def binRelSym : binLang.Relations 2 := BinRel.rel

theorem emb_rel (κ κ' : Cardinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (m m' : Ordinal.{0})
    (e : FirstOrder.Language.ElementaryEmbedding binLang
      (St κ F m).carrier (St κ' F m').carrier) (x y : Node (T κ)) :
    R (val κ') F m' (e x) (e y) ↔ R (val κ) F m x y := by
  let w : Fin 2 → (St κ F m).carrier := ![x, y]
  have h := e.map_rel binRelSym w
  exact h

theorem transfer (κ κ' : Cardinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (m m' : Ordinal.{0}) (h1 : 1 < κ.ord)
    (hE : Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
      (St κ F m).carrier (St κ' F m').carrier)) :
    ∃ h : T κ → T κ',
      (∀ a b, val κ a < val κ b → val κ' (h a) < val κ' (h b)) ∧
      (∀ a b c, val κ c = F (val κ a) (val κ b) →
        val κ' (h c) = F (val κ' (h a)) (val κ' (h b))) ∧
      (∀ a, val κ a = m → val κ' (h a) = m') := by
  obtain ⟨e⟩ := hE
  obtain ⟨x0, hx0⟩ := val_surj κ 0 (lt_trans zero_lt_one h1)
  obtain ⟨x1, hx1⟩ := val_surj κ 1 h1
  have h01 : x0 ≠ x1 := by
    intro h
    rw [h] at hx0
    exact zero_ne_one (hx0.symm.trans hx1)
  exact key (val κ) (val κ') F m m' x0 x1 h01 (fun x => e x) e.injective
    (fun x y => emb_rel κ κ' F m m' e x y)

theorem le_of_incr (κ κ' : Cardinal.{0}) (hlt : ∀ x, val κ x < κ.ord)
    (h : T κ → T κ')
    (hi : ∀ a b, val κ a < val κ b → val κ' (h a) < val κ' (h b)) (x : T κ) :
    val κ x ≤ val κ' (h x) := by
  have claim : ∀ o : Ordinal.{0}, ∀ a, val κ a = o → o ≤ val κ' (h a) := by
    intro o
    have hacc : Acc (fun a b : Ordinal.{0} => a < b) o :=
      (wellFounded_lt : WellFounded (fun a b : Ordinal.{0} => a < b)).apply o
    induction hacc with
    | intro o _ ih =>
      intro a ha
      by_contra hcon
      have hc : val κ' (h a) < o := not_le.1 hcon
      have hoκ : o < κ.ord := by
        rw [← ha]
        exact hlt a
      obtain ⟨b, hb⟩ := val_surj κ (val κ' (h a)) (lt_trans hc hoκ)
      have h1 : val κ' (h a) ≤ val κ' (h b) := ih _ hc b hb
      have hba : val κ b < val κ a := lt_of_eq_of_lt hb (lt_of_lt_of_eq hc ha.symm)
      have h2 : val κ' (h b) < val κ' (h a) := hi b a hba
      exact absurd h2 (not_lt.2 h1)
  exact claim _ x rfl

theorem val_lt (κ : Cardinal.{0}) : ∀ x, val κ x < κ.ord :=
  (exT κ).choose_spec.choose_spec.2.1

theorem emb_of_eq (A B : BinStr) (h : A = B) :
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  exact ⟨FirstOrder.Language.ElementaryEmbedding.refl _ _⟩

theorem main : Hypothesis → Result := by
  intro H F μ
  choose k hk hcl using fun ν : Ordinal.{0} => closed_above F (max (max μ.ord ν) 1)
  have h1 : ∀ ν, 1 < (k ν).ord := fun ν => lt_of_le_of_lt (le_max_right _ _) (hk ν)
  have hν : ∀ ν, ν < (k ν).ord := fun ν =>
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (hk ν)
  have hμ : ∀ ν, μ < k ν := fun ν =>
    Cardinal.ord_lt_ord.1
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (hk ν))
  have hle : ∀ ν ν' : Ordinal.{0},
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
        (St (k ν) F ν).carrier (St (k ν') F ν').carrier) → ν ≤ ν' := by
    intro ν ν' hE
    obtain ⟨h, hi, _, hm⟩ := transfer (k ν) (k ν') F ν ν' (h1 ν) hE
    obtain ⟨x, hx⟩ := val_surj (k ν) ν (hν ν)
    have h2 := le_of_incr (k ν) (k ν') (val_lt (k ν)) h hi x
    rw [hm x hx, hx] at h2
    exact h2
  have hStinj : ∀ ν ν' : Ordinal.{0}, St (k ν) F ν = St (k ν') F ν' → ν = ν' :=
    fun ν ν' h => le_antisymm (hle ν ν' (emb_of_eq _ _ h))
      (hle ν' ν (emb_of_eq _ _ h.symm))
  have hns : ¬ Small.{0} (↥({A : BinStr | ∃ ν : Ordinal.{0}, A = St (k ν) F ν})) := by
    intro hs
    obtain ⟨I, ⟨e⟩⟩ := hs.equiv_small
    let g : Ordinal.{0} → I := fun ν =>
      e ⟨St (k ν) F ν, (⟨ν, rfl⟩ : ∃ ν' : Ordinal.{0}, St (k ν) F ν = St (k ν') F ν')⟩
    have hg : Function.Injective g := by
      intro ν ν' h
      have h2 := e.injective h
      exact hStinj ν ν' (congrArg Subtype.val h2)
    obtain ⟨u, hu⟩ := bdd I (Function.invFun g)
    have h3 := hu (g (Order.succ u))
    rw [Function.leftInverse_invFun hg (Order.succ u)] at h3
    exact absurd (Order.lt_succ u) (not_lt.2 h3)
  obtain ⟨A, ⟨ν, rfl⟩, B, ⟨ν', rfl⟩, hne, hE⟩ := H _ hns
  obtain ⟨h, hi, hh, hm⟩ := transfer (k ν) (k ν') F ν ν' (h1 ν) hE
  have hex : ∀ a : Ordinal.{0}, ∃ b : Ordinal.{0},
      ∀ x, val (k ν) x = a → val (k ν') (h x) = b := by
    intro a
    by_cases hx : ∃ x, val (k ν) x = a
    · obtain ⟨x, hx⟩ := hx
      refine ⟨val (k ν') (h x), fun y hy => ?_⟩
      rw [val_inj (k ν) y x (hy.trans hx.symm)]
    · exact ⟨0, fun x hx' => (hx ⟨x, hx'⟩).elim⟩
  choose j hj using hex
  refine ⟨k ν, hμ ν, hcl ν, j, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx⟩ := val_surj (k ν) a ha
    obtain ⟨y, hy⟩ := val_surj (k ν) b hb
    rw [← hj a x hx, ← hj b y hy]
    exact hi x y (by
      rw [hx, hy]
      exact hab)
  · intro a ha b hb
    obtain ⟨x, hx⟩ := val_surj (k ν) a ha
    obtain ⟨y, hy⟩ := val_surj (k ν) b hb
    obtain ⟨z, hz⟩ := val_surj (k ν) (F a b) (hcl ν a ha b hb)
    have h2 := hh x y z (by rw [hz, hx, hy])
    rw [hj (F a b) z hz, hj a x hx, hj b y hy] at h2
    exact h2
  · refine ⟨ν, hν ν, ?_⟩
    obtain ⟨x, hx⟩ := val_surj (k ν) ν (hν ν)
    have h2 : j ν = ν' := (hj ν x hx).symm.trans (hm x hx)
    intro h3
    have h4 : ν = ν' := h3.symm.trans h2
    exact hne (congrArg (fun o : Ordinal.{0} => St (k o) F o) h4)
