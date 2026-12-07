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
  ∃ (X : Type) (U : Ultrafilter X), (∀ x : X, ({x} : Set X) ∉ U) ∧
    ∀ s : ℕ → Set X, (∀ n, s n ∈ U) → (⋂ n, s n) ∈ U

-- @@ Proof
def ind {X : Type} (S : Set X) (x : X) : ℕ :=
  @ite ℕ (x ∈ S) (Classical.propDecidable _) 1 0

theorem ind_eq_one {X : Type} (S : Set X) (x : X) : ind S x = 1 ↔ x ∈ S := by
  unfold ind
  by_cases h : x ∈ S
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

theorem ind_le_one {X : Type} (S : Set X) (x : X) : ind S x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem lim2 {X : Type} (e : (X → ℕ) → ℕ)
    (h1 : ∀ (φ : ℕ → ℕ) (g : X → ℕ), e (φ ∘ g) = φ (e g))
    (g h : X → ℕ) (Q : ℕ → ℕ → Prop) (hQ : ∀ x, Q (g x) (h x)) : Q (e g) (e h) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : X → ℕ, p = fun x => Nat.pair (g x) (h x) := ⟨_, rfl⟩
  have hg : g = (fun m => (Nat.unpair m).1) ∘ p := by
    funext x
    simp [hp]
  have hh : h = (fun m => (Nat.unpair m).2) ∘ p := by
    funext x
    simp [hp]
  have hone : e (fun _ : X => (1 : ℕ)) = 1 := h1 (fun _ => 1) p
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℕ → ℕ,
      ψ = fun m => if Q (Nat.unpair m).1 (Nat.unpair m).2 then 1 else 0 := ⟨_, rfl⟩
  have hψ : ψ ∘ p = fun _ => 1 := by
    funext x
    simp [hψdef, hp, hQ x]
  have key := h1 ψ p
  rw [hψ, hone] at key
  have hq : Q (Nat.unpair (e p)).1 (Nat.unpair (e p)).2 := by
    by_contra hn
    rw [hψdef] at key
    simp [hn] at key
  rw [hg, hh, h1, h1]
  exact hq

theorem exists_index_fn {X : Type} (s : ℕ → Set X) :
    ∃ g : X → ℕ, (∀ x, g x = 0 → x ∈ ⋂ n, s n) ∧ ∀ x m, g x = m + 1 → x ∉ s m := by
  classical
  refine ⟨fun x => if h : ∃ n, x ∉ s n then Classical.choose h + 1 else 0, ?_, ?_⟩
  · intro x hx
    by_cases h : ∃ n, x ∉ s n
    · have hx' : (if h : ∃ n, x ∉ s n then Classical.choose h + 1 else 0) = 0 := hx
      rw [dif_pos h] at hx'
      omega
    · push_neg at h
      exact Set.mem_iInter.2 h
  · intro x m hx
    by_cases h : ∃ n, x ∉ s n
    · have hx' : (if h : ∃ n, x ∉ s n then Classical.choose h + 1 else 0) = m + 1 := hx
      rw [dif_pos h] at hx'
      have hm : Classical.choose h = m := by omega
      rw [← hm]
      exact Classical.choose_spec h
    · have hx' : (if h : ∃ n, x ∉ s n then Classical.choose h + 1 else 0) = m + 1 := hx
      rw [dif_neg h] at hx'
      omega

theorem count_mem {X : Type} (e : (X → ℕ) → ℕ)
    (h1 : ∀ (φ : ℕ → ℕ) (g : X → ℕ), e (φ ∘ g) = φ (e g))
    (s : ℕ → Set X) (hs : ∀ n, e (ind (s n)) = 1) : e (ind (⋂ n, s n)) = 1 := by
  obtain ⟨g, hg0, hgs⟩ := exists_index_fn s
  rcases hk : e g with _ | m
  · exact lim2 e h1 g (ind (⋂ n, s n)) (fun a b => a = 0 → b = 1)
      (fun x hx => (ind_eq_one _ _).2 (hg0 x hx)) hk
  · exact absurd (hs m) (lim2 e h1 g (ind (s m)) (fun a b => a = m + 1 → b ≠ 1)
      (fun x hx hx1 => hgs x m hx ((ind_eq_one _ _).1 hx1)) hk)

def limFilter {X : Type} (e : (X → ℕ) → ℕ)
    (h1 : ∀ (φ : ℕ → ℕ) (g : X → ℕ), e (φ ∘ g) = φ (e g)) : Filter X where
  sets := {S | e (ind S) = 1}
  univ_sets := by
    show e (ind Set.univ) = 1
    exact lim2 e h1 (ind Set.univ) (ind Set.univ) (fun a _ => a = 1)
      (fun x => (ind_eq_one _ _).2 (Set.mem_univ x))
  sets_of_superset := fun {S T} hS hST => by
    show e (ind T) = 1
    exact lim2 e h1 (ind S) (ind T) (fun a b => a = 1 → b = 1)
      (fun x hx => (ind_eq_one _ _).2 (hST ((ind_eq_one _ _).1 hx))) hS
  inter_sets := fun {S T} hS hT => by
    show e (ind (S ∩ T)) = 1
    have hS' : e (ind S) = 1 := hS
    have hT' : e (ind T) = 1 := hT
    have a1 := lim2 e h1 (fun x => ind S x + 2 * ind T x) (ind S) (fun a b => b = a % 2)
      (fun x => by
        show ind S x = (ind S x + 2 * ind T x) % 2
        have := ind_le_one S x
        have := ind_le_one T x
        omega)
    have a2 := lim2 e h1 (fun x => ind S x + 2 * ind T x) (ind T) (fun a b => b = a / 2)
      (fun x => by
        show ind T x = (ind S x + 2 * ind T x) / 2
        have := ind_le_one S x
        have := ind_le_one T x
        omega)
    have a3 := lim2 e h1 (fun x => ind S x + 2 * ind T x) (ind (S ∩ T))
      (fun a b => a = 3 → b = 1)
      (fun x => by
        show ind S x + 2 * ind T x = 3 → ind (S ∩ T) x = 1
        intro h3
        have hs1 := ind_le_one S x
        have ht1 := ind_le_one T x
        have hs : ind S x = 1 := by omega
        have ht : ind T x = 1 := by omega
        exact (ind_eq_one _ _).2
          (Set.mem_inter ((ind_eq_one _ _).1 hs) ((ind_eq_one _ _).1 ht)))
    have a1' : e (ind S) = e (fun x => ind S x + 2 * ind T x) % 2 := a1
    have a2' : e (ind T) = e (fun x => ind S x + 2 * ind T x) / 2 := a2
    have a3' : e (fun x => ind S x + 2 * ind T x) = 3 → e (ind (S ∩ T)) = 1 := a3
    apply a3'
    omega

theorem ultra_of_lim {X : Type} (e : (X → ℕ) → ℕ)
    (h1 : ∀ (φ : ℕ → ℕ) (g : X → ℕ), e (φ ∘ g) = φ (e g))
    (h2 : ∀ (x : X) (g : X → ℕ), g x = 1 → (∀ z, z ≠ x → g z = 0) → e g = 0) :
    ∃ U : Ultrafilter X, (∀ x : X, ({x} : Set X) ∉ U) ∧
      ∀ s : ℕ → Set X, (∀ n, s n ∈ U) → (⋂ n, s n) ∈ U := by
  have hcompl : ∀ S : Set X, e (ind S) ≠ 1 → e (ind Sᶜ) = 1 := by
    intro S hS
    have h := lim2 e h1 (ind S) (ind Sᶜ) (fun a b => a ≠ 1 → b = 1) (fun x hx => by
      apply (ind_eq_one _ _).2
      rw [Set.mem_compl_iff]
      intro hxS
      exact hx ((ind_eq_one _ _).2 hxS))
    exact h hS
  have hempty : e (ind (∅ : Set X)) ≠ 1 := by
    intro h
    have h' := lim2 e h1 (ind (∅ : Set X)) (ind (∅ : Set X)) (fun a _ => a ≠ 1)
      (fun x hx => by simpa using (ind_eq_one _ _).1 hx)
    exact h' h
  let U : Ultrafilter X :=
    { toFilter := limFilter e h1
      neBot' := ⟨fun hbot => hempty (Filter.empty_mem_iff_bot.2 hbot)⟩
      le_of_le := fun G hG hle S hS => by
        by_contra hn
        have hc : Sᶜ ∈ limFilter e h1 := (hcompl S hn : Sᶜ ∈ limFilter e h1)
        have h3 : S ∩ Sᶜ ∈ G := Filter.inter_mem hS (hle hc)
        rw [Set.inter_compl_self] at h3
        exact hG.ne (Filter.empty_mem_iff_bot.1 h3) }
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    have hx' : e (ind ({x} : Set X)) = 1 := hx
    have h0 := h2 x (ind ({x} : Set X)) ((ind_eq_one _ _).2 (Set.mem_singleton x))
      (fun z hz => by
        have hle := ind_le_one ({x} : Set X) z
        have hne : ind ({x} : Set X) z ≠ 1 :=
          fun h => hz (Set.mem_singleton_iff.1 ((ind_eq_one _ _).1 h))
        omega)
    omega
  · intro s hs
    exact count_mem e h1 s hs

inductive Node (X : Type) : Type
  | hub : Node X
  | num : ℕ → Node X
  | fn : (ℕ → ℕ) → Node X
  | arr : (X → ℕ) → Node X
  | app : (ℕ → ℕ) → (X → ℕ) → Node X
  | pt : X → Node X

def Rel' {X : Type} : Node X → Node X → Prop
  | Node.hub, Node.hub => True
  | Node.hub, Node.num _ => True
  | Node.num a, Node.hub => a = 0
  | Node.num a, Node.num b => b = a + 1
  | Node.num a, Node.arr _ => a = 1
  | Node.num a, Node.app _ _ => a = 2
  | Node.num a, Node.pt _ => a = 3
  | Node.fn φ, Node.num k => ∃ n, k = Nat.pair n (φ n)
  | Node.arr g, Node.app _ g' => g' = g
  | Node.app φ g, Node.arr h => h = φ ∘ g
  | Node.app φ _, Node.fn ψ => ψ = φ
  | Node.pt x, Node.arr g => g x = 1 ∧ ∀ z, z ≠ x → g z = 0
  | _, _ => False

def relOf {M : Type} (R : M → M → Prop) : {n : ℕ} → BinRel n → (Fin n → M) → Prop
  | _, BinRel.rel, xs => R (xs 0) (xs 1)

def nodeStr (X : Type) : binLang.Structure (Node X) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r xs => relOf Rel' r xs

def mkB (X : Type) : BinStr := ⟨Node X, nodeStr X⟩

def fam (c : Cardinal.{0}) : BinStr := mkB c.out

theorem loop_eq {Y : Type} (v : Node Y) (h : Rel' v v) : v = Node.hub := by
  cases v with
  | hub => rfl
  | num a =>
    have h' : a = a + 1 := h
    omega
  | fn _ => exact False.elim h
  | arr _ => exact False.elim h
  | app _ _ => exact False.elim h
  | pt _ => exact False.elim h

theorem num0_char {Y : Type} (v : Node Y) (h1 : Rel' Node.hub v) (h2 : Rel' v Node.hub)
    (h3 : v ≠ Node.hub) : v = Node.num 0 := by
  cases v with
  | hub => exact absurd rfl h3
  | num a =>
    have ha : a = 0 := h2
    rw [ha]
  | fn _ => exact False.elim h1
  | arr _ => exact False.elim h1
  | app _ _ => exact False.elim h1
  | pt _ => exact False.elim h1

theorem numS_char {Y : Type} (v : Node Y) (n : ℕ) (h1 : Rel' Node.hub v)
    (h2 : ¬ Rel' v Node.hub) (h3 : Rel' (Node.num n) v) : v = Node.num (n + 1) := by
  cases v with
  | hub => exact absurd trivial h2
  | num a =>
    have ha : a = n + 1 := h3
    rw [ha]
  | fn _ => exact False.elim h1
  | arr _ => exact False.elim h1
  | app _ _ => exact False.elim h1
  | pt _ => exact False.elim h1

theorem fn_char {Y : Type} (v : Node Y) (h1 : ¬ Rel' Node.hub v)
    (h2 : ¬ Rel' (Node.num 1) v) (h3 : ¬ Rel' (Node.num 2) v)
    (h4 : ¬ Rel' (Node.num 3) v) : ∃ ψ, v = Node.fn ψ := by
  cases v with
  | hub => exact absurd trivial h1
  | num _ => exact absurd trivial h1
  | fn ψ => exact ⟨ψ, rfl⟩
  | arr _ => exact absurd (show (1:ℕ) = 1 from rfl) h2
  | app _ _ => exact absurd (show (2:ℕ) = 2 from rfl) h3
  | pt _ => exact absurd (show (3:ℕ) = 3 from rfl) h4

theorem arr_char {Y : Type} (v : Node Y) (h1 : ¬ Rel' Node.hub v)
    (h2 : Rel' (Node.num 1) v) : ∃ g, v = Node.arr g := by
  cases v with
  | hub =>
    have h : (1:ℕ) = 0 := h2
    omega
  | num _ => exact absurd trivial h1
  | fn _ => exact False.elim h2
  | arr g => exact ⟨g, rfl⟩
  | app _ _ =>
    have h : (1:ℕ) = 2 := h2
    omega
  | pt _ =>
    have h : (1:ℕ) = 3 := h2
    omega

theorem app_char {Y : Type} (v : Node Y) (h1 : ¬ Rel' Node.hub v)
    (h2 : Rel' (Node.num 2) v) : ∃ ψ g, v = Node.app ψ g := by
  cases v with
  | hub =>
    have h : (2:ℕ) = 0 := h2
    omega
  | num _ => exact absurd trivial h1
  | fn _ => exact False.elim h2
  | arr _ =>
    have h : (2:ℕ) = 1 := h2
    omega
  | app ψ g => exact ⟨ψ, g, rfl⟩
  | pt _ =>
    have h : (2:ℕ) = 3 := h2
    omega

theorem pt_char {Y : Type} (v : Node Y) (h1 : ¬ Rel' Node.hub v)
    (h2 : Rel' (Node.num 3) v) : ∃ y, v = Node.pt y := by
  cases v with
  | hub =>
    have h : (3:ℕ) = 0 := h2
    omega
  | num _ => exact absurd trivial h1
  | fn _ => exact False.elim h2
  | arr _ =>
    have h : (3:ℕ) = 1 := h2
    omega
  | app _ _ =>
    have h : (3:ℕ) = 2 := h2
    omega
  | pt y => exact ⟨y, rfl⟩

theorem core {X Y : Type} (F : Node X → Node Y) (hinj : Function.Injective F)
    (hF : ∀ a b, Rel' (F a) (F b) ↔ Rel' a b)
    (hns : ∀ j : X → Y, Function.Injective j → ∃ y0, ∀ x, j x ≠ y0) :
    ∃ e : (X → ℕ) → ℕ, (∀ (φ : ℕ → ℕ) (g : X → ℕ), e (φ ∘ g) = φ (e g)) ∧
      (∀ (x : X) (g : X → ℕ), g x = 1 → (∀ z, z ≠ x → g z = 0) → e g = 0) := by
  have hhub : F Node.hub = Node.hub := loop_eq _ ((hF Node.hub Node.hub).2 trivial)
  have tH1 : ∀ a, Rel' Node.hub (F a) ↔ Rel' Node.hub a := by
    intro a
    have h := hF Node.hub a
    rw [hhub] at h
    exact h
  have tH2 : ∀ a, Rel' (F a) Node.hub ↔ Rel' a Node.hub := by
    intro a
    have h := hF a Node.hub
    rw [hhub] at h
    exact h
  have hnum : ∀ n : ℕ, F (Node.num n) = Node.num n := by
    intro n
    induction n with
    | zero =>
      have h1 : Rel' Node.hub (F (Node.num 0)) := (tH1 _).2 trivial
      have h2 : Rel' (F (Node.num 0)) Node.hub := (tH2 _).2 (show (0:ℕ) = 0 from rfl)
      have h3 : F (Node.num 0) ≠ Node.hub := by
        intro h
        rw [← hhub] at h
        cases hinj h
      exact num0_char _ h1 h2 h3
    | succ n ih =>
      have h1 : Rel' Node.hub (F (Node.num (n + 1))) := (tH1 _).2 trivial
      have h2 : ¬ Rel' (F (Node.num (n + 1))) Node.hub := by
        intro h
        have h' : n + 1 = 0 := (tH2 _).1 h
        omega
      have h3 : Rel' (Node.num n) (F (Node.num (n + 1))) := by
        have h := (hF (Node.num n) (Node.num (n + 1))).2 (show n + 1 = n + 1 from rfl)
        rw [ih] at h
        exact h
      exact numS_char _ n h1 h2 h3
  have hfn : ∀ φ : ℕ → ℕ, F (Node.fn φ) = Node.fn φ := by
    intro φ
    have n1 : ¬ Rel' Node.hub (F (Node.fn φ)) := fun h => (tH1 _).1 h
    have n2 : ∀ k, ¬ Rel' (Node.num k) (F (Node.fn φ)) := by
      intro k h
      rw [← hnum k] at h
      exact (hF _ _).1 h
    obtain ⟨ψ, hψ⟩ := fn_char (F (Node.fn φ)) n1 (n2 1) (n2 2) (n2 3)
    have key : ∀ k, (∃ n, k = Nat.pair n (ψ n)) ↔ (∃ n, k = Nat.pair n (φ n)) := by
      intro k
      have h := hF (Node.fn φ) (Node.num k)
      rw [hψ, hnum k] at h
      exact h
    have hψφ : ψ = φ := by
      funext m
      obtain ⟨n, hn⟩ := (key (Nat.pair m (φ m))).2 ⟨m, rfl⟩
      have h' := congrArg Nat.unpair hn
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
      obtain ⟨rfl, h''⟩ := h'
      exact h''.symm
    rw [hψ, hψφ]
  have hexArr : ∀ g : X → ℕ, ∃ h, F (Node.arr g) = Node.arr h := by
    intro g
    refine arr_char (F (Node.arr g)) (fun h => (tH1 _).1 h) ?_
    rw [← hnum 1]
    exact (hF _ _).2 (show (1:ℕ) = 1 from rfl)
  choose J hJ using hexArr
  have hexApp : ∀ (φ : ℕ → ℕ) (g : X → ℕ), ∃ ψ h, F (Node.app φ g) = Node.app ψ h := by
    intro φ g
    refine app_char (F (Node.app φ g)) (fun h => (tH1 _).1 h) ?_
    rw [← hnum 2]
    exact (hF _ _).2 (show (2:ℕ) = 2 from rfl)
  have hexPt : ∀ x : X, ∃ y, F (Node.pt x) = Node.pt y := by
    intro x
    refine pt_char (F (Node.pt x)) (fun h => (tH1 _).1 h) ?_
    rw [← hnum 3]
    exact (hF _ _).2 (show (3:ℕ) = 3 from rfl)
  choose j hj using hexPt
  have hcomp : ∀ (φ : ℕ → ℕ) (g : X → ℕ), J (φ ∘ g) = φ ∘ J g := by
    intro φ g
    obtain ⟨ψ, h, hv⟩ := hexApp φ g
    have e1 := (hF (Node.app φ g) (Node.fn φ)).2 (show φ = φ from rfl)
    rw [hv, hfn φ] at e1
    have e2 := (hF (Node.arr g) (Node.app φ g)).2 (show g = g from rfl)
    rw [hv, hJ g] at e2
    have e3 := (hF (Node.app φ g) (Node.arr (φ ∘ g))).2 (show φ ∘ g = φ ∘ g from rfl)
    rw [hv, hJ (φ ∘ g)] at e3
    have e1' : φ = ψ := e1
    have e2' : h = J g := e2
    have e3' : J (φ ∘ g) = ψ ∘ h := e3
    rw [e3', e2', ← e1']
  have hjinj : Function.Injective j := by
    intro x1 x2 h
    have h' : F (Node.pt x1) = F (Node.pt x2) := by rw [hj, hj, h]
    exact Node.pt.inj (hinj h')
  obtain ⟨y0, hy0⟩ := hns j hjinj
  refine ⟨fun g => J g y0, ?_, ?_⟩
  · intro φ g
    show J (φ ∘ g) y0 = φ (J g y0)
    rw [hcomp, Function.comp_apply]
  · intro x g hgx hgz
    show J g y0 = 0
    have h := (hF (Node.pt x) (Node.arr g)).2
      (show g x = 1 ∧ ∀ z, z ≠ x → g z = 0 from ⟨hgx, hgz⟩)
    rw [hj, hJ] at h
    have h' : J g (j x) = 1 ∧ ∀ z, z ≠ j x → J g z = 0 := h
    exact h'.2 y0 (fun hc => hy0 x hc.symm)

theorem not_small_fam : ¬ Small.{0} (↥(Set.range fam)) := by
  intro hsm
  have hbdd : BddAbove
      (Set.range (fun A : ↥(Set.range fam) => Cardinal.mk A.1.carrier)) :=
    Cardinal.bddAbove_of_small
  obtain ⟨b, hb⟩ := hbdd
  have hmem : Cardinal.mk (Node (Order.succ b).out) ∈
      Set.range (fun A : ↥(Set.range fam) => Cardinal.mk A.1.carrier) :=
    ⟨⟨fam (Order.succ b), ⟨_, rfl⟩⟩, rfl⟩
  have h1 := hb hmem
  have h2 : Cardinal.mk (Order.succ b).out ≤ Cardinal.mk (Node (Order.succ b).out) :=
    Cardinal.mk_le_of_injective
      (show Function.Injective (@Node.pt (Order.succ b).out) from
        fun x y h => Node.pt.inj h)
  rw [Cardinal.mk_out] at h2
  exact absurd (lt_of_lt_of_le (Order.lt_succ b) (h2.trans h1)) (lt_irrefl b)

theorem main : Hypothesis → Result := by
  intro H
  obtain ⟨A, ⟨c, rfl⟩, B, ⟨d, rfl⟩, hne, ⟨f⟩⟩ := H (Set.range fam) not_small_fam
  have hF : ∀ a b : Node c.out, Rel' (X := d.out) (f a) (f b) ↔ Rel' a b := fun a b =>
    f.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]
  have hns : ∀ j : c.out → d.out, Function.Injective j → ∃ y0, ∀ x, j x ≠ y0 := by
    intro j hj
    by_contra hcon
    push_neg at hcon
    apply hne
    have h := Cardinal.mk_congr (Equiv.ofBijective j ⟨hj, hcon⟩)
    rw [Cardinal.mk_out, Cardinal.mk_out] at h
    rw [h]
  obtain ⟨e, he1, he2⟩ :=
    core (X := c.out) (Y := d.out) (fun a => f a) f.injective hF hns
  exact ⟨c.out, ultra_of_lim e he1 he2⟩
