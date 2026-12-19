-- @@ Hyp
/-! # Hypothesis 69: quarks and leptons are composite (preons; Pati–Salam 1974)

Model. The observed fermions are `Fin 3 × Fin 4`: one of 3 generations, and one of four
types in each generation (0 = up-type quark, 1 = down-type quark,
2 = charged lepton, 3 = neutrino). Each type has its observed electric charge.

A `World` gives a finite list of the theory's truly basic fields (`nBasic` species,
each with a charge). It says what each observed fermion is made of, as a multiset of
basic fields. It also gives masses and a spatial size ("radius"). The fields are only
modelling assumptions:
* every fermion is made of something;
* charge adds up over the constituents;
* a fermion has zero size exactly when it is a single basic field, so it is pointlike
  exactly when it is elementary.

Some theories satisfy these assumptions, and so does the Standard Model's own picture.
The assumptions do **not** say that anything is composite.

Hypothesis (preons). Every quark and lepton is a bound state of at least two
constituents. All of them are built from a set of basic species that is *smaller* than
the set of quark and lepton species ("fewer, more basic particles").
-/

abbrev Fermion := Fin 3 × Fin 4

/-- Observed electric charges (units of e) of up quark, down quark, charged lepton, neutrino. -/
def smCharge : Fin 4 → ℚ := ![2/3, -1/3, -1, 0]

structure World where
  /-- number of species of truly basic fields in this world -/
  nBasic : ℕ
  /-- electric charge of each basic species -/
  basicCharge : Fin nBasic → ℚ
  /-- constituent content of each observed quark/lepton -/
  content : Fermion → Multiset (Fin nBasic)
  content_ne : ∀ f, content f ≠ 0
  /-- charge is additive over constituents -/
  charge_add : ∀ f, ((content f).map basicCharge).sum = smCharge f.2
  /-- physical masses -/
  mass : Fermion → ℝ
  mass_nonneg : ∀ f, 0 ≤ mass f
  /-- spatial extent (≈ inverse compositeness scale 1/Λ); 0 means pointlike -/
  radius : Fermion → ℝ
  radius_nonneg : ∀ f, 0 ≤ radius f
  pointlike_iff : ∀ f, radius f = 0 ↔ Multiset.card (content f) = 1

/-- Basic species actually used to build the quarks and leptons. -/
def constituentsUsed (w : World) : Finset (Fin w.nBasic) :=
  Finset.univ.biUnion (fun f => (w.content f).toFinset)

/-- Preon hypothesis: every quark and lepton is a bound state (≥ 2 constituents), built
from fewer basic species than there are quark/lepton species. -/
def Hypothesis (w : World) : Prop :=
  (∀ f : Fermion, 2 ≤ Multiset.card (w.content f)) ∧
  (constituentsUsed w).card < Fintype.card Fermion

/-! A rishon-type witness (T = 0, V = 1, T̄ = 2, V̄ = 3): u = TTV, d = T̄V̄V̄,
e⁻ = T̄T̄T̄, ν = V̄V̄V̄; every generation has the same content (excitations). -/
def rishonContent : Fin 4 → Multiset (Fin 4) :=
  ![{0, 0, 1}, {2, 3, 3}, {2, 2, 2}, {3, 3, 3}]

def rishonWorld : World where
  nBasic := 4
  basicCharge := ![1/3, 0, -1/3, 0]
  content f := rishonContent f.2
  content_ne := by
    rintro ⟨g, i⟩; fin_cases i <;> simp [rishonContent]
  charge_add := by
    rintro ⟨g, i⟩; fin_cases i <;> simp [rishonContent, smCharge] <;> norm_num
  mass _ := 0
  mass_nonneg _ := le_rfl
  radius _ := 1
  radius_nonneg _ := zero_le_one
  pointlike_iff := by
    rintro ⟨g, i⟩; fin_cases i <;> simp [rishonContent]

/-- Standard-Model-like world: every quark and lepton is its own pointlike basic field. -/
def elementaryWorld : World where
  nBasic := 3 * 4
  basicCharge b := smCharge (finProdFinEquiv.symm b).2
  content f := {finProdFinEquiv f}
  content_ne _ := by simp
  charge_add _ := by simp
  mass _ := 0
  mass_nonneg _ := le_rfl
  radius _ := 0
  radius_nonneg _ := le_rfl
  pointlike_iff _ := by simp

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨rishonWorld, ?_, ?_⟩
  · rintro ⟨g, i⟩
    fin_cases i <;> simp [rishonWorld, rishonContent]
  · refine lt_of_le_of_lt (Finset.card_le_univ _) ?_
    show 4 < Fintype.card (Fin 3 × Fin 4)
    simp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨elementaryWorld, ?_⟩
  intro h
  have := h.1 (0, 0)
  simp [elementaryWorld] at this

-- @@ Stmt
/-- What is left of fermion `f` after removing one copy of constituent `b`. -/
def remainder (w : World) (f : Fermion) (b : Fin w.nBasic) : Multiset (Fin w.nBasic) :=
  (w.content f).erase b

/-- Total electric charge of a cluster of basic fields. -/
def clusterCharge (w : World) (m : Multiset (Fin w.nBasic)) : ℚ :=
  (m.map w.basicCharge).sum

/-- Two distinct quarks/leptons share a spectator constituent `b`; each keeps a nonempty
remainder, and the remainders' charge difference equals the observed charge difference. -/
def Result (w : World) : Prop :=
  ∃ f f' : Fermion, f ≠ f' ∧ ∃ b : Fin w.nBasic,
    b ∈ w.content f ∧ b ∈ w.content f' ∧
    remainder w f b ≠ 0 ∧ remainder w f' b ≠ 0 ∧
    clusterCharge w (remainder w f b) - clusterCharge w (remainder w f' b)
      = smCharge f.2 - smCharge f'.2

-- @@ Proof
lemma rem_ne (w : World) (f : Fermion) (b : Fin w.nBasic) (hb : b ∈ w.content f)
    (h2 : 2 ≤ Multiset.card (w.content f)) : remainder w f b ≠ 0 := by
  intro h0
  have hc := congrArg Multiset.card (Multiset.cons_erase hb)
  unfold remainder at h0
  rw [Multiset.card_cons, h0, Multiset.card_zero] at hc
  omega

lemma charge_split (w : World) (f : Fermion) (b : Fin w.nBasic) (hb : b ∈ w.content f) :
    clusterCharge w (w.content f) = w.basicCharge b + clusterCharge w (remainder w f b) := by
  unfold clusterCharge remainder
  conv_lhs => rw [← Multiset.cons_erase hb]
  rw [Multiset.map_cons, Multiset.sum_cons]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hex : ∀ f, ∃ b, b ∈ w.content f :=
    fun f => Multiset.exists_mem_of_ne_zero (w.content_ne f)
  choose g hg using hex
  let G : Fermion → (constituentsUsed w) := fun f =>
    ⟨g f, Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Multiset.mem_toFinset.mpr (hg f)⟩⟩
  obtain ⟨f, f', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt G
    (by rw [Fintype.card_coe]; exact h.2)
  have heq' : g f = g f' := congrArg Subtype.val heq
  have hb' : g f ∈ w.content f' := by rw [heq']; exact hg f'
  refine ⟨f, f', hne, g f, hg f, hb', rem_ne w f _ (hg f) (h.1 f),
    rem_ne w f' _ hb' (h.1 f'), ?_⟩
  have e1 := charge_split w f (g f) (hg f)
  have e2 := charge_split w f' (g f) hb'
  have c1 := w.charge_add f
  have c2 := w.charge_add f'
  unfold clusterCharge at e1 e2 ⊢
  linarith

lemma elem_mem (f : Fermion) (b : Fin elementaryWorld.nBasic)
    (hb : b ∈ elementaryWorld.content f) : (b : Fin (3 * 4)) = finProdFinEquiv f := by
  first
    | exact Multiset.mem_singleton.mp hb
    | (simp only [elementaryWorld, Multiset.mem_singleton] at hb; exact hb)
    | (simp only [elementaryWorld] at hb; exact Multiset.mem_singleton.mp hb)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨f, f', hne, b, hb, hb', -⟩
  have h1 := elem_mem f b hb
  have h2 := elem_mem f' b hb'
  exact hne (finProdFinEquiv.injective (h1.symm.trans h2))
