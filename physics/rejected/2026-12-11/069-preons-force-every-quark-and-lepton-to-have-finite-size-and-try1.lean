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
/-- Two distinct observed fermions contain a common basic species. -/
def SharesConstituent (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g

/-- Every quark and lepton has positive size, and some two of them share a constituent. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧ SharesConstituent w

-- @@ Proof
theorem radius_pos_of_composite (w : World) (f : Fermion)
    (h2 : 2 ≤ Multiset.card (w.content f)) : 0 < w.radius f := by
  have hne : w.radius f ≠ 0 := by
    intro h0
    have h1 := (w.pointlike_iff f).1 h0
    omega
  exact lt_of_le_of_ne (w.radius_nonneg f) (Ne.symm hne)

theorem shares_of_few (w : World)
    (h : (constituentsUsed w).card < Fintype.card Fermion) : SharesConstituent w := by
  by_contra hcon
  have hb : ∀ f, ∃ b, b ∈ w.content f :=
    fun f => Multiset.exists_mem_of_ne_zero (w.content_ne f)
  choose b hbmem using hb
  have hmem : ∀ f, b f ∈ constituentsUsed w := by
    intro f
    simp only [constituentsUsed, Finset.mem_biUnion]
    exact ⟨f, Finset.mem_univ _, Multiset.mem_toFinset.2 (hbmem f)⟩
  let g : Fermion → {x // x ∈ constituentsUsed w} := fun f => ⟨b f, hmem f⟩
  have hg : Function.Injective g := by
    intro f₁ f₂ heq
    by_contra hne
    apply hcon
    refine ⟨f₁, f₂, hne, b f₁, hbmem f₁, ?_⟩
    have hval : b f₁ = b f₂ := congrArg Subtype.val heq
    rw [hval]
    exact hbmem f₂
  have hle := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe] at hle
  exact absurd hle (not_le.mpr h)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  exact ⟨fun f => radius_pos_of_composite w f (h.1 f), shares_of_few w h.2⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  intro h
  have h0 := h.1 (0, 0)
  exact lt_irrefl (0 : ℝ) h0
