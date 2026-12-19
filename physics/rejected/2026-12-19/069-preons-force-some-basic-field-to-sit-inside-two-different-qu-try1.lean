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
/-- Some basic field is a constituent of two different observed fermions. -/
def SharedConstituent (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g

/-- Two distinct quarks/leptons share a basic constituent, and every quark and lepton
has strictly positive spatial extent (finite compositeness scale). -/
def Result (w : World) : Prop :=
  SharedConstituent w ∧ ∀ f : Fermion, 0 < w.radius f

-- @@ Proof
theorem shared_of_few (w : World)
    (h : (constituentsUsed w).card < Fintype.card Fermion) : SharedConstituent w := by
  by_contra hns
  have hne : ∀ f, ∃ b, b ∈ w.content f :=
    fun f => Multiset.exists_mem_of_ne_zero (w.content_ne f)
  choose pick hpick using hne
  have hinj : Set.InjOn pick ((Finset.univ : Finset Fermion) : Set Fermion) := by
    intro a _ b _ hab
    by_contra hneq
    apply hns
    refine ⟨a, b, hneq, pick a, hpick a, ?_⟩
    rw [hab]
    exact hpick b
  have hle : (Finset.univ : Finset Fermion).card ≤ (constituentsUsed w).card := by
    refine Finset.card_le_card_of_injOn pick ?_ hinj
    intro a _
    show pick a ∈ constituentsUsed w
    unfold constituentsUsed
    rw [Finset.mem_biUnion]
    exact ⟨a, Finset.mem_univ _, Multiset.mem_toFinset.mpr (hpick a)⟩
  rw [Finset.card_univ] at hle
  exact absurd h (not_lt.mpr hle)

theorem extended_of_bound (w : World)
    (h : ∀ f : Fermion, 2 ≤ Multiset.card (w.content f)) :
    ∀ f : Fermion, 0 < w.radius f := by
  intro f
  rcases (w.radius_nonneg f).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have h1 := (w.pointlike_iff f).1 heq.symm
    have h2 := h f
    omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  exact ⟨shared_of_few w hw.2, extended_of_bound w hw.1⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨⟨f, g, hfg, b, hf, hg⟩, _⟩
  first
    | exact hfg (finProdFinEquiv.injective
        ((Multiset.mem_singleton.mp hf).symm.trans (Multiset.mem_singleton.mp hg)))
    | (simp [elementaryWorld] at hf hg
       exact hfg (finProdFinEquiv.injective (hf.symm.trans hg)))
