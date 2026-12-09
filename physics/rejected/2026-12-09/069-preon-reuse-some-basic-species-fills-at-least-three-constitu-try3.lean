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
/-- Total number of times basic species `b` occurs as a constituent, counted with
multiplicity, across all twelve observed quarks and leptons. -/
def totalCount (w : World) (b : Fin w.nBasic) : ℕ :=
  ∑ f : Fermion, (w.content f).count b

/-- Some single basic species fills at least three constituent slots in the
quark/lepton spectrum. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.nBasic, 3 ≤ totalCount w b

-- @@ Proof
theorem card_eq_sum_used (w : World) (f : Fermion) :
    Multiset.card (w.content f) = ∑ b ∈ constituentsUsed w, (w.content f).count b := by
  rw [← Multiset.toFinset_sum_count_eq]
  apply Finset.sum_subset
  · intro b hb
    unfold constituentsUsed
    exact Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _, hb⟩
  · intro b _ hb
    exact Multiset.count_eq_zero.2 (fun h => hb (Multiset.mem_toFinset.2 h))

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨hcomp, hfew⟩ := hw
  by_contra hcon
  unfold Result at hcon
  simp only [not_exists, not_le] at hcon
  have h1 : ∑ f : Fermion, Multiset.card (w.content f)
      = ∑ b ∈ constituentsUsed w, totalCount w b := by
    unfold totalCount
    rw [Finset.sum_congr rfl (fun f _ => card_eq_sum_used w f)]
    exact Finset.sum_comm
  have h2 : 24 ≤ ∑ f : Fermion, Multiset.card (w.content f) := by
    have hle : ∑ _f : Fermion, (2 : ℕ) ≤ ∑ f : Fermion, Multiset.card (w.content f) :=
      Finset.sum_le_sum (fun f _ => hcomp f)
    have hc : ∑ _f : Fermion, (2 : ℕ) = 24 := by
      simp [Finset.sum_const, Finset.card_univ]
    omega
  have h3 : ∑ b ∈ constituentsUsed w, totalCount w b
      ≤ ∑ b ∈ constituentsUsed w, (2 : ℕ) :=
    Finset.sum_le_sum (fun b _ => by have := hcon b; omega)
  have h4 : ∑ b ∈ constituentsUsed w, (2 : ℕ) = (constituentsUsed w).card * 2 := by
    rw [Finset.sum_const, smul_eq_mul]
  have h5 : (constituentsUsed w).card ≤ 11 := by
    have h12 : Fintype.card Fermion = 12 := by simp
    omega
  omega

theorem elementary_total (b : Fin elementaryWorld.nBasic) :
    totalCount elementaryWorld b = 1 := by
  revert b
  show ∀ b : Fin (3 * 4),
    ∑ f : Fermion, Multiset.count b ({finProdFinEquiv f} : Multiset (Fin (3 * 4))) = 1
  intro b
  rw [Finset.sum_eq_single (finProdFinEquiv.symm b)]
  · rw [Equiv.apply_symm_apply]
    exact Multiset.count_singleton_self b
  · intro f _ hf
    apply Multiset.count_eq_zero.2
    intro hm
    apply hf
    rw [Multiset.mem_singleton] at hm
    rw [hm, Equiv.symm_apply_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨b, hb⟩
  have h1 := elementary_total b
  omega
