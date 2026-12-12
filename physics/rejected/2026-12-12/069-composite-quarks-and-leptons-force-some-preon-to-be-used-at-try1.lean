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
/-- Total number of times basic species `b` appears, with multiplicity, in the constituent
content of all twelve quarks and leptons. -/
def occurrences (w : World) (b : Fin w.nBasic) : ℕ :=
  ∑ f : Fermion, Multiset.count b (w.content f)

/-- Some basic species is used at least three times across the quark/lepton spectrum. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.nBasic, 3 ≤ occurrences w b

-- @@ Proof
theorem card_eq_sum_count {n : ℕ} (m : Multiset (Fin n)) :
    Multiset.card m = ∑ b : Fin n, Multiset.count b m := by
  first
  | (exact (Multiset.sum_count_eq m).symm)
  | (rw [← Multiset.toFinset_sum_count_eq m]
     apply Finset.sum_subset (Finset.subset_univ _)
     intro x _ hx
     simpa [Multiset.mem_toFinset] using hx)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨h2, hlt⟩ := h
  by_contra hcon
  unfold Result at hcon
  push_neg at hcon
  have hle : ∀ b, occurrences w b ≤ 2 := by
    intro b
    have := hcon b
    omega
  have hzero : ∀ b ∉ constituentsUsed w, occurrences w b = 0 := by
    intro b hb
    unfold occurrences
    apply Finset.sum_eq_zero
    intro f _
    rw [Multiset.count_eq_zero]
    intro hmem
    apply hb
    unfold constituentsUsed
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Multiset.mem_toFinset.mpr hmem⟩
  have hcard : Fintype.card Fermion = 12 := by
    rfl
  have h24 : 24 ≤ ∑ f : Fermion, Multiset.card (w.content f) := by
    calc 24 = ∑ _f : Fermion, 2 := by simp
      _ ≤ ∑ f : Fermion, Multiset.card (w.content f) :=
            Finset.sum_le_sum (fun f _ => h2 f)
  have hswap : ∑ f : Fermion, Multiset.card (w.content f)
      = ∑ b : Fin w.nBasic, occurrences w b := by
    unfold occurrences
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun f _ => card_eq_sum_count _)
  have hrestrict : ∑ b : Fin w.nBasic, occurrences w b
      = ∑ b ∈ constituentsUsed w, occurrences w b := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    exact hzero b hb
  have hbound : ∑ b ∈ constituentsUsed w, occurrences w b
      ≤ 2 * (constituentsUsed w).card := by
    calc ∑ b ∈ constituentsUsed w, occurrences w b
        ≤ ∑ _b ∈ constituentsUsed w, 2 := Finset.sum_le_sum (fun b _ => hle b)
      _ = 2 * (constituentsUsed w).card := by
        rw [Finset.sum_const, smul_eq_mul]
        ring
  rw [hcard] at hlt
  omega

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨b, hb⟩
  unfold occurrences at hb
  rw [Finset.sum_eq_single ((finProdFinEquiv (m := 3) (n := 4)).symm b)] at hb
  · have e : finProdFinEquiv ((finProdFinEquiv (m := 3) (n := 4)).symm b) = b :=
      Equiv.apply_symm_apply _ b
    have hone : Multiset.count b
        (elementaryWorld.content ((finProdFinEquiv (m := 3) (n := 4)).symm b)) = 1 := by
      show Multiset.count b
        ({finProdFinEquiv ((finProdFinEquiv (m := 3) (n := 4)).symm b)} :
          Multiset (Fin (3 * 4))) = 1
      first
      | (rw [e]; exact Multiset.count_singleton_self b)
      | (rw [e]; simp)
      | (simp only [e, Multiset.count_singleton_self])
      | (exact e ▸ Multiset.count_singleton_self b)
    omega
  · intro f _ hf
    rw [Multiset.count_eq_zero]
    intro hmem
    have h : b = finProdFinEquiv f := Multiset.mem_singleton.mp hmem
    apply hf
    subst h
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h
