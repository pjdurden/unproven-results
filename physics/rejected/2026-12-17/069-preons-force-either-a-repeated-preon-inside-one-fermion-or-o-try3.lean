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
/-- Total number of copies of basic species `x` across the twelve observed fermions. -/
def mult (w : World) (x : Fin w.nBasic) : ℕ := ∑ f, Multiset.count x (w.content f)

/-- Some basic species either occurs twice inside one observed fermion, or is a
constituent of at least three different observed fermions. -/
def Result (w : World) : Prop :=
  ∃ x : Fin w.nBasic,
    (∃ f : Fermion, 2 ≤ Multiset.count x (w.content f)) ∨
    3 ≤ (Finset.univ.filter (fun f : Fermion => x ∈ w.content f)).card

-- @@ Proof
lemma sum_univ_count {n : ℕ} (s : Multiset (Fin n)) :
    ∑ x, Multiset.count x s = Multiset.card s := by
  rw [← Multiset.toFinset_sum_count_eq]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact Multiset.count_eq_zero.mpr (by simpa using hx)

lemma total_mult (w : World) :
    ∑ x, mult w x = ∑ f, Multiset.card (w.content f) := by
  unfold mult
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun f _ => sum_univ_count _)

lemma used_mult (w : World) :
    ∑ x ∈ constituentsUsed w, mult w x = ∑ x, mult w x := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  unfold mult
  apply Finset.sum_eq_zero
  intro f _
  apply Multiset.count_eq_zero.mpr
  intro hmem
  apply hx
  unfold constituentsUsed
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset]
  exact ⟨f, hmem⟩

lemma exists_three (w : World) (h : Hypothesis w) : ∃ x, 3 ≤ mult w x := by
  by_contra hne
  push_neg at hne
  have h1 : ∑ x ∈ constituentsUsed w, mult w x ≤ ∑ x ∈ constituentsUsed w, 2 :=
    Finset.sum_le_sum (fun x _ => by have := hne x; omega)
  rw [Finset.sum_const, smul_eq_mul, used_mult, total_mult] at h1
  have h2 : ∑ f : Fermion, 2 ≤ ∑ f, Multiset.card (w.content f) :=
    Finset.sum_le_sum (fun f _ => h.1 f)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  have h3 := h.2
  have hc : Fintype.card Fermion = 12 := by simp
  rw [hc] at h2 h3
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨x, hx⟩ := exists_three w h
  unfold Result
  refine ⟨x, ?_⟩
  by_cases hc : ∃ f : Fermion, 2 ≤ Multiset.count x (w.content f)
  · exact Or.inl hc
  · right
    push_neg at hc
    rw [Finset.card_filter]
    calc 3 ≤ mult w x := hx
      _ = _ := by
        unfold mult
        apply Finset.sum_congr rfl
        intro f _
        have hf := hc f
        split_ifs with hm
        · have hpos : 0 < Multiset.count x (w.content f) := Multiset.count_pos.mpr hm
          omega
        · exact Multiset.count_eq_zero.mpr hm

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨x, hx | hx⟩ := h
  · obtain ⟨f, hf⟩ := hx
    have h1 := Multiset.count_le_card x (elementaryWorld.content f)
    have h2 : Multiset.card (elementaryWorld.content f) = 1 := by simp [elementaryWorld]
    omega
  · refine absurd hx (not_le.mpr (Nat.lt_of_le_of_lt (Finset.card_le_one.mpr ?_) (by norm_num)))
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' : x = finProdFinEquiv a := Multiset.mem_singleton.mp ha
    have hb' : x = finProdFinEquiv b := Multiset.mem_singleton.mp hb
    exact finProdFinEquiv.injective (ha'.symm.trans hb')
