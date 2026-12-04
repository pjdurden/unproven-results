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
/-- Constituent content of a collection containing `n f` copies of each observed fermion `f`. -/
def preonContent (w : World) (n : Fermion → ℕ) : Multiset (Fin w.nBasic) :=
  ∑ f, n f • w.content f

/-- Total electric charge of a collection containing `n f` copies of each fermion `f`. -/
def totalCharge (n : Fermion → ℕ) : ℚ := ∑ f, (n f : ℚ) * smCharge f.2

/-- There is a rearrangement A → B between two disjoint, non-empty collections of observed
quarks and leptons that have identical constituent content (every preon number conserved)
and equal electric charge. -/
def Result (w : World) : Prop :=
  ∃ a b : Fermion → ℕ,
    (∃ f, a f ≠ 0) ∧ (∃ f, b f ≠ 0) ∧ (∀ f, a f = 0 ∨ b f = 0) ∧
    preonContent w a = preonContent w b ∧ totalCharge a = totalCharge b

-- @@ Proof
lemma count_preonContent (w : World) (n : Fermion → ℕ) (s : Fin w.nBasic) :
    (preonContent w n).count s = ∑ f, n f * (w.content f).count s := by
  simp [preonContent, Multiset.count_sum', Multiset.count_nsmul]

lemma charge_preonContent (w : World) (n : Fermion → ℕ) :
    ((preonContent w n).map w.basicCharge).sum = totalCharge n := by
  unfold preonContent totalCharge
  let φ : Multiset (Fin w.nBasic) →+ ℚ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom w.basicCharge)
  have hφ : ∀ m, φ m = (m.map w.basicCharge).sum := fun m => rfl
  rw [← hφ, map_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [map_nsmul, hφ, w.charge_add, nsmul_eq_mul]

lemma exists_relation (w : World)
    (h : (constituentsUsed w).card < Fintype.card Fermion) :
    ∃ g : Fermion → ℤ, (∀ s : Fin w.nBasic,
      ∑ f, g f * ((w.content f).count s : ℤ) = 0) ∧ ∃ f, g f ≠ 0 := by
  let v : Fermion → (↥(constituentsUsed w) → ℤ) :=
    fun f s => ((w.content f).count (s : Fin w.nBasic) : ℤ)
  have hli : ¬ LinearIndependent ℤ v := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, f0, hf0⟩ := hli
  refine ⟨g, fun s => ?_, f0, hf0⟩
  by_cases hs : s ∈ constituentsUsed w
  · have := congrFun hg ⟨s, hs⟩
    simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  · apply Finset.sum_eq_zero
    intro f _
    have h0 : (w.content f).count s = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm
      exact hs (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Multiset.mem_toFinset.mpr hm⟩)
    simp [h0]

lemma result_of_split (w : World) (a b : Fermion → ℕ) (f0 : Fermion)
    (hdis : ∀ f, a f = 0 ∨ b f = 0) (ha0 : a f0 ≠ 0)
    (hrel : ∀ s : Fin w.nBasic,
      ∑ f, ((a f : ℤ) - (b f : ℤ)) * ((w.content f).count s : ℤ) = 0) :
    Result w := by
  have hcount : ∀ s, (preonContent w a).count s = (preonContent w b).count s := by
    intro s
    rw [count_preonContent, count_preonContent]
    have h1 := hrel s
    have h2 : ((∑ f, a f * (w.content f).count s : ℕ) : ℤ)
        = ((∑ f, b f * (w.content f).count s : ℕ) : ℤ) := by
      push_cast
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl (fun f _ => ?_)).trans h1
      ring
    exact_mod_cast h2
  have heq : preonContent w a = preonContent w b := by
    ext s
    exact hcount s
  have hb : ∃ f, b f ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ f, b f = 0 := by
      intro f
      by_contra hf
      exact hcon ⟨f, hf⟩
    obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero (w.content_ne f0)
    have h1 := hcount s
    rw [count_preonContent, count_preonContent] at h1
    simp only [hcon', zero_mul, Finset.sum_const_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff.mp h1) f0 (Finset.mem_univ _)
    have h3 : 0 < (w.content f0).count s := Multiset.count_pos.mpr hs
    rcases mul_eq_zero.mp h2 with h | h
    · exact ha0 h
    · omega
  have hq : totalCharge a = totalCharge b := by
    rw [← charge_preonContent w a, ← charge_preonContent w b, heq]
  exact ⟨a, b, ⟨f0, ha0⟩, hb, hdis, heq, hq⟩

lemma result_of_relation (w : World) (g : Fermion → ℤ)
    (hg : ∀ s : Fin w.nBasic, ∑ f, g f * ((w.content f).count s : ℤ) = 0)
    (f0 : Fermion) (hf0 : 0 < g f0) : Result w := by
  refine result_of_split w (fun f => (g f).toNat) (fun f => (-g f).toNat) f0 ?_ ?_ ?_
  · intro f
    rcases le_total 0 (g f) with h | h
    · right
      show (-g f).toNat = 0
      exact Int.toNat_eq_zero.mpr (show -g f ≤ 0 by omega)
    · left
      show (g f).toNat = 0
      exact Int.toNat_eq_zero.mpr h
  · intro h0
    have h0' : (g f0).toNat = 0 := h0
    have h1 : (((g f0).toNat : ℕ) : ℤ) = g f0 := Int.toNat_of_nonneg hf0.le
    rw [h0'] at h1
    omega
  · intro s
    refine (Finset.sum_congr rfl (fun f _ => ?_)).trans (hg s)
    show (((g f).toNat : ℤ) - ((-g f).toNat : ℤ)) * ((w.content f).count s : ℤ)
      = g f * ((w.content f).count s : ℤ)
    congr 1
    rcases le_total 0 (g f) with h | h
    · rw [Int.toNat_of_nonneg h, Int.toNat_eq_zero.mpr (show -g f ≤ 0 by omega)]
      simp
    · rw [Int.toNat_eq_zero.mpr h, Int.toNat_of_nonneg (show 0 ≤ -g f by omega)]
      simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨g, hg, f0, hf0⟩ := exists_relation w hw.2
  rcases lt_or_gt_of_ne hf0 with h | h
  · refine result_of_relation w (fun f => -g f) ?_ f0 (show 0 < -g f0 by omega)
    intro s
    have hs := hg s
    calc ∑ f, (fun f => -g f) f * ((w.content f).count s : ℤ)
        = -(∑ f, g f * ((w.content f).count s : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          simp only [neg_mul]
      _ = 0 := by rw [hs, neg_zero]
  · exact result_of_relation w g hg f0 h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨a, b, ⟨f0, hf0⟩, _, hdis, heq, _⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin elementaryWorld.nBasic, s = finProdFinEquiv f0 := ⟨_, rfl⟩
  have key : ∀ n : Fermion → ℕ, (preonContent elementaryWorld n).count s = n f0 := by
    intro n
    rw [count_preonContent, Finset.sum_eq_single f0]
    · subst hs
      have h1 : Multiset.count (finProdFinEquiv f0)
          ({finProdFinEquiv f0} : Multiset (Fin (3 * 4))) = 1 :=
        Multiset.count_singleton_self _
      show n f0 * Multiset.count (finProdFinEquiv f0)
          ({finProdFinEquiv f0} : Multiset (Fin (3 * 4))) = n f0
      rw [h1, mul_one]
    · intro f _ hf
      subst hs
      have hne : finProdFinEquiv f0 ≠ finProdFinEquiv f :=
        fun h => hf (finProdFinEquiv.injective h).symm
      have hz : Multiset.count (finProdFinEquiv f0)
          ({finProdFinEquiv f} : Multiset (Fin (3 * 4))) = 0 := by
        rw [Multiset.count_eq_zero, Multiset.mem_singleton]
        exact hne
      show n f * Multiset.count (finProdFinEquiv f0)
          ({finProdFinEquiv f} : Multiset (Fin (3 * 4))) = 0
      rw [hz, mul_zero]
    · simp
  have h := key a
  rw [heq, key b] at h
  rcases hdis f0 with h0 | h0 <;> omega
