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
/-- Two different collections of observed quarks/leptons (occupation numbers `a`, `b`)
contain exactly the same number of every basic constituent species. -/
def Result (w : World) : Prop :=
  ∃ a b : Fermion → ℕ, a ≠ b ∧
    ∀ x : Fin w.nBasic,
      ∑ f, a f * Multiset.count x (w.content f) = ∑ f, b f * Multiset.count x (w.content f)

-- @@ Proof
/-- Constituent-count vector of a fermion, indexed by the used basic species. -/
def countVec (w : World) (f : Fermion) : constituentsUsed w → ℤ :=
  fun s => (Multiset.count s.1 (w.content f) : ℤ)

lemma toNat_sub_toNat_neg' (n : ℤ) : ((n.toNat : ℤ) - ((-n).toNat : ℤ)) = n := by
  rcases le_total 0 n with h | h
  · rw [Int.toNat_of_nonneg h, Int.toNat_eq_zero.mpr (show -n ≤ 0 by omega)]; simp
  · rw [Int.toNat_eq_zero.mpr h, Int.toNat_of_nonneg (show (0:ℤ) ≤ -n by omega)]; simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hcard := hw.2
  have hnot : ¬ LinearIndependent ℤ (countVec w) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg, i, hi⟩ := hnot
  refine ⟨fun f => (g f).toNat, fun f => (-g f).toNat, ?_, ?_⟩
  · intro hab
    have h1 : (g i).toNat = (-g i).toNat := congrFun hab i
    have h2 := toNat_sub_toNat_neg' (g i)
    rw [h1, sub_self] at h2
    exact hi h2.symm
  · intro x
    by_cases hx : x ∈ constituentsUsed w
    · have hx' : ∑ f, g f * (Multiset.count x (w.content f) : ℤ) = 0 := by
        have := congrFun hg ⟨x, hx⟩
        simpa [countVec, Finset.sum_apply] using this
      have key : ∀ f, ((g f).toNat : ℤ) * (Multiset.count x (w.content f) : ℤ)
          - ((-g f).toNat : ℤ) * (Multiset.count x (w.content f) : ℤ)
          = g f * (Multiset.count x (w.content f) : ℤ) := by
        intro f; rw [← sub_mul, toNat_sub_toNat_neg']
      apply Nat.cast_injective (R := ℤ)
      simp only [Nat.cast_sum, Nat.cast_mul]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp only [key]
      exact hx'
    · have h0 : ∀ f, Multiset.count x (w.content f) = 0 := by
        intro f
        rw [Multiset.count_eq_zero]
        intro hmem
        apply hx
        simp only [constituentsUsed, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Multiset.mem_toFinset]
        exact ⟨f, hmem⟩
      simp [h0]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨a, b, hab, h⟩
  apply hab
  funext f
  have := h (finProdFinEquiv f)
  have hc : ∀ f' : Fermion,
      Multiset.count (α := Fin elementaryWorld.nBasic) (finProdFinEquiv f)
        (elementaryWorld.content f') = if f' = f then 1 else 0 := by
    intro f'
    by_cases hf : f' = f
    · subst hf
      rw [if_pos rfl]
      exact Multiset.count_singleton_self _
    · rw [if_neg hf]
      exact Multiset.count_eq_zero.mpr
        (fun hm => hf (finProdFinEquiv.injective (Multiset.mem_singleton.mp hm)).symm)
  simpa [hc, Finset.sum_ite_eq'] using this
