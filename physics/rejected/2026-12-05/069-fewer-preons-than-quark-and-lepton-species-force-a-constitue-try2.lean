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
/-- Two different collections of quarks and leptons (given by multiplicities `n` and `m`)
contain exactly the same number of every basic constituent species, so one can turn into
the other by moving preons around. -/
def Result (w : World) : Prop :=
  ∃ n m : Fermion → ℕ, n ≠ m ∧
    ∀ b : Fin w.nBasic,
      ∑ f, n f * (w.content f).count b = ∑ f, m f * (w.content f).count b

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  classical
  let v : Fermion → (↥(constituentsUsed w) → ℤ) :=
    fun f b => ((w.content f).count b.1 : ℤ)
  have hli : ¬ LinearIndependent ℤ v := by
    intro h
    have h1 := h.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    exact absurd h1 (not_le.mpr hw.2)
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨fun f => (g f).toNat, fun f => (-g f).toNat, ?_, ?_⟩
  · intro h
    have h' : (g i).toNat = (-g i).toNat := congrFun h i
    omega
  · intro b
    by_cases hb : b ∈ constituentsUsed w
    · have key : ∑ f, g f * ((w.content f).count b : ℤ) = 0 := by
        have := congrFun hg ⟨b, hb⟩
        simpa [Finset.sum_apply, v] using this
      apply Nat.cast_injective (R := ℤ)
      simp only [Nat.cast_sum, Nat.cast_mul]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← key]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      have hsplit : (((g f).toNat : ℕ) : ℤ) - (((-g f).toNat : ℕ) : ℤ) = g f := by
        omega
      rw [← sub_mul, hsplit]
    · have h0 : ∀ f, (w.content f).count b = 0 := by
        intro f
        rw [Multiset.count_eq_zero]
        intro hmem
        apply hb
        rw [constituentsUsed, Finset.mem_biUnion]
        exact ⟨f, Finset.mem_univ _, Multiset.mem_toFinset.mpr hmem⟩
      simp [h0]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨n, m, hnm, h⟩
  apply hnm
  funext f
  have key : ∀ f₁ : Fermion,
      (elementaryWorld.content f₁).count (finProdFinEquiv f) = if f₁ = f then 1 else 0 := by
    intro f₁
    by_cases hf : f₁ = f
    · subst hf
      rw [if_pos rfl]
      exact Multiset.count_singleton_self _
    · rw [if_neg hf]
      exact Multiset.count_eq_zero.mpr
        (fun hm => hf (finProdFinEquiv.injective ((Multiset.mem_singleton.mp hm).symm)))
  have hs : ∀ k : Fermion → ℕ,
      ∑ f₁, k f₁ * (elementaryWorld.content f₁).count (finProdFinEquiv f) = k f := by
    intro k
    rw [Finset.sum_eq_single f]
    · rw [key f, if_pos rfl, mul_one]
    · intro b _ hb
      rw [key b, if_neg hb, mul_zero]
    · intro hf
      exact absurd (Finset.mem_univ f) hf
  exact (hs n).symm.trans ((h (finProdFinEquiv f)).trans (hs m))
