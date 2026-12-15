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
/-- Total constituent content of a collection holding `a f` copies of each fermion `f`. -/
def totalContent (w : World) (a : Fermion → ℕ) : Multiset (Fin w.nBasic) :=
  ∑ f, a f • w.content f

/-- Total observed electric charge of a collection. -/
def totalCharge (a : Fermion → ℕ) : ℚ :=
  ∑ f, (a f : ℚ) * smCharge f.2

/-- Total rest mass of a collection. -/
def totalMass (w : World) (a : Fermion → ℕ) : ℝ :=
  ∑ f, (a f : ℝ) * w.mass f

/-- There are nonempty collections `a`, `b` of quarks and leptons with no species in common,
with identical constituents and equal charge, such that turning `a` into `b` costs no rest
energy, and every participant has nonzero size. -/
def Result (w : World) : Prop :=
  ∃ a b : Fermion → ℕ,
    a ≠ 0 ∧ b ≠ 0 ∧
    (∀ f, a f = 0 ∨ b f = 0) ∧
    totalContent w a = totalContent w b ∧
    totalCharge a = totalCharge b ∧
    totalMass w b ≤ totalMass w a ∧
    (∀ f, (a f ≠ 0 ∨ b f ≠ 0) → 0 < w.radius f)

-- @@ Proof
lemma exists_relation (w : World)
    (h : (constituentsUsed w).card < Fintype.card Fermion) :
    ∃ c : Fermion → ℤ, (∃ f, c f ≠ 0) ∧
      ∀ s : Fin w.nBasic, ∑ f, c f * ((w.content f).count s : ℤ) = 0 := by
  let v : Fermion → (↥(constituentsUsed w) → ℤ) :=
    fun f s => ((w.content f).count s.1 : ℤ)
  have hv : ¬ LinearIndependent ℤ v := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 : Module.finrank ℤ (↥(constituentsUsed w) → ℤ)
        = (constituentsUsed w).card := by
      first
        | rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        | simp
    rw [h2] at h1
    exact absurd h1 (not_le.mpr h)
  obtain ⟨c, hc, f0, hf0⟩ := Fintype.not_linearIndependent_iff.mp hv
  refine ⟨c, ⟨f0, hf0⟩, fun s => ?_⟩
  by_cases hs : s ∈ constituentsUsed w
  · have h3 : ∑ f, (c f • v f) ⟨s, hs⟩ = 0 := by
      have h4 := congrFun hc ⟨s, hs⟩
      rw [Finset.sum_apply] at h4
      exact h4
    refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) h3
    first
      | rfl
      | simp [v]
  · have h0 : ∀ f, (w.content f).count s = 0 := fun f =>
      Multiset.count_eq_zero.mpr (fun hm => hs (by
        unfold constituentsUsed
        exact Finset.mem_biUnion.mpr
          ⟨f, Finset.mem_univ f, Multiset.mem_toFinset.mpr hm⟩))
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [h0 f]
    simp

lemma count_total (w : World) (a : Fermion → ℕ) (s : Fin w.nBasic) :
    (totalContent w a).count s = ∑ f, a f * (w.content f).count s := by
  unfold totalContent
  rw [Multiset.count_sum']
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Multiset.count_nsmul]

lemma balance (w : World) (c : Fermion → ℤ)
    (hc : ∀ s : Fin w.nBasic, ∑ f, c f * ((w.content f).count s : ℤ) = 0) :
    totalContent w (fun f => (c f).toNat) = totalContent w (fun f => (-c f).toNat) := by
  refine Multiset.ext.mpr fun s => ?_
  rw [count_total, count_total]
  have key : ((∑ f, (c f).toNat * (w.content f).count s : ℕ) : ℤ)
      - ((∑ f, (-c f).toNat * (w.content f).count s : ℕ) : ℤ) = 0 := by
    refine Eq.trans ?_ (hc s)
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : ((c f).toNat : ℤ) - ((-c f).toNat : ℤ) = c f := by omega
    rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul, h1]
  exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp key)

lemma totalContent_zero (w : World) : totalContent w 0 = 0 := by
  simp [totalContent]

lemma eq_zero_of_totalContent (w : World) (a : Fermion → ℕ)
    (h : totalContent w a = 0) : a = 0 := by
  funext f
  show a f = 0
  obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero (w.content_ne f)
  have h1 := count_total w a s
  rw [h, Multiset.count_zero] at h1
  have h2 : a f * (w.content f).count s = 0 :=
    Finset.sum_eq_zero_iff.mp h1.symm f (Finset.mem_univ f)
  have h3 : 0 < (w.content f).count s := Multiset.count_pos.mpr hs
  rcases Nat.mul_eq_zero.mp h2 with h4 | h4
  · exact h4
  · omega

lemma totalCharge_eq (w : World) (a : Fermion → ℕ) :
    totalCharge a = ((totalContent w a).map w.basicCharge).sum := by
  let φ : Multiset (Fin w.nBasic) →+ ℚ :=
    { toFun := fun m => (m.map w.basicCharge).sum
      map_zero' := by simp
      map_add' := by intro x y; simp }
  have h : φ (totalContent w a) = ∑ f, a f • φ (w.content f) := by
    unfold totalContent
    rw [map_sum]
    exact Finset.sum_congr rfl fun f _ => map_nsmul φ _ _
  have h' : φ (totalContent w a) = ((totalContent w a).map w.basicCharge).sum := rfl
  rw [← h', h]
  unfold totalCharge
  refine Finset.sum_congr rfl fun f _ => ?_
  have h2 : φ (w.content f) = smCharge f.2 := w.charge_add f
  rw [h2, nsmul_eq_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨c, ⟨f0, hf0⟩, hc⟩ := exists_relation w hw.2
  have hbal := balance w c hc
  have hrad : ∀ f, 0 < w.radius f := fun f =>
    lt_of_le_of_ne (w.radius_nonneg f) (fun h => by
      have h1 := (w.pointlike_iff f).mp h.symm
      have h2 := hw.1 f
      omega)
  have hboth : ¬ ((fun f => (c f).toNat) = (0 : Fermion → ℕ) ∧
      (fun f => (-c f).toNat) = (0 : Fermion → ℕ)) := by
    rintro ⟨h1, h2⟩
    have h3 : (c f0).toNat = 0 := congrFun h1 f0
    have h4 : (-c f0).toNat = 0 := congrFun h2 f0
    omega
  have ha : (fun f => (c f).toNat) ≠ (0 : Fermion → ℕ) := by
    intro h
    refine hboth ⟨h, eq_zero_of_totalContent w _ ?_⟩
    rw [← hbal, h]
    exact totalContent_zero w
  have hb : (fun f => (-c f).toNat) ≠ (0 : Fermion → ℕ) := by
    intro h
    refine hboth ⟨eq_zero_of_totalContent w _ ?_, h⟩
    rw [hbal, h]
    exact totalContent_zero w
  have hd : ∀ f, (c f).toNat = 0 ∨ (-c f).toNat = 0 := by
    intro f
    omega
  have hq : totalCharge (fun f => (c f).toNat) = totalCharge (fun f => (-c f).toNat) := by
    rw [totalCharge_eq w, totalCharge_eq w, hbal]
  rcases le_total (totalMass w (fun f => (-c f).toNat))
      (totalMass w (fun f => (c f).toNat)) with hm | hm
  · exact ⟨fun f => (c f).toNat, fun f => (-c f).toNat, ha, hb, hd, hbal, hq, hm,
      fun f _ => hrad f⟩
  · exact ⟨fun f => (-c f).toNat, fun f => (c f).toNat, hb, ha,
      fun f => (hd f).symm, hbal.symm, hq.symm, hm, fun f _ => hrad f⟩

/-- The basic field that is the fermion `f` itself in the elementary world. -/
def elemIdx (f : Fermion) : Fin elementaryWorld.nBasic :=
  (finProdFinEquiv f : Fin (3 * 4))

lemma elemIdx_inj : Function.Injective elemIdx := fun _ _ h =>
  (finProdFinEquiv (m := 3) (n := 4)).injective h

lemma elem_content (f : Fermion) : elementaryWorld.content f = {elemIdx f} := rfl

lemma elem_count (a : Fermion → ℕ) (f : Fermion) :
    (totalContent elementaryWorld a).count (elemIdx f) = a f := by
  rw [count_total, Finset.sum_eq_single f]
  · rw [elem_content, Multiset.count_singleton_self, mul_one]
  · intro g _ hg
    have hne : elemIdx f ≠ elemIdx g := fun h => hg (elemIdx_inj h).symm
    rw [elem_content, Multiset.count_singleton, if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ f) h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨a, b, ha, _, hd, ht, _⟩
  apply ha
  funext f
  show a f = 0
  have h : a f = b f :=
    (elem_count a f).symm.trans
      ((congrArg (fun m => Multiset.count (elemIdx f) m) ht).trans (elem_count b f))
  rcases hd f with h0 | h0
  · exact h0
  · exact h.trans h0
