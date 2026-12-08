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
/-- Every quark and lepton contains a basic constituent carrying at most half of its
electric charge in the direction of that charge (or charge of opposite sign):
`2 * Q * q ≤ Q ^ 2`. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    2 * (smCharge f.2 * w.basicCharge b) ≤ smCharge f.2 ^ 2

-- @@ Proof
lemma card_mul_le_sum {α : Type*} (t : Multiset α) (g : α → ℚ) (c : ℚ)
    (h : ∀ b ∈ t, c ≤ g b) : (Multiset.card t : ℚ) * c ≤ (t.map g).sum := by
  revert h
  refine Multiset.induction_on t ?_ ?_
  · intro _; simp
  · intro a t ih h
    have ha := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have ht := ih (fun b hb => h b (Multiset.mem_cons.2 (Or.inr hb)))
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
      Nat.cast_one]
    linarith

lemma sum_map_mul {α : Type*} (t : Multiset α) (g : α → ℚ) (a : ℚ) :
    (t.map (fun b => a * g b)).sum = a * (t.map g).sum := by
  refine Multiset.induction_on t ?_ ?_
  · simp
  · intro x t ih
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h f
  by_contra hcon
  push_neg at hcon
  obtain ⟨b0, hb0⟩ := Multiset.exists_mem_of_ne_zero (w.content_ne f)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hb0
  have hcard := h.1 f
  have hsum := w.charge_add f
  rw [ht] at hcard hsum hcon
  simp only [Multiset.card_cons] at hcard
  simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
  have h0 := hcon b0 (Multiset.mem_cons.2 (Or.inl rfl))
  have ht' : ∀ b ∈ t, smCharge f.2 ^ 2 / 2 ≤ smCharge f.2 * w.basicCharge b := by
    intro b hb
    have := hcon b (Multiset.mem_cons.2 (Or.inr hb))
    linarith
  have hle0 := card_mul_le_sum t (fun b => smCharge f.2 * w.basicCharge b)
    (smCharge f.2 ^ 2 / 2) ht'
  rw [sum_map_mul] at hle0
  have hQ : smCharge f.2 * w.basicCharge b0 + smCharge f.2 * (t.map w.basicCharge).sum
      = smCharge f.2 ^ 2 := by
    rw [← mul_add, hsum]; ring
  have hc : (1:ℚ) ≤ (Multiset.card t : ℚ) := by
    exact_mod_cast (by omega : 1 ≤ Multiset.card t)
  have hnn : (0:ℚ) ≤ smCharge f.2 ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc hnn, h0]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, fun h => ?_⟩
  obtain ⟨b, hb, hle⟩ := h ((0 : Fin 3), (2 : Fin 4))
  have hb' : b = finProdFinEquiv ((0 : Fin 3), (2 : Fin 4)) := Multiset.mem_singleton.mp hb
  subst hb'
  have hq : elementaryWorld.basicCharge (finProdFinEquiv ((0 : Fin 3), (2 : Fin 4))) = -1 := by
    show smCharge (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 3), (2 : Fin 4)))).2 = -1
    rw [Equiv.symm_apply_apply]
    simp [smCharge]
  rw [hq] at hle
  norm_num [smCharge] at hle
