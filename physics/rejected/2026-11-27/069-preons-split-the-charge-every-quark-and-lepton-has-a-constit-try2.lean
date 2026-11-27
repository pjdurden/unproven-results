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
/-- Every quark and lepton has a constituent carrying at most half of its charge
(measured along that charge): `2 · q_b · Q_f ≤ Q_f²`. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    2 * (w.basicCharge b * smCharge f.2) ≤ smCharge f.2 ^ 2

-- @@ Proof
lemma sum_map_mul_const (Q : ℚ) (u : Multiset ℚ) :
    (u.map (fun x => x * Q)).sum = u.sum * Q := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih => simp [ih, add_mul]

lemma key (s : Multiset ℚ) (Q : ℚ) (hs : 2 ≤ Multiset.card s) (hsum : s.sum = Q) :
    ∃ x ∈ s, 2 * (x * Q) ≤ Q ^ 2 := by
  by_contra h
  have h' : ∀ x ∈ s, Q ^ 2 < 2 * (x * Q) := by
    intro x hx
    by_contra hn
    exact h ⟨x, hx, le_of_not_gt hn⟩
  have hne : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
  obtain ⟨x0, hx0⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx0
  have hct : 1 ≤ Multiset.card t := by
    rw [Multiset.card_cons] at hs
    omega
  have h1 : Q ^ 2 < 2 * (x0 * Q) := h' x0 (by simp)
  have h2 : Multiset.card (t.map (fun x => x * Q)) • (Q ^ 2 / 2)
      ≤ (t.map (fun x => x * Q)).sum := by
    apply Multiset.card_nsmul_le_sum
    intro y hy
    rw [Multiset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := h' x (Multiset.mem_cons_of_mem hx)
    linarith
  rw [Multiset.card_map, sum_map_mul_const, nsmul_eq_mul] at h2
  rw [Multiset.sum_cons] at hsum
  have hQ : 0 ≤ Q ^ 2 := sq_nonneg Q
  have hc : (1 : ℚ) ≤ (Multiset.card t : ℚ) := by exact_mod_cast hct
  have h4 : Q ^ 2 / 2 ≤ (Multiset.card t : ℚ) * (Q ^ 2 / 2) := by nlinarith
  have h5 : x0 * Q + t.sum * Q = Q ^ 2 := by
    rw [← add_mul, hsum]
    ring
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h f
  have hc : 2 ≤ Multiset.card ((w.content f).map w.basicCharge) := by
    rw [Multiset.card_map]
    exact h.1 f
  obtain ⟨x, hx, hle⟩ :=
    key ((w.content f).map w.basicCharge) (smCharge f.2) hc (w.charge_add f)
  rw [Multiset.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨b, hb, hle⟩

lemma up_charge_elem (b : Fin (3 * 4))
    (hb : b = finProdFinEquiv ((0 : Fin 3), (0 : Fin 4))) :
    smCharge ((finProdFinEquiv (m := 3) (n := 4)).symm b).2 = 2 / 3 := by
  subst hb
  rw [Equiv.symm_apply_apply]
  simp [smCharge]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, fun h => ?_⟩
  obtain ⟨b, hb, hle⟩ := h (0, 0)
  have hb' := Multiset.mem_singleton.1 hb
  have hval' : elementaryWorld.basicCharge b = 2 / 3 := up_charge_elem b hb'
  rw [hval'] at hle
  norm_num [smCharge] at hle
