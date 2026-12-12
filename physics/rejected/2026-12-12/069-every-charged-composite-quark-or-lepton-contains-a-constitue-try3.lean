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
/-- Every electrically charged quark or lepton (charge Q ≠ 0) has a basic constituent of
charge q with 2·q·Q ≤ Q², i.e. q/Q ≤ 1/2: some constituent carries at most half the
particle's charge in its direction. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, smCharge f.2 ≠ 0 →
    ∃ b ∈ w.content f, 2 * (w.basicCharge b * smCharge f.2) ≤ smCharge f.2 ^ 2

-- @@ Proof
lemma wild_sum_ge {α : Type*} (g : α → ℚ) (a : ℚ) (s : Multiset α)
    (h : ∀ b ∈ s, a ≤ g b) :
    (Multiset.card s : ℚ) * a ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have hx := h x (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    push_cast
    nlinarith [hx, hs]

lemma wild_sum_scale {α : Type*} (c : α → ℚ) (k : ℚ) (s : Multiset α) :
    (s.map (fun b => k * c b)).sum = k * (s.map c).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

lemma wild_half_charge {α : Type*} (s : Multiset α) (c : α → ℚ) (Q : ℚ) (hQ : Q ≠ 0)
    (hcard : 2 ≤ Multiset.card s) (hsum : (s.map c).sum = Q) :
    ∃ b ∈ s, 2 * (c b * Q) ≤ Q ^ 2 := by
  by_contra hcon
  push_neg at hcon
  have hne : s ≠ 0 := by
    intro h0
    rw [h0] at hcard
    simp at hcard
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hxlt := hcon x (by simp)
  have ht : (Multiset.card t : ℚ) * Q ^ 2 ≤ (t.map (fun b => 2 * Q * c b)).sum :=
    wild_sum_ge _ _ t (fun b hb => by
      have := hcon b (by simp [hb])
      nlinarith [this])
  have ht' := wild_sum_scale c (2 * Q) t
  rw [Multiset.map_cons, Multiset.sum_cons] at hsum
  rw [Multiset.card_cons] at hcard
  have h1 : 1 ≤ Multiset.card t := by omega
  have ht1 : (1 : ℚ) ≤ (Multiset.card t : ℚ) := by exact_mod_cast h1
  have hQ2 : 0 < Q ^ 2 := lt_of_le_of_ne (sq_nonneg Q) (Ne.symm (pow_ne_zero 2 hQ))
  have h3 : 0 ≤ ((Multiset.card t : ℚ) - 1) * Q ^ 2 := mul_nonneg (by linarith) hQ2.le
  have h4 : 2 * Q * c x + 2 * Q * (t.map c).sum = 2 * Q ^ 2 := by
    rw [← mul_add, hsum]
    ring
  nlinarith [hxlt, ht, ht', h3, h4]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw f hf
  exact wild_half_charge (w.content f) w.basicCharge (smCharge f.2) hf (hw.1 f)
    (w.charge_add f)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, fun h => ?_⟩
  have hQ : smCharge ((0 : Fin 3), (2 : Fin 4)).2 = -1 := by
    first
    | rfl
    | simp [smCharge]
    | norm_num [smCharge]
  have hne : smCharge ((0 : Fin 3), (2 : Fin 4)).2 ≠ 0 := by
    rw [hQ]
    norm_num
  obtain ⟨b, hb, hle⟩ := h ((0 : Fin 3), (2 : Fin 4)) hne
  have hb' : b = finProdFinEquiv ((0 : Fin 3), (2 : Fin 4)) := Multiset.mem_singleton.mp hb
  subst hb'
  have hc : elementaryWorld.basicCharge (finProdFinEquiv ((0 : Fin 3), (2 : Fin 4))) = -1 := by
    first
    | rfl
    | simp [elementaryWorld, smCharge]
    | norm_num [elementaryWorld, smCharge]
  rw [hc, hQ] at hle
  norm_num at hle
