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
/-- Every quark and lepton `f` (charge `Q`) contains a constituent of charge `q` with
`q * Q ≤ Q^2 / 2` (at most half its charge along its own charge direction), and if `Q ≠ 0`
also a constituent whose charge has the same sign as `Q`. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion,
    (∃ b ∈ w.content f, w.basicCharge b * smCharge f.2 ≤ smCharge f.2 ^ 2 / 2) ∧
    (smCharge f.2 ≠ 0 → ∃ b ∈ w.content f, 0 < w.basicCharge b * smCharge f.2)

-- @@ Proof
lemma sum_map_mul {α : Type*} (s : Multiset α) (g : α → ℚ) (Q : ℚ) :
    (s.map (fun b => g b * Q)).sum = (s.map g).sum * Q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]
    ring

lemma card_mul_le_sum (s : Multiset ℚ) (c : ℚ) (h : ∀ x ∈ s, c ≤ x) :
    (Multiset.card s : ℚ) * c ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : c ≤ a := h a (by simp)
    have ht : (Multiset.card t : ℚ) * c ≤ t.sum := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.card_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_one]
    have e : ((Multiset.card t : ℚ) + 1) * c = (Multiset.card t : ℚ) * c + c := by ring
    linarith

lemma card_mul_lt_sum (s : Multiset ℚ) (c : ℚ) (hs : s ≠ 0) (h : ∀ x ∈ s, c < x) :
    (Multiset.card s : ℚ) * c < s.sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  have h1 : c < a := h a ha
  have h2 : (Multiset.card (s.erase a) : ℚ) * c ≤ (s.erase a).sum :=
    card_mul_le_sum _ c (fun x hx => le_of_lt (h x (Multiset.mem_of_mem_erase hx)))
  rw [← Multiset.cons_erase ha]
  rw [Multiset.card_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_one]
  have e : ((Multiset.card (s.erase a) : ℚ) + 1) * c
      = (Multiset.card (s.erase a) : ℚ) * c + c := by ring
  linarith

lemma sum_nonpos' (s : Multiset ℚ) (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw f
  have hcard : 2 ≤ Multiset.card (w.content f) := hw.1 f
  have hsum : ((w.content f).map (fun b => w.basicCharge b * smCharge f.2)).sum
      = smCharge f.2 * smCharge f.2 := by
    rw [sum_map_mul (w.content f) w.basicCharge (smCharge f.2), w.charge_add f]
  constructor
  · by_contra H
    push_neg at H
    have hlt := card_mul_lt_sum
      ((w.content f).map (fun b => w.basicCharge b * smCharge f.2))
      (smCharge f.2 ^ 2 / 2) (by simpa using w.content_ne f) (by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
        exact H b hb)
    rw [hsum, Multiset.card_map] at hlt
    have hc : (2 : ℚ) ≤ (Multiset.card (w.content f) : ℚ) := by exact_mod_cast hcard
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (smCharge f.2))]
  · intro hQ
    by_contra H
    push_neg at H
    have hle := sum_nonpos'
      ((w.content f).map (fun b => w.basicCharge b * smCharge f.2)) (by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
        exact H b hb)
    rw [hsum] at hle
    have hpos := mul_self_pos.mpr hQ
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  intro h
  obtain ⟨⟨b, hb, hle⟩, _⟩ := h ((0, 0) : Fermion)
  have hb' : b = finProdFinEquiv ((0, 0) : Fermion) := Multiset.mem_singleton.mp hb
  have hq : elementaryWorld.basicCharge (finProdFinEquiv ((0, 0) : Fermion)) = 2 / 3 := by
    show smCharge (finProdFinEquiv.symm (finProdFinEquiv ((0, 0) : Fermion))).2 = 2 / 3
    rw [Equiv.symm_apply_apply]
    simp [smCharge]
  rw [hb', hq] at hle
  norm_num [smCharge] at hle
