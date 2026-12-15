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
/-- All basic constituents contained in a collection of quarks and leptons,
counted with multiplicity. -/
def insides (w : World) (A : Multiset Fermion) : Multiset (Fin w.nBasic) :=
  (A.map w.content).sum

/-- Total observed electric charge of a collection of quarks and leptons. -/
def totalCharge (A : Multiset Fermion) : ℚ :=
  (A.map (fun f => smCharge f.2)).sum

/-- Total rest mass of a collection of quarks and leptons. -/
def totalMass (w : World) (A : Multiset Fermion) : ℝ :=
  (A.map w.mass).sum

/-- There are two nonempty collections `A`, `B` of quarks and leptons with no species in
common, having exactly the same basic constituents and the same electric charge, such that
`A → B` does not increase the total rest mass, and every participant has nonzero size. -/
def Result (w : World) : Prop :=
  ∃ A B : Multiset Fermion,
    A ≠ 0 ∧ B ≠ 0 ∧
    (∀ f ∈ A, f ∉ B) ∧
    insides w A = insides w B ∧
    totalCharge A = totalCharge B ∧
    totalMass w B ≤ totalMass w A ∧
    (∀ f, f ∈ A ∨ f ∈ B → 0 < w.radius f)

-- @@ Proof
theorem insides_cons (w : World) (a : Fermion) (s : Multiset Fermion) :
    insides w (a ::ₘ s) = w.content a + insides w s := by
  simp [insides]

theorem insides_zero (w : World) : insides w 0 = 0 := by
  simp [insides]

theorem mem_insides (w : World) (S : Multiset Fermion) (p : Fin w.nBasic) :
    p ∈ insides w S ↔ ∃ f ∈ S, p ∈ w.content f := by
  induction S using Multiset.induction_on with
  | empty => simp [insides]
  | cons a s ih =>
    rw [insides_cons, Multiset.mem_add, ih]
    simp [Multiset.mem_cons]

theorem insides_ne (w : World) {S : Multiset Fermion} (hS : S ≠ 0) :
    insides w S ≠ 0 := by
  intro h0
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hS
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (w.content_ne f)
  have h1 := (mem_insides w S p).2 ⟨f, hf, hp⟩
  rw [h0] at h1
  simp at h1

/-- The charge of a collection is the charge of its constituents. -/
theorem charge_insides (w : World) (S : Multiset Fermion) :
    ((insides w S).map w.basicCharge).sum = totalCharge S := by
  induction S using Multiset.induction_on with
  | empty => simp [insides, totalCharge]
  | cons a s ih =>
    have ht : totalCharge (a ::ₘ s) = smCharge a.2 + totalCharge s := by
      simp [totalCharge]
    rw [insides_cons, Multiset.map_add, Multiset.sum_add, w.charge_add, ih, ht]

/-- The collection containing `n f` copies of each fermion `f`. -/
def pile (n : Fermion → ℕ) : Multiset Fermion :=
  ∑ f : Fermion, n f • ({f} : Multiset Fermion)

theorem count_pile (n : Fermion → ℕ) (f : Fermion) :
    Multiset.count f (pile n) = n f := by
  unfold pile
  rw [Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  simp

theorem mem_pile (n : Fermion → ℕ) (f : Fermion) : f ∈ pile n ↔ n f ≠ 0 := by
  rw [← Multiset.count_ne_zero, count_pile]

theorem sum_map_pile {M : Type*} [AddCommMonoid M] (s : Finset Fermion)
    (n : Fermion → ℕ) (φ : Fermion → M) :
    ((∑ f ∈ s, n f • ({f} : Multiset Fermion)).map φ).sum = ∑ f ∈ s, n f • φ f := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih,
    Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]

theorem count_insides_pile (w : World) (n : Fermion → ℕ) (p : Fin w.nBasic) :
    Multiset.count p (insides w (pile n))
      = ∑ f : Fermion, n f * Multiset.count p (w.content f) := by
  have h : insides w (pile n) = ∑ f : Fermion, n f • w.content f :=
    sum_map_pile Finset.univ n w.content
  rw [h, Multiset.count_sum']
  apply Finset.sum_congr rfl
  intro f _
  rw [Multiset.count_nsmul]

/-- Constituent numbers of a fermion, as an integer vector over the species in use. -/
def cnt (w : World) (f : Fermion) : {p // p ∈ constituentsUsed w} → ℤ :=
  fun p => (Multiset.count p.1 (w.content f) : ℤ)

theorem exists_relation (w : World)
    (h : (constituentsUsed w).card < Fintype.card Fermion) :
    ∃ g : Fermion → ℤ, (∃ i, g i ≠ 0) ∧
      ∀ p : Fin w.nBasic,
        ∑ f : Fermion, g f * (Multiset.count p (w.content f) : ℤ) = 0 := by
  have hnot : ¬ LinearIndependent ℤ (cnt w) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 : Module.finrank ℤ ({p // p ∈ constituentsUsed w} → ℤ)
        = (constituentsUsed w).card := by
      first
        | rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        | simp
    rw [h2] at h1
    exact absurd h1 (not_le.2 h)
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  refine ⟨g, ⟨i, hi⟩, ?_⟩
  intro p
  by_cases hp : p ∈ constituentsUsed w
  · have h3 := congrFun hg ⟨p, hp⟩
    first
      | (simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
         exact h3)
      | simpa [cnt, Finset.sum_apply] using h3
  · have h0 : ∀ f, Multiset.count p (w.content f) = 0 := by
      intro f
      apply Multiset.count_eq_zero.2
      intro hm
      apply hp
      unfold constituentsUsed
      exact Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, Multiset.mem_toFinset.2 hm⟩
    apply Finset.sum_eq_zero
    intro f _
    rw [h0 f]
    simp

/-- Separating an integer relation into its positive and negative parts. -/
theorem balance (g : Fermion → ℤ) (c : Fermion → ℕ)
    (h : ∑ f : Fermion, g f * (c f : ℤ) = 0) :
    ∑ f : Fermion, (g f).toNat * c f = ∑ f : Fermion, (-g f).toNat * c f := by
  have h1 : ∑ f : Fermion, ((g f).toNat : ℤ) * (c f : ℤ)
      - ∑ f : Fermion, ((-g f).toNat : ℤ) * (c f : ℤ)
      = ∑ f : Fermion, g f * (c f : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    have h3 : ((g f).toNat : ℤ) - ((-g f).toNat : ℤ) = g f := by omega
    rw [← sub_mul, h3]
  have h4 : ((∑ f : Fermion, (g f).toNat * c f : ℕ) : ℤ)
      = ((∑ f : Fermion, (-g f).toNat * c f : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_mul]
    linarith
  exact Nat.cast_injective (R := ℤ) h4

theorem exists_reshuffle (w : World)
    (h : (constituentsUsed w).card < Fintype.card Fermion) :
    ∃ A B : Multiset Fermion, A ≠ 0 ∧ B ≠ 0 ∧ (∀ f ∈ A, f ∉ B) ∧
      insides w A = insides w B := by
  obtain ⟨g, ⟨i, hi⟩, hg⟩ := exists_relation w h
  have heq : insides w (pile (fun f => (g f).toNat))
      = insides w (pile (fun f => (-g f).toNat)) := by
    ext p
    rw [count_insides_pile, count_insides_pile]
    exact balance g (fun f => Multiset.count p (w.content f)) (hg p)
  have hdis : ∀ f ∈ pile (fun f => (g f).toNat), f ∉ pile (fun f => (-g f).toNat) := by
    intro f hA hB
    have hA' : (g f).toNat ≠ 0 := (mem_pile _ f).1 hA
    have hB' : (-g f).toNat ≠ 0 := (mem_pile _ f).1 hB
    omega
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have hB : pile (fun f => (-g f).toNat) ≠ 0 := by
      intro h0
      have hn : (-g i).toNat ≠ 0 := by omega
      have hm : i ∈ pile (fun f => (-g f).toNat) := (mem_pile _ i).2 hn
      rw [h0] at hm
      simp at hm
    have hA : pile (fun f => (g f).toNat) ≠ 0 := by
      intro h0
      apply insides_ne w hB
      rw [← heq, h0, insides_zero]
    exact ⟨_, _, hA, hB, hdis, heq⟩
  · have hA : pile (fun f => (g f).toNat) ≠ 0 := by
      intro h0
      have hn : (g i).toNat ≠ 0 := by omega
      have hm : i ∈ pile (fun f => (g f).toNat) := (mem_pile _ i).2 hn
      rw [h0] at hm
      simp at hm
    have hB : pile (fun f => (-g f).toNat) ≠ 0 := by
      intro h0
      apply insides_ne w hA
      rw [heq, h0, insides_zero]
    exact ⟨_, _, hA, hB, hdis, heq⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨hcomp, hfew⟩ := hw
  have hrad : ∀ f, 0 < w.radius f := by
    intro f
    refine lt_of_le_of_ne (w.radius_nonneg f) ?_
    intro h0
    have h1 := (w.pointlike_iff f).1 h0.symm
    have h2 := hcomp f
    omega
  obtain ⟨A, B, hA, hB, hdis, heq⟩ := exists_reshuffle w hfew
  have hch : totalCharge A = totalCharge B := by
    rw [← charge_insides w A, ← charge_insides w B, heq]
  rcases le_total (totalMass w B) (totalMass w A) with hm | hm
  · exact ⟨A, B, hA, hB, hdis, heq, hch, hm, fun f _ => hrad f⟩
  · exact ⟨B, A, hB, hA, fun f hfB hfA => hdis f hfA hfB, heq.symm, hch.symm, hm,
      fun f _ => hrad f⟩

theorem elementary_inj (f g : Fermion) (p : Fin (3 * 4))
    (hf : p ∈ elementaryWorld.content f) (hg : p ∈ elementaryWorld.content g) :
    f = g := by
  have hf0 : p ∈ ({finProdFinEquiv f} : Multiset (Fin (3 * 4))) := hf
  have hg0 : p ∈ ({finProdFinEquiv g} : Multiset (Fin (3 * 4))) := hg
  have hf1 := Multiset.mem_singleton.1 hf0
  have hg1 := Multiset.mem_singleton.1 hg0
  exact finProdFinEquiv.injective (hf1.symm.trans hg1)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨A, B, hA, _, hd, hi, _⟩
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hA
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (elementaryWorld.content_ne f)
  have h1 := (mem_insides elementaryWorld A p).2 ⟨f, hf, hp⟩
  rw [hi] at h1
  obtain ⟨g, hg, hpg⟩ := (mem_insides elementaryWorld B p).1 h1
  have hfg : f = g := elementary_inj f g p hp hpg
  apply hd f hf
  rw [hfg]
  exact hg
