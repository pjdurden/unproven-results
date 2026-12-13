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
/-- There is a nontrivial integer combination of quarks and leptons in which the net
number of every basic species vanishes (a reaction conserving every preon number), and
which therefore also conserves electric charge. -/
def Result (w : World) : Prop :=
  ∃ n : Fermion → ℤ, n ≠ 0 ∧
    (∀ b : Fin w.nBasic, ∑ f, n f * ((w.content f).count b : ℤ) = 0) ∧
    ∑ f, (n f : ℚ) * smCharge f.2 = 0

-- @@ Proof
lemma sum_map_eq_count {N : ℕ} (q : Fin N → ℚ) (m : Multiset (Fin N)) :
    (m.map q).sum = ∑ b, ((m.count b : ℕ) : ℚ) * q b := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have h : ∀ b, ((Multiset.count b (a ::ₘ s) : ℕ) : ℚ) * q b
        = ((Multiset.count b s : ℕ) : ℚ) * q b + (if b = a then q b else 0) := by
      intro b
      by_cases hb : b = a
      · rw [hb, Multiset.count_cons_self, if_pos rfl]
        push_cast
        ring
      · rw [Multiset.count_cons_of_ne hb, if_neg hb, add_zero]
    rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have hli : ¬ LinearIndependent ℤ
      (fun (f : Fermion) (b : ↥(constituentsUsed w)) =>
        ((w.content f).count (b : Fin w.nBasic) : ℤ)) := by
    intro h
    have h1 := h.fintype_card_le_finrank
    have h2 := hw.2
    simp at h1 h2
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  have hrel : ∀ b : Fin w.nBasic, ∑ f, g f * ((w.content f).count b : ℤ) = 0 := by
    intro b
    by_cases hb : b ∈ constituentsUsed w
    · have := congrFun hg ⟨b, hb⟩
      simpa using this
    · apply Finset.sum_eq_zero
      intro f _
      have hnot : b ∉ w.content f := by
        intro hm
        apply hb
        unfold constituentsUsed
        exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Multiset.mem_toFinset.mpr hm⟩
      rw [Multiset.count_eq_zero.mpr hnot]
      simp
  refine ⟨g, ?_, hrel, ?_⟩
  · intro h
    exact hi (congrFun h i)
  · calc ∑ f, (g f : ℚ) * smCharge f.2
        = ∑ f, (g f : ℚ) * ∑ b, (((w.content f).count b : ℕ) : ℚ) * w.basicCharge b := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [← w.charge_add f, sum_map_eq_count]
      _ = ∑ b, (∑ f, (g f : ℚ) * (((w.content f).count b : ℕ) : ℚ)) * w.basicCharge b := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun f _ => by ring))
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro b _
          have h0 := hrel b
          have h' : (∑ f, (g f : ℚ) * (((w.content f).count b : ℕ) : ℚ)) = 0 := by
            exact_mod_cast h0
          rw [h', zero_mul]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, ?_⟩
  rintro ⟨n, hn, hrel, -⟩
  apply hn
  funext f
  have := hrel (finProdFinEquiv f)
  rw [Finset.sum_eq_single f] at this
  · simp [elementaryWorld] at this
    rcases this with h2 | h2
    · simpa using h2
    · exfalso
      revert h2
      exact Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr (Multiset.mem_singleton_self _))
  · intro g _ hg
    have hne : finProdFinEquiv f ∉ ({finProdFinEquiv g} : Multiset (Fin (3 * 4))) := by
      simp [Ne.symm hg]
    show n g * ((Multiset.count (finProdFinEquiv f)
      ({finProdFinEquiv g} : Multiset (Fin (3 * 4))) : ℕ) : ℤ) = 0
    rw [Multiset.count_eq_zero.mpr hne]
    simp
  · intro h
    exact absurd (Finset.mem_univ f) h
