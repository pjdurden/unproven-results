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
/-- A closed ring of `n ≥ 2` different fermions `f 0, ..., f (n-1)` and `n` different basic
species `p 0, ..., p (n-1)`: species `p i` is a constituent of `f i` and also of the next
fermion around the ring (the index after `n-1` is `0`). -/
def IsRing (w : World) (n : ℕ) (f : ℕ → Fermion) (p : ℕ → Fin w.nBasic) : Prop :=
  2 ≤ n ∧
  (∀ i j, i < n → j < n → f i = f j → i = j) ∧
  (∀ i j, i < n → j < n → p i = p j → i = j) ∧
  (∀ i, i < n → p i ∈ w.content (f i) ∧ p i ∈ w.content (f ((i + 1) % n)))

/-- Whichever fermion `x` is removed, among the others either some fermion contains two
identical constituents, or there is a closed ring of different fermions in which neighbours
share constituents of pairwise different species. -/
def Result (w : World) : Prop :=
  ∀ x : Fermion,
    (∃ f : Fermion, f ≠ x ∧ ∃ p : Fin w.nBasic, 2 ≤ Multiset.count p (w.content f)) ∨
    (∃ (n : ℕ) (f : ℕ → Fermion) (p : ℕ → Fin w.nBasic),
      IsRing w n f p ∧ ∀ i, i < n → f i ≠ x)

-- @@ Proof
/-- If `g` never repeats at a distance smaller than `d`, it is injective on windows of
length `d`. -/
theorem inj_window {α : Type} (g : ℕ → α) (d : ℕ)
    (hg : ∀ e, 0 < e → e < d → ∀ j, g j ≠ g (j + e))
    (s a b : ℕ) (ha : a < d) (hb : b < d) (h : g (s + a) = g (s + b)) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exfalso
    apply hg (b - a) (by omega) (by omega) (s + a)
    rw [show s + a + (b - a) = s + b by omega]
    exact h
  · exact hab
  · exfalso
    apply hg (a - b) (by omega) (by omega) (s + b)
    rw [show s + b + (a - b) = s + a by omega]
    exact h.symm

/-- An endless walk that never turns straight back contains a closed ring. -/
theorem ring_of_walk (w : World) (f : ℕ → Fermion) (p : ℕ → Fin w.nBasic)
    (h1 : ∀ i, p i ∈ w.content (f i))
    (h2 : ∀ i, p i ∈ w.content (f (i + 1)))
    (hf : ∀ i, f (i + 1) ≠ f i)
    (hp : ∀ i, p (i + 1) ≠ p i) :
    ∃ n s : ℕ, IsRing w n (fun k => f (s + k)) (fun k => p (s + k)) := by
  classical
  have hex : ∃ d, 0 < d ∧ ∃ i, f i = f (i + d) ∨ p i = p (i + d) := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · refine ⟨b - a, by omega, a, Or.inl ?_⟩
      rw [show a + (b - a) = b by omega]
      exact he
    · refine ⟨a - b, by omega, b, Or.inl ?_⟩
      rw [show b + (a - b) = a by omega]
      exact he.symm
  have hleast : ∃ d, 0 < d ∧ (∃ i, f i = f (i + d) ∨ p i = p (i + d)) ∧
      ∀ e, 0 < e → e < d → ∀ j, f j ≠ f (j + e) ∧ p j ≠ p (j + e) := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
    intro e he hlt j
    have hn := Nat.find_min hex hlt
    constructor
    · intro h
      exact hn ⟨he, j, Or.inl h⟩
    · intro h
      exact hn ⟨he, j, Or.inr h⟩
  obtain ⟨d, hd0, ⟨i, hi⟩, hmin⟩ := hleast
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hi
    rcases hi with h | h
    · exact hf i h.symm
    · exact hp i h.symm
  have close : ∀ s, p (s + (d - 1)) ∈ w.content (f s) →
      IsRing w d (fun k => f (s + k)) (fun k => p (s + k)) := by
    intro s hs
    refine ⟨hd2, ?_, ?_, ?_⟩
    · intro a b ha hb h
      exact inj_window f d (fun e h0 h3 j => (hmin e h0 h3 j).1) s a b ha hb h
    · intro a b ha hb h
      exact inj_window p d (fun e h0 h3 j => (hmin e h0 h3 j).2) s a b ha hb h
    · intro k hk
      refine ⟨h1 (s + k), ?_⟩
      show p (s + k) ∈ w.content (f (s + (k + 1) % d))
      by_cases hkd : k + 1 < d
      · rw [Nat.mod_eq_of_lt hkd]
        exact h2 (s + k)
      · have hk' : k = d - 1 := by omega
        have hz : (k + 1) % d = 0 := by
          rw [show k + 1 = d by omega]
          exact Nat.mod_self d
        rw [hz, Nat.add_zero, hk']
        exact hs
  rcases hi with h | h
  · refine ⟨d, i, close i ?_⟩
    have h3 := h2 (i + (d - 1))
    rw [show i + (d - 1) + 1 = i + d by omega, ← h] at h3
    exact h3
  · refine ⟨d, i + 1, close (i + 1) ?_⟩
    rw [show i + 1 + (d - 1) = i + d by omega, ← h]
    exact h2 i

/-- A composite without repeated constituents has a constituent different from `p`. -/
theorem exists_other {α : Type} [DecidableEq α] (m : Multiset α) (hnd : m.Nodup)
    (h2 : 2 ≤ Multiset.card m) (p : α) : ∃ q ∈ m, q ≠ p := by
  by_contra hcon
  have hall : ∀ q ∈ m, q = p := by
    intro q hq
    by_contra hne
    exact hcon ⟨q, hq, hne⟩
  have hsub : m.toFinset ⊆ {p} := fun q hq =>
    Finset.mem_singleton.2 (hall q (Multiset.mem_toFinset.1 hq))
  have h := Finset.card_le_card hsub
  rw [Multiset.toFinset_card_of_nodup hnd, Finset.card_singleton] at h
  omega

/-- Species occurring in the members of `S`. -/
def speciesIn (w : World) (S : Finset Fermion) : Finset (Fin w.nBasic) :=
  S.biUnion (fun f => (w.content f).toFinset)

theorem mem_speciesIn (w : World) (S : Finset Fermion) (q : Fin w.nBasic) :
    q ∈ speciesIn w S ↔ ∃ g ∈ S, q ∈ w.content g := by
  simp [speciesIn]

/-- Pruning: a nonempty set of fermions avoiding `x` in which every constituent of every
member also occurs in another member. -/
theorem exists_core (w : World) (x : Fermion)
    (hc : ∀ f, 2 ≤ Multiset.card (w.content f))
    (hu : (constituentsUsed w).card < Fintype.card Fermion)
    (hnd : ∀ f, f ≠ x → (w.content f).Nodup) :
    ∃ S : Finset Fermion, S.Nonempty ∧ x ∉ S ∧
      ∀ f ∈ S, ∀ p ∈ w.content f, ∃ g ∈ S, g ≠ f ∧ p ∈ w.content g := by
  have key : ∀ n : ℕ, ∀ S : Finset Fermion, S.card = n → S.Nonempty → x ∉ S →
      (speciesIn w S).card ≤ S.card →
      ∃ S : Finset Fermion, S.Nonempty ∧ x ∉ S ∧
        ∀ f ∈ S, ∀ p ∈ w.content f, ∃ g ∈ S, g ≠ f ∧ p ∈ w.content g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hn hS hx hle
      by_cases h : ∀ f ∈ S, ∀ p ∈ w.content f, ∃ g ∈ S, g ≠ f ∧ p ∈ w.content g
      · exact ⟨S, hS, hx, h⟩
      · obtain ⟨f, hfS, p, hpf, hno⟩ : ∃ f ∈ S, ∃ p ∈ w.content f,
            ∀ g ∈ S, g ≠ f → p ∉ w.content g := by
          by_contra hcon
          apply h
          intro f hf p hp
          by_contra hg
          exact hcon ⟨f, hf, p, hp, fun g hgS hgf hpg => hg ⟨g, hgS, hgf, hpg⟩⟩
        have hfx : f ≠ x := by
          intro hfx
          rw [hfx] at hfS
          exact hx hfS
        have hsub : speciesIn w (S.erase f) ⊆ (speciesIn w S).erase p := by
          intro q hq
          obtain ⟨g, hg, hqg⟩ := (mem_speciesIn w _ q).1 hq
          have hg' := Finset.mem_erase.1 hg
          refine Finset.mem_erase.2 ⟨?_, (mem_speciesIn w S q).2 ⟨g, hg'.2, hqg⟩⟩
          intro hqp
          rw [hqp] at hqg
          exact hno g hg'.2 hg'.1 hqg
        have hpS : p ∈ speciesIn w S := (mem_speciesIn w S p).2 ⟨f, hfS, hpf⟩
        have hcard1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hpS] at hcard1
        have hcard2 := Finset.card_erase_of_mem hfS
        have hpos : 0 < S.card := Finset.card_pos.2 hS
        have hle' : (speciesIn w (S.erase f)).card ≤ (S.erase f).card := by omega
        have hne : (S.erase f).Nonempty := by
          apply Finset.card_pos.1
          have hsub2 : (w.content f).toFinset ⊆ speciesIn w S := fun q hq =>
            (mem_speciesIn w S q).2 ⟨f, hfS, Multiset.mem_toFinset.1 hq⟩
          have h2 := Finset.card_le_card hsub2
          rw [Multiset.toFinset_card_of_nodup (hnd f hfx)] at h2
          have h4 := hc f
          omega
        exact ih (S.erase f).card (by omega) (S.erase f) rfl hne
          (fun hxe => hx (Finset.mem_of_mem_erase hxe)) hle'
  have hcu : (Finset.univ.erase x : Finset Fermion).card = Fintype.card Fermion - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have h12 : Fintype.card Fermion = 12 := by
    show Fintype.card (Fin 3 × Fin 4) = 12
    simp
  have hsub : speciesIn w (Finset.univ.erase x) ⊆ constituentsUsed w := by
    intro q hq
    obtain ⟨g, _, hqg⟩ := (mem_speciesIn w _ q).1 hq
    unfold constituentsUsed
    exact Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g, Multiset.mem_toFinset.2 hqg⟩
  have hcs := Finset.card_le_card hsub
  have hne : (Finset.univ.erase x : Finset Fermion).Nonempty :=
    Finset.card_pos.1 (by omega)
  exact key _ (Finset.univ.erase x) rfl hne (Finset.notMem_erase x _) (by omega)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  have hc := hH.1
  have hu := hH.2
  intro x
  by_cases hdup : ∃ f : Fermion, f ≠ x ∧
      ∃ p : Fin w.nBasic, 2 ≤ Multiset.count p (w.content f)
  · exact Or.inl hdup
  · right
    have hnd : ∀ f, f ≠ x → (w.content f).Nodup := by
      intro f hf
      rw [Multiset.nodup_iff_count_le_one]
      intro p
      by_contra h
      exact hdup ⟨f, hf, p, by omega⟩
    obtain ⟨S, hSne, hxS, hS⟩ := exists_core w x hc hu hnd
    have step : ∀ a : {a : Fermion × Fin w.nBasic // a.1 ∈ S ∧ a.2 ∈ w.content a.1},
        ∃ b : {a : Fermion × Fin w.nBasic // a.1 ∈ S ∧ a.2 ∈ w.content a.1},
          b.1.1 ≠ a.1.1 ∧ a.1.2 ∈ w.content b.1.1 ∧ b.1.2 ≠ a.1.2 := by
      rintro ⟨⟨f, p⟩, hf, hp⟩
      obtain ⟨g, hg, hgf, hpg⟩ := hS f hf p hp
      have hgx : g ≠ x := by
        intro hgx
        rw [hgx] at hg
        exact hxS hg
      obtain ⟨q, hq, hqp⟩ := exists_other (w.content g) (hnd g hgx) (hc g) p
      exact ⟨⟨(g, q), hg, hq⟩, hgf, hpg, hqp⟩
    choose next hnext using step
    obtain ⟨f0, hf0⟩ := hSne
    obtain ⟨p0, hp0⟩ := Multiset.exists_mem_of_ne_zero (w.content_ne f0)
    obtain ⟨st, hst⟩ :
        ∃ st : ℕ → {a : Fermion × Fin w.nBasic // a.1 ∈ S ∧ a.2 ∈ w.content a.1},
          ∀ n, st (n + 1) = next (st n) :=
      ⟨fun n => next^[n] ⟨(f0, p0), hf0, hp0⟩,
        fun n => Function.iterate_succ_apply' next n _⟩
    have w1 : ∀ i, (st i).1.2 ∈ w.content (st i).1.1 := fun i => (st i).2.2
    have w2 : ∀ i, (st i).1.2 ∈ w.content (st (i + 1)).1.1 := by
      intro i
      have h := (hnext (st i)).2.1
      rw [← hst i] at h
      exact h
    have w3 : ∀ i, (st (i + 1)).1.1 ≠ (st i).1.1 := by
      intro i
      have h := (hnext (st i)).1
      rw [← hst i] at h
      exact h
    have w4 : ∀ i, (st (i + 1)).1.2 ≠ (st i).1.2 := by
      intro i
      have h := (hnext (st i)).2.2
      rw [← hst i] at h
      exact h
    obtain ⟨n, s, hring⟩ :=
      ring_of_walk w (fun i => (st i).1.1) (fun i => (st i).1.2) w1 w2 w3 w4
    refine ⟨n, _, _, hring, ?_⟩
    intro i _ hi
    have hi' : (st (s + i)).1.1 = x := hi
    have hm : (st (s + i)).1.1 ∈ S := (st (s + i)).2.1
    rw [hi'] at hm
    exact hxS hm

/-- If every quark and lepton is a single basic field, the result fails, however many or few
basic fields there are. -/
theorem pointlike_no_result (w : World)
    (h : ∀ f, Multiset.card (w.content f) = 1) : ¬ Result w := by
  intro hR
  rcases hR (0, 0) with ⟨f, _, p, hp⟩ | ⟨n, f, p, hring, _⟩
  · have h1 := Multiset.count_le_card p (w.content f)
    have h2 := h f
    omega
  · obtain ⟨hn, _, hpinj, hmem⟩ := hring
    have h0 := (hmem 0 (by omega)).2
    have h1 := (hmem 1 (by omega)).1
    have e : (0 + 1) % n = 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e] at h0
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (h (f 1))
    rw [ha, Multiset.mem_singleton] at h0 h1
    have h01 := hpinj 0 1 (by omega) (by omega) (h0.trans h1.symm)
    omega

/-- Four pointlike basic fields, each shared by all three generations. -/
def sharedWorld : World where
  nBasic := 4
  basicCharge := smCharge
  content f := {f.2}
  content_ne _ := by simp
  charge_add _ := by simp
  mass _ := 0
  mass_nonneg _ := le_rfl
  radius _ := 0
  radius_nonneg _ := le_rfl
  pointlike_iff _ := by simp

/-- Using fewer species is not enough: without compositeness the result can fail. -/
theorem needs_composite : ∃ w : World,
    (constituentsUsed w).card < Fintype.card Fermion ∧ ¬ Result w := by
  refine ⟨sharedWorld, ?_, ?_⟩
  · refine lt_of_le_of_lt (Finset.card_le_univ _) ?_
    show 4 < Fintype.card (Fin 3 × Fin 4)
    simp
  · apply pointlike_no_result
    intro f
    show Multiset.card ({f.2} : Multiset (Fin 4)) = 1
    exact Multiset.card_singleton _

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, _, hw⟩ := needs_composite
  exact ⟨w, hw⟩

/-- Labels for 24 private species, two for each fermion. -/
def privEquiv : Fermion × Fin 2 ≃ Fin 24 :=
  Fintype.equivFinOfCardEq (by
    show Fintype.card ((Fin 3 × Fin 4) × Fin 2) = 24
    simp)

def privContent (f : Fermion) : Multiset (Fin 24) :=
  {privEquiv (f, 0), privEquiv (f, 1)}

theorem priv_key (f : Fermion) (p : Fin 24) (hp : p ∈ privContent f) :
    (privEquiv.symm p).1 = f := by
  unfold privContent at hp
  rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
  rcases hp with h | h
  · rw [h, Equiv.symm_apply_apply]
  · rw [h, Equiv.symm_apply_apply]

theorem priv_nodup (f : Fermion) : (privContent f).Nodup := by
  simp [privContent]

/-- Every fermion is composite, but made of its own two private species. -/
def privateWorld : World where
  nBasic := 24
  basicCharge b := if (privEquiv.symm b).2 = 0 then smCharge (privEquiv.symm b).1.2 else 0
  content f := privContent f
  content_ne _ := by simp [privContent]
  charge_add _ := by simp [privContent]
  mass _ := 0
  mass_nonneg _ := le_rfl
  radius _ := 1
  radius_nonneg _ := zero_le_one
  pointlike_iff _ := by simp [privContent]

/-- Compositeness is not enough: without "fewer species" the result can fail. -/
theorem needs_fewer : ∃ w : World,
    (∀ f, 2 ≤ Multiset.card (w.content f)) ∧ ¬ Result w := by
  refine ⟨privateWorld, ?_, ?_⟩
  · intro f
    show 2 ≤ Multiset.card (privContent f)
    simp [privContent]
  · intro hR
    rcases hR (0, 0) with ⟨f, _, p, hp⟩ | ⟨n, f, p, hring, _⟩
    · have h21 : 2 ≤ 1 :=
        le_trans hp (Multiset.nodup_iff_count_le_one.1 (priv_nodup f) p)
      omega
    · obtain ⟨hn, hfinj, _, hmem⟩ := hring
      have h0 := (hmem 0 (by omega)).1
      have h1 := (hmem 0 (by omega)).2
      have e : (0 + 1) % n = 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e] at h1
      have e0 := priv_key (f 0) (p 0) h0
      have e1 := priv_key (f 1) (p 0) h1
      have h01 := hfinj 0 1 (by omega) (by omega) (e0.symm.trans e1)
      omega
