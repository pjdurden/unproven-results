-- @@ Hyp
/-- Physical space; units with c = 1. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The electron/positron content of a universe in Minkowski spacetime, in a fixed inertial
frame. Particles are maximal pieces of world line between creation and annihilation, as an
ordinary observer would count them. They are labelled by natural numbers.
No relation between different particles (common mass, common charge magnitude, pairing at
vertices) is assumed. -/
structure World : Type where
  /-- labels of the particles that exist -/
  particles : Set ℕ
  nonempty : particles.Nonempty
  /-- electric charge: negative for electrons, positive for positrons -/
  charge : ℕ → ℝ
  charge_ne : ∀ p ∈ particles, charge p ≠ 0
  mass : ℕ → ℝ
  mass_pos : ∀ p ∈ particles, 0 < mass p
  /-- coordinate time of creation (`⊥` if it always existed) -/
  birth : ℕ → EReal
  /-- coordinate time of annihilation (`⊤` if it exists forever) -/
  death : ℕ → EReal
  birth_lt_death : ∀ p ∈ particles, birth p < death p
  /-- position at each time; meaningful between birth and death, endpoints included -/
  pos : ℕ → ℝ → Space3
  /-- trajectories are timelike (kinks from scattering are allowed) -/
  subluminal : ∀ p ∈ particles, ∀ s t : ℝ, s ≠ t →
    birth p ≤ (s : EReal) → (s : EReal) ≤ death p →
    birth p ≤ (t : EReal) → (t : EReal) ≤ death p →
    ‖pos p s - pos p t‖ < |s - t|
  /-- only finitely many particles visit any bounded region of spacetime -/
  locally_finite : ∀ R : ℝ,
    {p : ℕ | p ∈ particles ∧ ∃ t : ℝ, |t| ≤ R ∧ birth p ≤ (t : EReal) ∧
      (t : EReal) ≤ death p ∧ ‖pos p t‖ ≤ R}.Finite

/-- `p` and `q` end at the same spacetime event. -/
def MeetFuture (w : World) (p q : ℕ) : Prop :=
  ∃ t : ℝ, w.death p = (t : EReal) ∧ w.death q = (t : EReal) ∧ w.pos p t = w.pos q t

/-- `p` and `q` begin at the same spacetime event. -/
def MeetPast (w : World) (p q : ℕ) : Prop :=
  ∃ t : ℝ, w.birth p = (t : EReal) ∧ w.birth q = (t : EReal) ∧ w.pos p t = w.pos q t

/-- A particle whose world line runs through `p` next runs through `q`, reversing its direction
in time. Electrons are traversed forward in time, so the line leaves an electron at its
annihilation; positrons are traversed backward, so the line leaves a positron at its creation.
Being one and the same particle, it keeps its mass, and its apparent charge is reversed. -/
def Joined (w : World) (p q : ℕ) : Prop :=
  w.charge q = -w.charge p ∧ w.mass q = w.mass p ∧
    ((w.charge p < 0 ∧ MeetFuture w p q) ∨ (0 < w.charge p ∧ MeetPast w p q))

/-- One-electron universe: all electrons and positrons are the successive segments, each
traversed exactly once, of a single zigzagging world line. The line is either open (segments
indexed by an interval of integers) or closed (segments indexed cyclically). -/
def Hypothesis (w : World) : Prop :=
  (∃ (I : Set ℤ) (_ : I.OrdConnected) (e : I ≃ w.particles),
      ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1) ∨
  (∃ (n : ℕ) (_ : n ≠ 0) (e : ZMod n ≃ w.particles),
      ∀ i : ZMod n, Joined w (e i).1 (e (i + 1)).1)

/-- Finitely many eternal electrons at rest at distinct points. -/
def static (S : Set ℕ) (hne : S.Nonempty) (hfin : S.Finite) : World where
  particles := S
  nonempty := hne
  charge := fun _ => -1
  charge_ne := by intro p _; norm_num
  mass := fun _ => 1
  mass_pos := by intro p _; norm_num
  birth := fun _ => ⊥
  death := fun _ => ⊤
  birth_lt_death := fun _ _ => bot_lt_top
  pos := fun p _ => EuclideanSpace.single (0 : Fin 3) (p : ℝ)
  subluminal := by
    intro p _ s t hst _ _ _ _
    simp only [sub_self, norm_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr hst)
  locally_finite := fun _ => hfin.subset (fun _ hp => hp.1)

theorem static_not_joined (S : Set ℕ) (hne : S.Nonempty) (hfin : S.Finite) (p q : ℕ) :
    ¬ Joined (static S hne hfin) p q := by
  intro h
  have h1 : (-1 : ℝ) = -(-1) := h.1
  norm_num at h1

def oneElectron : World := static {0} ⟨0, by simp⟩ (Set.toFinite _)

def twoElectrons : World := static {0, 1} ⟨0, by simp⟩ (Set.toFinite _)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨oneElectron, Or.inl ?_⟩
  have h0 : (0 : ℕ) ∈ oneElectron.particles := by simp [oneElectron, static]
  have hu : ∀ n : ℕ, n ∈ oneElectron.particles → n = 0 := by
    intro n hn
    simpa [oneElectron, static] using hn
  have z0 : (0 : ℤ) ∈ ({0} : Set ℤ) := by simp
  have zu : ∀ n : ℤ, n ∈ ({0} : Set ℤ) → n = 0 := by
    intro n hn
    simpa using hn
  have hI : ({0} : Set ℤ).OrdConnected := Set.ordConnected_singleton
  let e : ({0} : Set ℤ) ≃ oneElectron.particles :=
    { toFun := fun _ => ⟨0, h0⟩
      invFun := fun _ => ⟨0, z0⟩
      left_inv := fun x => Subtype.ext (zu x.1 x.2).symm
      right_inv := fun x => Subtype.ext (hu x.1 x.2).symm }
  refine ⟨{0}, hI, e, ?_⟩
  intro i j hij
  exfalso
  have hi := zu i.1 i.2
  have hj := zu j.1 j.2
  omega

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨twoElectrons, ?_⟩
  have nj : ∀ p q : ℕ, ¬ Joined twoElectrons p q :=
    fun p q => static_not_joined _ _ _ p q
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have h1 : (1 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  rintro (⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩)
  · have key : ∀ i j : I, ¬ i.1 < j.1 := by
      intro i j hij
      have hm : i.1 + 1 ∈ I := hI.out i.2 j.2 ⟨by omega, by omega⟩
      exact nj _ _ (h i ⟨i.1 + 1, hm⟩ rfl)
    have hab : e.symm ⟨0, h0⟩ = e.symm ⟨1, h1⟩ :=
      Subtype.ext (le_antisymm (not_lt.mp (key _ _)) (not_lt.mp (key _ _)))
    have h2 := e.symm.injective hab
    have h01 : (0 : ℕ) = 1 := congrArg Subtype.val h2
    omega
  · exact nj _ _ (h 0)

-- @@ Stmt
/-- Electrons present at time `t`: created strictly before `t`, annihilated at `t` or later. -/
def electronsAt (w : World) (t : ℝ) : Set ℕ :=
  {p | p ∈ w.particles ∧ w.charge p < 0 ∧ w.birth p < (t : EReal) ∧ (t : EReal) ≤ w.death p}

/-- Positrons present at time `t`, with the same convention. -/
def positronsAt (w : World) (t : ℝ) : Set ℕ :=
  {p | p ∈ w.particles ∧ 0 < w.charge p ∧ w.birth p < (t : EReal) ∧ (t : EReal) ≤ w.death p}

/-- In a universe with finitely many particles, on every time slice the electron and
positron counts differ by at most one. -/
def Result (w : World) : Prop :=
  w.particles.Finite → ∀ t : ℝ,
    ((electronsAt w t).ncard : ℤ) ≤ (positronsAt w t).ncard + 1 ∧
    ((positronsAt w t).ncard : ℤ) ≤ (electronsAt w t).ncard + 1

-- @@ Proof
open Classical

def ind (t : ℝ) (x : EReal) : ℤ := if (t : EReal) ≤ x then 1 else 0

/-- indicator for the time at which the line enters segment `p` -/
def inT (w : World) (t : ℝ) (p : ℕ) : ℤ :=
  if w.charge p < 0 then ind t (w.birth p) else ind t (w.death p)

/-- indicator for the time at which the line leaves segment `p` -/
def outT (w : World) (t : ℝ) (p : ℕ) : ℤ :=
  if w.charge p < 0 then ind t (w.death p) else ind t (w.birth p)

theorem ind_bounds (t : ℝ) (x : EReal) : 0 ≤ ind t x ∧ ind t x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem inT_bounds (w : World) (t : ℝ) (p : ℕ) : 0 ≤ inT w t p ∧ inT w t p ≤ 1 := by
  unfold inT
  split_ifs <;> exact ind_bounds _ _

theorem outT_bounds (w : World) (t : ℝ) (p : ℕ) : 0 ≤ outT w t p ∧ outT w t p ≤ 1 := by
  unfold outT
  split_ifs <;> exact ind_bounds _ _

theorem mem_electronsAt (w : World) (t : ℝ) (p : ℕ) :
    p ∈ electronsAt w t ↔ p ∈ w.particles ∧ w.charge p < 0 ∧ w.birth p < (t : EReal) ∧
      (t : EReal) ≤ w.death p := Iff.rfl

theorem mem_positronsAt (w : World) (t : ℝ) (p : ℕ) :
    p ∈ positronsAt w t ↔ p ∈ w.particles ∧ 0 < w.charge p ∧ w.birth p < (t : EReal) ∧
      (t : EReal) ≤ w.death p := Iff.rfl

theorem joined_out_in (w : World) (t : ℝ) (p q : ℕ) (h : Joined w p q) :
    outT w t p = inT w t q := by
  unfold Joined MeetFuture MeetPast at h
  obtain ⟨hcq, -, (⟨hp, t0, hdp, hdq, -⟩ | ⟨hp, t0, hbp, hbq, -⟩)⟩ := h
  · have hq : ¬ w.charge q < 0 := by
      rw [hcq]
      exact not_lt.mpr (by linarith)
    simp [outT, inT, hp, hq, hdp, hdq]
  · have hq : w.charge q < 0 := by
      rw [hcq]
      linarith
    have hp' : ¬ w.charge p < 0 := not_lt.mpr hp.le
    simp [outT, inT, hp', hq, hbp, hbq]

theorem contrib (w : World) (t : ℝ) (p : ℕ) (hp : p ∈ w.particles) :
    outT w t p - inT w t p =
      (if p ∈ electronsAt w t then (1 : ℤ) else 0) -
        (if p ∈ positronsAt w t then (1 : ℤ) else 0) := by
  have hbd := w.birth_lt_death p hp
  have hne := w.charge_ne p hp
  by_cases hc : w.charge p < 0
  · have hc2 : ¬ 0 < w.charge p := not_lt.mpr hc.le
    by_cases h1 : (t : EReal) ≤ w.birth p
    · have h2 : (t : EReal) ≤ w.death p := h1.trans hbd.le
      have h3 : ¬ w.birth p < (t : EReal) := not_lt.mpr h1
      simp [outT, inT, ind, mem_electronsAt, mem_positronsAt, hc, hc2, h1, h2, h3, hp]
    · have h3 : w.birth p < (t : EReal) := not_le.mp h1
      by_cases h2 : (t : EReal) ≤ w.death p
      · simp [outT, inT, ind, mem_electronsAt, mem_positronsAt, hc, hc2, h1, h2, h3, hp]
      · simp [outT, inT, ind, mem_electronsAt, mem_positronsAt, hc, hc2, h1, h2, h3, hp]
  · have hc2 : 0 < w.charge p := lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne)
    by_cases h1 : (t : EReal) ≤ w.birth p
    · have h2 : (t : EReal) ≤ w.death p := h1.trans hbd.le
      have h3 : ¬ w.birth p < (t : EReal) := not_lt.mpr h1
      simp [outT, inT, ind, mem_electronsAt, mem_positronsAt, hc, hc2, h1, h2, h3, hp]
    · have h3 : w.birth p < (t : EReal) := not_le.mp h1
      by_cases h2 : (t : EReal) ≤ w.death p
      · simp [outT, inT, ind, mem_electronsAt, mem_positronsAt, hc, hc2, h1, h2, h3, hp]
      · simp [outT, inT, ind, mem_electronsAt, mem_positronsAt, hc, hc2, h1, h2, h3, hp]

theorem ncard_eq_sum (S : Set ℕ) (F : Finset ℕ) (hsub : S ⊆ ↑F) :
    (S.ncard : ℤ) = ∑ p ∈ F, (if p ∈ S then (1 : ℤ) else 0) := by
  have hS : S = ↑(F.filter (fun p => p ∈ S)) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
  have hc : S.ncard = (F.filter (fun p => p ∈ S)).card :=
    (congrArg Set.ncard hS).trans (Set.ncard_coe_finset _)
  rw [hc, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hp : p ∈ S <;> simp [hp]

theorem diff_eq (w : World) (t : ℝ) (F : Finset ℕ) (hF : ∀ p, p ∈ F ↔ p ∈ w.particles) :
    ((electronsAt w t).ncard : ℤ) - (positronsAt w t).ncard =
      ∑ p ∈ F, (outT w t p - inT w t p) := by
  have h1 : ∑ p ∈ F, (outT w t p - inT w t p) =
      ∑ p ∈ F, ((if p ∈ electronsAt w t then (1 : ℤ) else 0) -
        (if p ∈ positronsAt w t then (1 : ℤ) else 0)) :=
    Finset.sum_congr rfl (fun p hp => contrib w t p ((hF p).mp hp))
  have hE := ncard_eq_sum (electronsAt w t) F
    (fun p hp => (hF p).mpr ((mem_electronsAt w t p).mp hp).1)
  have hP := ncard_eq_sum (positronsAt w t) F
    (fun p hp => (hF p).mpr ((mem_positronsAt w t p).mp hp).1)
  rw [h1, Finset.sum_sub_distrib, hE, hP]

theorem tele (u v : ℕ → ℤ) (n : ℕ) :
    (∀ k < n, v k = u (k + 1)) →
      ∑ k ∈ Finset.range (n + 1), (v k - u k) = v n - u 0 := by
  induction n with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, ih (fun k hk => h k (by omega)), h m (by omega)]
    ring

def lineLabel (w : World) (I : Set ℤ) (e : I ≃ w.particles) (i : ℤ) : ℕ :=
  if h : i ∈ I then (e ⟨i, h⟩).1 else 0

theorem lineLabel_of_mem (w : World) (I : Set ℤ) (e : I ≃ w.particles) (i : ℤ) (h : i ∈ I) :
    lineLabel w I e i = (e ⟨i, h⟩).1 := by
  unfold lineLabel
  simp [h]

theorem lineSum (w : World) (t : ℝ) (hH : Hypothesis w) (hfin : w.particles.Finite) :
    ∃ F : Finset ℕ, (∀ p, p ∈ F ↔ p ∈ w.particles) ∧
      -1 ≤ ∑ p ∈ F, (outT w t p - inT w t p) ∧ ∑ p ∈ F, (outT w t p - inT w t p) ≤ 1 := by
  rcases hH with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · haveI : Finite w.particles := hfin.to_subtype
    haveI : Finite I := Finite.of_equiv _ e.symm
    have hIf : I.Finite := Set.toFinite I
    obtain ⟨p0, hp0⟩ := w.nonempty
    have hIne : I.Nonempty := ⟨(e.symm ⟨p0, hp0⟩).1, (e.symm ⟨p0, hp0⟩).2⟩
    have hbb : BddBelow I := hIf.bddBelow
    have hba : BddAbove I := hIf.bddAbove
    obtain ⟨a, ha, hlo⟩ : ∃ a ∈ I, ∀ i ∈ I, a ≤ i :=
      ⟨sInf I, Int.csInf_mem hIne hbb, fun i hi => csInf_le hbb hi⟩
    obtain ⟨b, hb, hhi⟩ : ∃ b ∈ I, ∀ i ∈ I, i ≤ b :=
      ⟨sSup I, Int.csSup_mem hIne hba, fun i hi => le_csSup hba hi⟩
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (hhi a ha))
    have hmem : ∀ k : ℕ, k ≤ n → a + (k : ℤ) ∈ I := fun k hk =>
      hI.out ha hb ⟨by omega, by omega⟩
    have hF : ∀ p, p ∈ (Finset.range (n + 1)).image (fun k : ℕ => lineLabel w I e (a + k)) ↔
        p ∈ w.particles := by
      intro p
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk' := Finset.mem_range.mp hk
        show lineLabel w I e (a + (k : ℤ)) ∈ w.particles
        rw [lineLabel_of_mem w I e _ (hmem k (by omega))]
        exact (e _).2
      · intro hp
        obtain ⟨i, hi⟩ : ∃ i : I, e i = ⟨p, hp⟩ := ⟨e.symm ⟨p, hp⟩, e.apply_symm_apply _⟩
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (hlo i.1 i.2))
        have hik : a + (k : ℤ) = i.1 := by omega
        refine ⟨k, Finset.mem_range.mpr ?_, ?_⟩
        · have := hhi i.1 i.2
          omega
        · show lineLabel w I e (a + (k : ℤ)) = p
          rw [hik, lineLabel_of_mem w I e _ i.2]
          exact congrArg Subtype.val hi
    have hinj : Set.InjOn (fun k : ℕ => lineLabel w I e (a + k)) ↑(Finset.range (n + 1)) := by
      intro k hk k' hk' heq
      have hk1 := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      have hk2 := Finset.mem_range.mp (Finset.mem_coe.mp hk')
      have heq' : lineLabel w I e (a + k) = lineLabel w I e (a + k') := heq
      rw [lineLabel_of_mem w I e _ (hmem k (by omega)),
        lineLabel_of_mem w I e _ (hmem k' (by omega))] at heq'
      have h3 : a + (k : ℤ) = a + k' :=
        congrArg Subtype.val (e.injective (Subtype.ext heq'))
      omega
    have hchain : ∀ k < n, outT w t (lineLabel w I e (a + (k : ℤ))) =
        inT w t (lineLabel w I e (a + ((k + 1 : ℕ) : ℤ))) := by
      intro k hk
      have h1 := hmem k (by omega)
      have h2 := hmem (k + 1) (by omega)
      have hj := h ⟨a + (k : ℤ), h1⟩ ⟨a + ((k + 1 : ℕ) : ℤ), h2⟩
        (by show a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1; omega)
      rw [lineLabel_of_mem w I e _ h1, lineLabel_of_mem w I e _ h2]
      exact joined_out_in w t _ _ hj
    refine ⟨(Finset.range (n + 1)).image (fun k : ℕ => lineLabel w I e (a + k)), hF, ?_⟩
    have ht := tele (fun k : ℕ => inT w t (lineLabel w I e (a + (k : ℤ))))
      (fun k : ℕ => outT w t (lineLabel w I e (a + (k : ℤ)))) n hchain
    have hsum : ∑ p ∈ (Finset.range (n + 1)).image (fun k : ℕ => lineLabel w I e (a + k)),
        (outT w t p - inT w t p) =
        outT w t (lineLabel w I e (a + (n : ℤ))) -
          inT w t (lineLabel w I e (a + ((0 : ℕ) : ℤ))) := by
      rw [Finset.sum_image hinj]
      exact ht
    rw [hsum]
    have b1 := outT_bounds w t (lineLabel w I e (a + (n : ℤ)))
    have b2 := inT_bounds w t (lineLabel w I e (a + ((0 : ℕ) : ℤ)))
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · haveI : NeZero n := ⟨hn⟩
    have hinj : Set.InjOn (fun i : ZMod n => (e i).1) ↑(Finset.univ : Finset (ZMod n)) :=
      fun i _ j _ hij => e.injective (Subtype.ext hij)
    refine ⟨Finset.univ.image (fun i : ZMod n => (e i).1), ?_, ?_⟩
    · intro p
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact (e i).2
      · intro hp
        exact ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _,
          congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩
    · have h1 : ∑ p ∈ Finset.univ.image (fun i : ZMod n => (e i).1),
            (outT w t p - inT w t p) =
          ∑ i : ZMod n, (inT w t (e (i + 1)).1 - inT w t (e i).1) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        show outT w t (e i).1 - inT w t (e i).1 = inT w t (e (i + 1)).1 - inT w t (e i).1
        rw [joined_out_in w t _ _ (h i)]
      have h3 : ∑ i : ZMod n, inT w t (e (i + 1)).1 = ∑ i : ZMod n, inT w t (e i).1 :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) (fun i => inT w t (e (i + 1)).1)
          (fun i => inT w t (e i).1) (fun i => rfl)
      rw [h1, Finset.sum_sub_distrib, h3, sub_self]
      exact ⟨by norm_num, by norm_num⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hfin t
  obtain ⟨F, hF, hlo, hhi⟩ := lineSum w t hH hfin
  have key := diff_eq w t F hF
  constructor <;> linarith

theorem twoElectrons_charge (p : ℕ) : twoElectrons.charge p = -1 := rfl

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, fun hR => ?_⟩
  have hE : electronsAt twoElectrons 0 = ({0, 1} : Set ℕ) := Set.ext (fun p =>
    ⟨fun hp => ((mem_electronsAt twoElectrons 0 p).mp hp).1,
     fun hp => (mem_electronsAt twoElectrons 0 p).mpr
       ⟨hp, by rw [twoElectrons_charge]; norm_num, EReal.bot_lt_coe 0,
        (le_top : ((0 : ℝ) : EReal) ≤ ⊤)⟩⟩)
  have hP : positronsAt twoElectrons 0 = (∅ : Set ℕ) := by
    ext p
    constructor
    · intro hp
      have h2 : (0 : ℝ) < twoElectrons.charge p := ((mem_positronsAt twoElectrons 0 p).mp hp).2.1
      rw [twoElectrons_charge] at h2
      norm_num at h2
    · intro hp
      exact ((Set.mem_empty_iff_false p).mp hp).elim
  have hfin : twoElectrons.particles.Finite := Set.toFinite ({0, 1} : Set ℕ)
  have h := (hR hfin 0).1
  rw [hE, hP, Set.ncard_pair (by norm_num : (0 : ℕ) ≠ 1), Set.ncard_empty] at h
  norm_num at h
