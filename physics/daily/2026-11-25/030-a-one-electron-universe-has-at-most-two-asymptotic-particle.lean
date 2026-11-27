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
/-- The particle comes from the infinite past. -/
def Incoming (w : World) (p : ℕ) : Prop := p ∈ w.particles ∧ w.birth p = ⊥

/-- The particle survives forever. -/
def Outgoing (w : World) (p : ℕ) : Prop := p ∈ w.particles ∧ w.death p = ⊤

/-- An end at infinity: `(p, false)` in the past, `(p, true)` in the future. -/
def IsLeg (w : World) (x : ℕ × Bool) : Prop :=
  (x.2 = false ∧ Incoming w x.1) ∨ (x.2 = true ∧ Outgoing w x.1)

/-- At most two legs; two legs force a finite history with definite parity. -/
def Result (w : World) : Prop :=
  (∀ x y z : ℕ × Bool, IsLeg w x → IsLeg w y → IsLeg w z → x = y ∨ y = z ∨ x = z) ∧
  (∀ p q : ℕ, Incoming w p → Outgoing w q →
    w.charge q = w.charge p ∧ w.mass q = w.mass p ∧ Finite w.particles ∧
      Odd (Nat.card w.particles) ∧ (p = q → Nat.card w.particles = 1)) ∧
  (∀ p q : ℕ, p ≠ q →
    ((Incoming w p ∧ Incoming w q) ∨ (Outgoing w p ∧ Outgoing w q)) →
    w.charge q = -w.charge p ∧ w.mass q = w.mass p ∧ Finite w.particles ∧
      Even (Nat.card w.particles))

-- @@ Proof
def Start (w : World) (p : ℕ) : Prop :=
  p ∈ w.particles ∧ ((w.charge p < 0 ∧ w.birth p = ⊥) ∨ (0 < w.charge p ∧ w.death p = ⊤))

def Stop (w : World) (p : ℕ) : Prop :=
  p ∈ w.particles ∧ ((w.charge p < 0 ∧ w.death p = ⊤) ∨ (0 < w.charge p ∧ w.birth p = ⊥))

theorem no_into {w : World} {p q : ℕ} (hq : Start w q) (hj : Joined w p q) : False := by
  obtain ⟨hc, _, hm⟩ := hj
  rcases hm with ⟨hs, t, _, ht, _⟩ | ⟨hs, t, _, ht, _⟩
  · rcases hq.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · rw [h2] at ht
      exact EReal.coe_ne_top t ht.symm
  · rcases hq.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [h2] at ht
      exact EReal.coe_ne_bot t ht.symm
    · linarith

theorem no_out {w : World} {p q : ℕ} (hp : Stop w p) (hj : Joined w p q) : False := by
  obtain ⟨_, _, hm⟩ := hj
  rcases hm with ⟨hs, t, ht, _, _⟩ | ⟨hs, t, ht, _, _⟩
  · rcases hp.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [h2] at ht
      exact EReal.coe_ne_top t ht.symm
    · linarith
  · rcases hp.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · rw [h2] at ht
      exact EReal.coe_ne_bot t ht.symm

theorem start_first {w : World} {I : Set ℤ} (hI : I.OrdConnected) (e : I ≃ w.particles)
    (h : ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1) {p : ℕ} (hp : Start w p) :
    ∃ a : I, (e a).1 = p ∧ ∀ i : I, a.1 ≤ i.1 := by
  obtain ⟨a, ha⟩ := e.surjective ⟨p, hp.1⟩
  have ha' : (e a).1 = p := congrArg Subtype.val ha
  refine ⟨a, ha', ?_⟩
  intro i
  by_contra hlt
  have hm : a.1 - 1 ∈ I := hI.out i.2 a.2 ⟨by omega, by omega⟩
  have hj := h ⟨a.1 - 1, hm⟩ a (by show a.1 = a.1 - 1 + 1; omega)
  rw [ha'] at hj
  exact no_into hp hj

theorem stop_last {w : World} {I : Set ℤ} (hI : I.OrdConnected) (e : I ≃ w.particles)
    (h : ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1) {p : ℕ} (hp : Stop w p) :
    ∃ b : I, (e b).1 = p ∧ ∀ i : I, i.1 ≤ b.1 := by
  obtain ⟨b, hb⟩ := e.surjective ⟨p, hp.1⟩
  have hb' : (e b).1 = p := congrArg Subtype.val hb
  refine ⟨b, hb', ?_⟩
  intro i
  by_contra hlt
  have hm : b.1 + 1 ∈ I := hI.out b.2 i.2 ⟨by omega, by omega⟩
  have hj := h b ⟨b.1 + 1, hm⟩ rfl
  rw [hb'] at hj
  exact no_out hp hj

theorem closed_no_start {w : World} {n : ℕ} (e : ZMod n ≃ w.particles)
    (h : ∀ i : ZMod n, Joined w (e i).1 (e (i + 1)).1) {p : ℕ} (hp : Start w p) : False := by
  obtain ⟨i, hi⟩ := e.surjective ⟨p, hp.1⟩
  have hi' : (e i).1 = p := congrArg Subtype.val hi
  have hj := h (i - 1)
  rw [sub_add_cancel, hi'] at hj
  exact no_into hp hj

theorem closed_no_stop {w : World} {n : ℕ} (e : ZMod n ≃ w.particles)
    (h : ∀ i : ZMod n, Joined w (e i).1 (e (i + 1)).1) {p : ℕ} (hp : Stop w p) : False := by
  obtain ⟨i, hi⟩ := e.surjective ⟨p, hp.1⟩
  have hi' : (e i).1 = p := congrArg Subtype.val hi
  have hj := h i
  rw [hi'] at hj
  exact no_out hp hj

theorem start_unique {w : World} (hw : Hypothesis w) {p q : ℕ}
    (hp : Start w p) (hq : Start w q) : p = q := by
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, _, e, h⟩
  · obtain ⟨a, ha, hamin⟩ := start_first hI e h hp
    obtain ⟨b, hb, hbmin⟩ := start_first hI e h hq
    have hab : a = b := Subtype.ext (le_antisymm (hamin b) (hbmin a))
    rw [← ha, ← hb, hab]
  · exact (closed_no_start e h hp).elim

theorem stop_unique {w : World} (hw : Hypothesis w) {p q : ℕ}
    (hp : Stop w p) (hq : Stop w q) : p = q := by
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, _, e, h⟩
  · obtain ⟨a, ha, hamax⟩ := stop_last hI e h hp
    obtain ⟨b, hb, hbmax⟩ := stop_last hI e h hq
    have hab : a = b := Subtype.ext (le_antisymm (hbmax a) (hamax b))
    rw [← ha, ← hb, hab]
  · exact (closed_no_stop e h hp).elim

theorem chain {w : World} {I : Set ℤ} (hI : I.OrdConnected) (e : I ≃ w.particles)
    (h : ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1) (k : ℕ) :
    ∀ i j : I, j.1 = i.1 + (k : ℤ) →
      w.charge (e j).1 = (-1) ^ k * w.charge (e i).1 ∧
        w.mass (e j).1 = w.mass (e i).1 := by
  induction k with
  | zero =>
    intro i j hij
    have hji : j = i := Subtype.ext (by simpa using hij)
    rw [hji]
    simp
  | succ k ih =>
    intro i j hij
    push_cast at hij
    have hm : i.1 + (k : ℤ) ∈ I := hI.out i.2 j.2 ⟨by omega, by omega⟩
    obtain ⟨c1, m1⟩ := ih i ⟨i.1 + (k : ℤ), hm⟩ rfl
    have hj := h ⟨i.1 + (k : ℤ), hm⟩ j (by show j.1 = i.1 + (k : ℤ) + 1; omega)
    refine ⟨?_, hj.2.1.trans m1⟩
    rw [hj.1, c1, pow_succ]
    ring

theorem core {w : World} (hw : Hypothesis w) {p q : ℕ} (hp : Start w p) (hq : Stop w q) :
    ∃ N : ℕ, Finite w.particles ∧ Nat.card w.particles = N + 1 ∧
      w.charge q = (-1) ^ N * w.charge p ∧ w.mass q = w.mass p ∧ (p = q → N = 0) := by
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, _, e, h⟩
  · obtain ⟨a, ha, hamin⟩ := start_first hI e h hp
    obtain ⟨b, hb, hbmax⟩ := stop_last hI e h hq
    have hab := hamin b
    obtain ⟨N, hN⟩ : ∃ N : ℕ, b.1 = a.1 + (N : ℤ) := ⟨(b.1 - a.1).toNat, by omega⟩
    let g : Fin (N + 1) ≃ I :=
      { toFun := fun k => ⟨a.1 + ((k.1 : ℕ) : ℤ),
          hI.out a.2 b.2 ⟨by omega, by have hk := k.2; omega⟩⟩
        invFun := fun i => ⟨(i.1 - a.1).toNat, by
          have h1 := hamin i
          have h2 := hbmax i
          omega⟩
        left_inv := fun k => Fin.ext (by
          show (a.1 + ((k.1 : ℕ) : ℤ) - a.1).toNat = k.1
          omega)
        right_inv := fun i => Subtype.ext (by
          have h1 := hamin i
          show a.1 + (((i.1 - a.1).toNat : ℕ) : ℤ) = i.1
          omega) }
    have hc := chain hI e h N a b hN
    rw [ha, hb] at hc
    refine ⟨N, Finite.of_equiv _ (g.trans e), ?_, hc.1, hc.2, ?_⟩
    · exact (Nat.card_congr (g.trans e)).symm.trans (by simp)
    · intro hpq
      have h1 : a = b := e.injective (Subtype.ext (ha.trans (hpq.trans hb.symm)))
      have h2 : a.1 = b.1 := congrArg Subtype.val h1
      omega
  · exact (closed_no_start e h hp).elim

theorem same_sign {w : World} (hw : Hypothesis w) {p q : ℕ} (hp : Start w p) (hq : Stop w q)
    (hs : 0 < w.charge p * w.charge q) :
    w.charge q = w.charge p ∧ w.mass q = w.mass p ∧ Finite w.particles ∧
      Odd (Nat.card w.particles) ∧ (p = q → Nat.card w.particles = 1) := by
  obtain ⟨N, hf, hcard, hc, hm, h0⟩ := core hw hp hq
  rcases Nat.even_or_odd N with hN | hN
  · rw [hN.neg_one_pow, one_mul] at hc
    refine ⟨hc, hm, hf, ?_, ?_⟩
    · rw [hcard]
      exact hN.add_one
    · intro hpq
      rw [hcard, h0 hpq]
  · exfalso
    rw [hN.neg_one_pow] at hc
    rw [hc] at hs
    nlinarith [mul_self_nonneg (w.charge p)]

theorem opp_sign {w : World} (hw : Hypothesis w) {p q : ℕ} (hp : Start w p) (hq : Stop w q)
    (hs : w.charge p * w.charge q < 0) :
    w.charge q = -w.charge p ∧ w.mass q = w.mass p ∧ Finite w.particles ∧
      Even (Nat.card w.particles) := by
  obtain ⟨N, hf, hcard, hc, hm, _⟩ := core hw hp hq
  rcases Nat.even_or_odd N with hN | hN
  · exfalso
    rw [hN.neg_one_pow, one_mul] at hc
    rw [hc] at hs
    nlinarith [mul_self_nonneg (w.charge p)]
  · rw [hN.neg_one_pow] at hc
    refine ⟨by linarith, hm, hf, ?_⟩
    rw [hcard]
    exact hN.add_one

theorem leg_type {w : World} {x : ℕ × Bool} (hx : IsLeg w x) :
    (Start w x.1 ∧ (x.2 = true ↔ 0 < w.charge x.1)) ∨
    (Stop w x.1 ∧ (x.2 = true ↔ w.charge x.1 < 0)) := by
  obtain ⟨p, b⟩ := x
  rcases hx with ⟨hb, hp, ht⟩ | ⟨hb, hp, ht⟩
  · change b = false at hb
    change p ∈ w.particles at hp
    change w.birth p = ⊥ at ht
    subst hb
    rcases lt_or_gt_of_ne (w.charge_ne p hp) with hc | hc
    · exact Or.inl ⟨⟨hp, Or.inl ⟨hc, ht⟩⟩, iff_of_false (by simp) (not_lt.mpr (le_of_lt hc))⟩
    · exact Or.inr ⟨⟨hp, Or.inr ⟨hc, ht⟩⟩, iff_of_false (by simp) (not_lt.mpr (le_of_lt hc))⟩
  · change b = true at hb
    change p ∈ w.particles at hp
    change w.death p = ⊤ at ht
    subst hb
    rcases lt_or_gt_of_ne (w.charge_ne p hp) with hc | hc
    · exact Or.inr ⟨⟨hp, Or.inl ⟨hc, ht⟩⟩, iff_of_true rfl hc⟩
    · exact Or.inl ⟨⟨hp, Or.inr ⟨hc, ht⟩⟩, iff_of_true rfl hc⟩

theorem start_leg_eq {w : World} (hw : Hypothesis w) {x y : ℕ × Bool}
    (hx : Start w x.1 ∧ (x.2 = true ↔ 0 < w.charge x.1))
    (hy : Start w y.1 ∧ (y.2 = true ↔ 0 < w.charge y.1)) : x = y := by
  have h1 : x.1 = y.1 := start_unique hw hx.1 hy.1
  have h2 := hx.2
  rw [h1] at h2
  exact Prod.ext h1 (Bool.eq_iff_iff.mpr (h2.trans hy.2.symm))

theorem stop_leg_eq {w : World} (hw : Hypothesis w) {x y : ℕ × Bool}
    (hx : Stop w x.1 ∧ (x.2 = true ↔ w.charge x.1 < 0))
    (hy : Stop w y.1 ∧ (y.2 = true ↔ w.charge y.1 < 0)) : x = y := by
  have h1 : x.1 = y.1 := stop_unique hw hx.1 hy.1
  have h2 := hx.2
  rw [h1] at h2
  exact Prod.ext h1 (Bool.eq_iff_iff.mpr (h2.trans hy.2.symm))

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx hy hz
    rcases leg_type hx with hx | hx <;> rcases leg_type hy with hy | hy <;>
      rcases leg_type hz with hz | hz
    · exact Or.inl (start_leg_eq hw hx hy)
    · exact Or.inl (start_leg_eq hw hx hy)
    · exact Or.inr (Or.inr (start_leg_eq hw hx hz))
    · exact Or.inr (Or.inl (stop_leg_eq hw hy hz))
    · exact Or.inr (Or.inl (start_leg_eq hw hy hz))
    · exact Or.inr (Or.inr (stop_leg_eq hw hx hz))
    · exact Or.inl (stop_leg_eq hw hx hy)
    · exact Or.inl (stop_leg_eq hw hx hy)
  · intro p q hp hq
    rcases lt_or_gt_of_ne (w.charge_ne p hp.1) with cp | cp <;>
      rcases lt_or_gt_of_ne (w.charge_ne q hq.1) with cq | cq
    · exact same_sign hw ⟨hp.1, Or.inl ⟨cp, hp.2⟩⟩ ⟨hq.1, Or.inl ⟨cq, hq.2⟩⟩
        (mul_pos_of_neg_of_neg cp cq)
    · exfalso
      have hpq : p = q :=
        start_unique hw ⟨hp.1, Or.inl ⟨cp, hp.2⟩⟩ ⟨hq.1, Or.inr ⟨cq, hq.2⟩⟩
      rw [hpq] at cp
      linarith
    · exfalso
      have hpq : p = q :=
        stop_unique hw ⟨hp.1, Or.inr ⟨cp, hp.2⟩⟩ ⟨hq.1, Or.inl ⟨cq, hq.2⟩⟩
      rw [hpq] at cp
      linarith
    · obtain ⟨h1, h2, h3, h4, h5⟩ := same_sign hw (p := q) (q := p)
        ⟨hq.1, Or.inr ⟨cq, hq.2⟩⟩ ⟨hp.1, Or.inr ⟨cp, hp.2⟩⟩ (mul_pos cq cp)
      exact ⟨h1.symm, h2.symm, h3, h4, fun hpq => h5 hpq.symm⟩
  · intro p q hne hio
    rcases hio with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases lt_or_gt_of_ne (w.charge_ne p hp.1) with cp | cp <;>
        rcases lt_or_gt_of_ne (w.charge_ne q hq.1) with cq | cq
      · exact (hne (start_unique hw ⟨hp.1, Or.inl ⟨cp, hp.2⟩⟩
          ⟨hq.1, Or.inl ⟨cq, hq.2⟩⟩)).elim
      · exact opp_sign hw ⟨hp.1, Or.inl ⟨cp, hp.2⟩⟩ ⟨hq.1, Or.inr ⟨cq, hq.2⟩⟩
          (mul_neg_of_neg_of_pos cp cq)
      · obtain ⟨h1, h2, h3, h4⟩ := opp_sign hw (p := q) (q := p)
          ⟨hq.1, Or.inl ⟨cq, hq.2⟩⟩ ⟨hp.1, Or.inr ⟨cp, hp.2⟩⟩
          (mul_neg_of_neg_of_pos cq cp)
        exact ⟨by linarith, h2.symm, h3, h4⟩
      · exact (hne (stop_unique hw ⟨hp.1, Or.inr ⟨cp, hp.2⟩⟩
          ⟨hq.1, Or.inr ⟨cq, hq.2⟩⟩)).elim
    · rcases lt_or_gt_of_ne (w.charge_ne p hp.1) with cp | cp <;>
        rcases lt_or_gt_of_ne (w.charge_ne q hq.1) with cq | cq
      · exact (hne (stop_unique hw ⟨hp.1, Or.inl ⟨cp, hp.2⟩⟩
          ⟨hq.1, Or.inl ⟨cq, hq.2⟩⟩)).elim
      · obtain ⟨h1, h2, h3, h4⟩ := opp_sign hw (p := q) (q := p)
          ⟨hq.1, Or.inr ⟨cq, hq.2⟩⟩ ⟨hp.1, Or.inl ⟨cp, hp.2⟩⟩
          (mul_neg_of_pos_of_neg cq cp)
        exact ⟨by linarith, h2.symm, h3, h4⟩
      · exact opp_sign hw ⟨hp.1, Or.inr ⟨cp, hp.2⟩⟩ ⟨hq.1, Or.inl ⟨cq, hq.2⟩⟩
          (mul_neg_of_pos_of_neg cp cq)
      · exact (hne (start_unique hw ⟨hp.1, Or.inr ⟨cp, hp.2⟩⟩
          ⟨hq.1, Or.inr ⟨cq, hq.2⟩⟩)).elim

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, ?_⟩
  intro hr
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have h1 : (1 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have hc := (hr.2.2 0 1 (by norm_num) (Or.inl ⟨⟨h0, rfl⟩, ⟨h1, rfl⟩⟩)).1
  have hc' : (-1 : ℝ) = -(-1) := hc
  norm_num at hc'
