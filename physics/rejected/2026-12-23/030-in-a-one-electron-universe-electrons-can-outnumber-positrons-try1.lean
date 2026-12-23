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
def Result (w : World) : Prop :=
  ∀ A : Finset ℕ, (∀ p ∈ A, p ∈ w.particles ∧ w.charge p < 0) →
    ∃ B : Finset ℕ, (∀ q ∈ B, q ∈ w.particles ∧ 0 < w.charge q) ∧ A.card ≤ B.card + 1

-- @@ Proof
open Classical in
def idxO (w : World) {I : Set ℤ} (e : I ≃ w.particles) (p : ℕ) : ℤ :=
  if hp : p ∈ w.particles then (e.symm ⟨p, hp⟩).1 else 0

open Classical in
def segO (w : World) {I : Set ℤ} (e : I ≃ w.particles) (i : ℤ) : ℕ :=
  if hi : i ∈ I then (e ⟨i, hi⟩).1 else 0

open Classical in
def idxC (w : World) {n : ℕ} (e : ZMod n ≃ w.particles) (p : ℕ) : ZMod n :=
  if hp : p ∈ w.particles then e.symm ⟨p, hp⟩ else 0

theorem idxO_eq (w : World) {I : Set ℤ} (e : I ≃ w.particles) {p : ℕ}
    (hp : p ∈ w.particles) : idxO w e p = (e.symm ⟨p, hp⟩).1 := by
  unfold idxO
  rw [dif_pos hp]

theorem segO_eq (w : World) {I : Set ℤ} (e : I ≃ w.particles) {i : ℤ}
    (hi : i ∈ I) : segO w e i = (e ⟨i, hi⟩).1 := by
  unfold segO
  rw [dif_pos hi]

theorem idxC_eq (w : World) {n : ℕ} (e : ZMod n ≃ w.particles) {p : ℕ}
    (hp : p ∈ w.particles) : idxC w e p = e.symm ⟨p, hp⟩ := by
  unfold idxC
  rw [dif_pos hp]

theorem idxO_mem (w : World) {I : Set ℤ} (e : I ≃ w.particles) {p : ℕ}
    (hp : p ∈ w.particles) : idxO w e p ∈ I := by
  rw [idxO_eq w e hp]
  exact (e.symm ⟨p, hp⟩).2

theorem segO_mem (w : World) {I : Set ℤ} (e : I ≃ w.particles) {i : ℤ}
    (hi : i ∈ I) : segO w e i ∈ w.particles := by
  rw [segO_eq w e hi]
  exact (e ⟨i, hi⟩).2

theorem segO_idxO (w : World) {I : Set ℤ} (e : I ≃ w.particles) {p : ℕ}
    (hp : p ∈ w.particles) : segO w e (idxO w e p) = p := by
  have hm := idxO_mem w e hp
  rw [segO_eq w e hm]
  have hx : (⟨idxO w e p, hm⟩ : I) = e.symm ⟨p, hp⟩ := Subtype.ext (idxO_eq w e hp)
  rw [hx]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)

theorem idxO_segO (w : World) {I : Set ℤ} (e : I ≃ w.particles) {i : ℤ}
    (hi : i ∈ I) : idxO w e (segO w e i) = i := by
  have hm := segO_mem w e hi
  rw [idxO_eq w e hm]
  have hx : (⟨segO w e i, hm⟩ : w.particles) = e ⟨i, hi⟩ := Subtype.ext (segO_eq w e hi)
  rw [hx]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)

theorem segC_idxC (w : World) {n : ℕ} (e : ZMod n ≃ w.particles) {p : ℕ}
    (hp : p ∈ w.particles) : (e (idxC w e p)).1 = p := by
  rw [idxC_eq w e hp]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)

theorem joinedO (w : World) {I : Set ℤ} (e : I ≃ w.particles)
    (h : ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1) {i : ℤ}
    (hi : i ∈ I) (hi1 : i + 1 ∈ I) :
    Joined w (segO w e i) (segO w e (i + 1)) := by
  rw [segO_eq w e hi, segO_eq w e hi1]
  exact h ⟨i, hi⟩ ⟨i + 1, hi1⟩ rfl

theorem open_case (w : World) (I : Set ℤ) (hI : I.OrdConnected) (e : I ≃ w.particles)
    (h : ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1) : Result w := by
  classical
  intro A hA
  obtain ⟨A', hA'⟩ : ∃ A' : Finset ℕ, A' = A.filter (fun p => idxO w e p + 1 ∈ I) :=
    ⟨_, rfl⟩
  have hsub : A' ⊆ A := by
    rw [hA']
    exact Finset.filter_subset _ _
  refine ⟨A'.image (fun p => segO w e (idxO w e p + 1)), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [hA', Finset.mem_filter] at hp
    obtain ⟨hpA, hp1⟩ := hp
    obtain ⟨hpw, hpc⟩ := hA p hpA
    have hi := idxO_mem w e hpw
    have hj := joinedO w e h hi hp1
    rw [segO_idxO w e hpw] at hj
    refine ⟨segO_mem w e hp1, ?_⟩
    show 0 < w.charge (segO w e (idxO w e p + 1))
    rw [hj.1]
    linarith
  · have hinj : Set.InjOn (fun p => segO w e (idxO w e p + 1)) (A' : Set ℕ) := by
      intro p hp q hq hpq
      have hp' : p ∈ A.filter (fun p => idxO w e p + 1 ∈ I) := by
        rw [← hA']; exact Finset.mem_coe.mp hp
      have hq' : q ∈ A.filter (fun p => idxO w e p + 1 ∈ I) := by
        rw [← hA']; exact Finset.mem_coe.mp hq
      rw [Finset.mem_filter] at hp' hq'
      have hpw := (hA p hp'.1).1
      have hqw := (hA q hq'.1).1
      have h2 : idxO w e (segO w e (idxO w e p + 1)) =
          idxO w e (segO w e (idxO w e q + 1)) := congrArg (idxO w e) hpq
      rw [idxO_segO w e hp'.2, idxO_segO w e hq'.2] at h2
      have h3 : idxO w e p = idxO w e q := by omega
      calc p = segO w e (idxO w e p) := (segO_idxO w e hpw).symm
        _ = segO w e (idxO w e q) := by rw [h3]
        _ = q := segO_idxO w e hqw
    rw [Finset.card_image_of_injOn hinj]
    have hle : (A \ A').card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      rw [Finset.mem_sdiff] at hp hq
      have hpw := (hA p hp.1).1
      have hqw := (hA q hq.1).1
      have hpn : idxO w e p + 1 ∉ I := fun hm =>
        hp.2 (by rw [hA', Finset.mem_filter]; exact ⟨hp.1, hm⟩)
      have hqn : idxO w e q + 1 ∉ I := fun hm =>
        hq.2 (by rw [hA', Finset.mem_filter]; exact ⟨hq.1, hm⟩)
      have hpi := idxO_mem w e hpw
      have hqi := idxO_mem w e hqw
      have h3 : idxO w e p = idxO w e q := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hpn (hI.out hpi hqi ⟨by omega, by omega⟩)
        · exact hqn (hI.out hqi hpi ⟨by omega, by omega⟩)
      calc p = segO w e (idxO w e p) := (segO_idxO w e hpw).symm
        _ = segO w e (idxO w e q) := by rw [h3]
        _ = q := segO_idxO w e hqw
    have hcard : A.card ≤ (A \ A').card + A'.card := by
      first
      | exact Finset.card_le_card_sdiff_add_card
      | exact (Finset.card_sdiff_add_card_eq_card hsub).ge
      | exact (Finset.card_sdiff_add_card_eq_card hsub).symm.le
      | (have h1 := Finset.card_sdiff hsub
         have h2 := Finset.card_le_card hsub
         omega)
    omega

theorem closed_case (w : World) (n : ℕ) (e : ZMod n ≃ w.particles)
    (h : ∀ i : ZMod n, Joined w (e i).1 (e (i + 1)).1) : Result w := by
  classical
  intro A hA
  refine ⟨A.image (fun p => (e (idxC w e p + 1)).1), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨p, hpA, rfl⟩ := hq
    obtain ⟨hpw, hpc⟩ := hA p hpA
    have hj := h (idxC w e p)
    rw [segC_idxC w e hpw] at hj
    refine ⟨(e (idxC w e p + 1)).2, ?_⟩
    show 0 < w.charge (e (idxC w e p + 1)).1
    rw [hj.1]
    linarith
  · have hinj : Set.InjOn (fun p => (e (idxC w e p + 1)).1) (A : Set ℕ) := by
      intro p hp q hq hpq
      have hpw := (hA p (Finset.mem_coe.mp hp)).1
      have hqw := (hA q (Finset.mem_coe.mp hq)).1
      have h1 : e (idxC w e p + 1) = e (idxC w e q + 1) := Subtype.ext hpq
      have h2 : idxC w e p = idxC w e q := add_right_cancel (e.injective h1)
      calc p = (e (idxC w e p)).1 := (segC_idxC w e hpw).symm
        _ = (e (idxC w e q)).1 := by rw [h2]
        _ = q := segC_idxC w e hqw
    rw [Finset.card_image_of_injOn hinj]
    omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, _, e, h⟩
  · exact open_case w I hI e h
  · exact closed_case w n e h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, fun hR => ?_⟩
  obtain ⟨B, hB, hc⟩ := hR {0, 1} (by
    intro p hp
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [twoElectrons, static]
    · show (-1 : ℝ) < 0
      norm_num)
  rcases B.eq_empty_or_nonempty with hB0 | ⟨q, hq⟩
  · rw [hB0] at hc
    first
    | (simp at hc; done)
    | exact absurd hc (by decide)
    | (rw [Finset.card_pair (by norm_num)] at hc; simp at hc)
  · have h2 : (0 : ℝ) < -1 := (hB q hq).2
    norm_num at h2
