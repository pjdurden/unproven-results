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
/-- If the particle set is the finite set `s`, the net charge is bounded by the charge of any
single particle. -/
def Result (w : World) : Prop :=
  ∀ s : Finset ℕ, (↑s : Set ℕ) = w.particles →
    ∀ p ∈ w.particles, |∑ q ∈ s, w.charge q| ≤ |w.charge p|

-- @@ Proof
theorem alt_aux (d : ℕ → ℝ) (N : ℕ) (hd : ∀ k, k + 1 < N → d (k + 1) = -d k) :
    ∀ m, m < N → ((∑ k ∈ Finset.range m, d k = 0 ∧ d m = d 0) ∨
      (∑ k ∈ Finset.range m, d k = d 0 ∧ d m = -d 0)) := by
  intro m
  induction m with
  | zero => intro _; left; simp
  | succ m ih =>
    intro hm
    have hflip := hd m hm
    rw [Finset.sum_range_succ]
    rcases ih (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

theorem alt_sum (d : ℕ → ℝ) (N : ℕ) (hd : ∀ k, k + 1 < N → d (k + 1) = -d k) :
    |∑ k ∈ Finset.range N, d k| ≤ |d 0| := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ]
    rcases alt_aux d (m + 1) hd m (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : ∑ k ∈ Finset.range m, d k + d m = d 0 := by linarith
      exact le_of_eq (congrArg abs h3)
    · have h3 : ∑ k ∈ Finset.range m, d k + d m = 0 := by linarith
      rw [h3, abs_zero]
      exact abs_nonneg _

theorem closed_case (w : World) (s : Finset ℕ) (hs : (↑s : Set ℕ) = w.particles)
    (n : ℕ) (hn : n ≠ 0) (e : ZMod n ≃ w.particles)
    (h : ∀ i : ZMod n, Joined w (e i).1 (e (i + 1)).1) :
    ∑ q ∈ s, w.charge q = 0 := by
  haveI : NeZero n := ⟨hn⟩
  have hsum : ∑ q ∈ s, w.charge q = ∑ i : ZMod n, w.charge (e i).1 := by
    symm
    refine Finset.sum_bij (fun i _ => (e i).1) ?_ ?_ ?_ ?_
    · intro i _
      have : (e i).1 ∈ (↑s : Set ℕ) := by rw [hs]; exact (e i).2
      exact Finset.mem_coe.mp this
    · intro i _ j _ hij
      exact e.injective (Subtype.ext hij)
    · intro q hq
      have hq' : q ∈ w.particles := by rw [← hs]; exact Finset.mem_coe.mpr hq
      exact ⟨e.symm ⟨q, hq'⟩, Finset.mem_univ _, by simp⟩
    · intro i _
      rfl
  have hshift : ∑ i : ZMod n, w.charge (e (i + 1)).1 = ∑ i : ZMod n, w.charge (e i).1 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => w.charge (e i).1)
  have hneg : ∑ i : ZMod n, w.charge (e (i + 1)).1 = -∑ i : ZMod n, w.charge (e i).1 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).1)
  rw [hsum]
  linarith

open Classical in
def seqCharge (w : World) (I : Set ℤ) (e : I ≃ w.particles) (a : ℤ) (k : ℕ) : ℝ :=
  if hk : a + (k : ℤ) ∈ I then w.charge (e ⟨a + k, hk⟩).1 else 0

theorem open_case (w : World) (s : Finset ℕ) (hs : (↑s : Set ℕ) = w.particles)
    (I : Set ℤ) (hI : I.OrdConnected) (e : I ≃ w.particles)
    (h : ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1)
    (p : ℕ) (hp : p ∈ w.particles) :
    |∑ q ∈ s, w.charge q| ≤ |w.charge p| := by
  have hPf : w.particles.Finite := by rw [← hs]; exact s.finite_toSet
  haveI : Finite w.particles := hPf.to_subtype
  haveI : Finite I := Finite.of_equiv _ e.symm
  have hIf : I.Finite := Set.toFinite I
  have hIne : hIf.toFinset.Nonempty :=
    ⟨(e.symm ⟨p, hp⟩).1, hIf.mem_toFinset.mpr (e.symm ⟨p, hp⟩).2⟩
  obtain ⟨a, haI, hamin⟩ : ∃ a ∈ I, ∀ i ∈ I, a ≤ i :=
    ⟨hIf.toFinset.min' hIne, hIf.mem_toFinset.mp (hIf.toFinset.min'_mem hIne),
      fun i hi => hIf.toFinset.min'_le i (hIf.mem_toFinset.mpr hi)⟩
  obtain ⟨b, hbI, hbmax⟩ : ∃ b ∈ I, ∀ i ∈ I, i ≤ b :=
    ⟨hIf.toFinset.max' hIne, hIf.mem_toFinset.mp (hIf.toFinset.max'_mem hIne),
      fun i hi => hIf.toFinset.le_max' i (hIf.mem_toFinset.mpr hi)⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b - a = (m : ℤ) :=
    ⟨(b - a).toNat, (Int.toNat_of_nonneg (by have := hamin b hbI; omega)).symm⟩
  have mem : ∀ k : ℕ, (k : ℤ) ≤ b - a → a + (k : ℤ) ∈ I :=
    fun k hk => hI.out haI hbI ⟨by omega, by omega⟩
  have memR : ∀ k : ℕ, k ∈ Finset.range (m + 1) → a + (k : ℤ) ∈ I :=
    fun k hk => mem k (by have := Finset.mem_range.mp hk; omega)
  have hd : ∀ k, k + 1 < m + 1 → seqCharge w I e a (k + 1) = -seqCharge w I e a k := by
    intro k hk
    have h1 : a + (k : ℤ) ∈ I := mem k (by omega)
    have h2 : a + ((k + 1 : ℕ) : ℤ) ∈ I := mem (k + 1) (by omega)
    have hJ := (h ⟨a + (k : ℤ), h1⟩ ⟨a + ((k + 1 : ℕ) : ℤ), h2⟩
      (by show a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1; omega)).1
    unfold seqCharge
    rw [dif_pos h1, dif_pos h2]
    exact hJ
  have hidx : ∀ q (hq : q ∈ w.particles), ∃ k, ∃ hk : k ∈ Finset.range (m + 1),
      (e ⟨a + (k : ℤ), memR k hk⟩).1 = q := by
    intro q hq'
    obtain ⟨j, hj⟩ : ∃ j, j = e.symm ⟨q, hq'⟩ := ⟨_, rfl⟩
    have hj1 := hamin j.1 j.2
    have hj2 := hbmax j.1 j.2
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j.1 - a = (k : ℤ) :=
      ⟨(j.1 - a).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hkr : k ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
    refine ⟨k, hkr, ?_⟩
    have hsub : (⟨a + (k : ℤ), memR k hkr⟩ : I) = j :=
      Subtype.ext (by show a + (k : ℤ) = j.1; omega)
    have key : e j = ⟨q, hq'⟩ := by rw [hj]; exact e.apply_symm_apply _
    rw [hsub]
    exact congrArg Subtype.val key
  have hsum : ∑ k ∈ Finset.range (m + 1), seqCharge w I e a k = ∑ q ∈ s, w.charge q := by
    refine Finset.sum_bij (fun k hk => (e ⟨a + (k : ℤ), memR k hk⟩).1) ?_ ?_ ?_ ?_
    · intro k hk
      have : (e ⟨a + (k : ℤ), memR k hk⟩).1 ∈ (↑s : Set ℕ) := by rw [hs]; exact (e _).2
      exact Finset.mem_coe.mp this
    · intro k1 hk1 k2 hk2 heq
      have h' := e.injective (Subtype.ext heq)
      have h'' : a + (k1 : ℤ) = a + (k2 : ℤ) := congrArg Subtype.val h'
      omega
    · intro q hq
      have hq' : q ∈ w.particles := by rw [← hs]; exact Finset.mem_coe.mpr hq
      exact hidx q hq'
    · intro k hk
      show seqCharge w I e a k = w.charge (e ⟨a + (k : ℤ), memR k hk⟩).1
      unfold seqCharge
      rw [dif_pos (memR k hk)]
  have hall := alt_aux (seqCharge w I e a) (m + 1) hd
  have hS := alt_sum (seqCharge w I e a) (m + 1) hd
  rw [← hsum]
  obtain ⟨k, hk, hkp⟩ := hidx p hp
  have hdk : seqCharge w I e a k = w.charge p := by
    unfold seqCharge
    rw [dif_pos (memR k hk), hkp]
  rcases hall k (Finset.mem_range.mp hk) with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [← hdk, h2]
    exact hS
  · rw [← hdk, h2, abs_neg]
    exact hS

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw s hs p hp
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · exact open_case w s hs I hI e h p hp
  · rw [closed_case w s hs n hn e h, abs_zero]
    exact abs_nonneg _

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, fun hR => ?_⟩
  have hs : ((({0, 1} : Finset ℕ)) : Set ℕ) = twoElectrons.particles := by
    ext x
    simp [twoElectrons, static]
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have := hR {0, 1} hs 0 h0
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at this
  have hc : ∀ q, twoElectrons.charge q = -1 := fun q => rfl
  have e1 : |twoElectrons.charge 0 + twoElectrons.charge 1| = 2 := by
    rw [hc, hc, abs_of_neg (by norm_num : (-1 + -1 : ℝ) < 0)]
    norm_num
  have e2 : |twoElectrons.charge 0| = 1 := by
    rw [hc, abs_of_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  rw [e1, e2] at this
  norm_num at this
