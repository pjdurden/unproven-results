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
/-- If the particle set is finite (enumerated by the finset `s`), the magnitude of the total
electric charge is at most the magnitude of the charge of any single particle. -/
def Result (w : World) : Prop :=
  ∀ s : Finset ℕ, (s : Set ℕ) = w.particles →
    ∀ p ∈ w.particles, |∑ q ∈ s, w.charge q| ≤ |w.charge p|

-- @@ Proof
lemma alt_pow (G : ℕ → ℝ) (m : ℕ) (hG : ∀ k, k + 1 < m → G (k + 1) = -G k) :
    ∀ k, k < m → G k = (-1) ^ k * G 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [hG k hk, ih (by omega), pow_succ]
    ring

lemma geom_alt (m : ℕ) : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k = (1 - (-1) ^ m) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma alt_bound (G : ℕ → ℝ) (m : ℕ) (hG : ∀ k, k + 1 < m → G (k + 1) = -G k) :
    |∑ k ∈ Finset.range m, G k| ≤ |G 0| ∧ ∀ k, k < m → |G k| = |G 0| := by
  have hp := alt_pow G m hG
  constructor
  · rw [Finset.sum_congr rfl (fun k hk => hp k (Finset.mem_range.mp hk)), ← Finset.sum_mul,
      geom_alt, abs_mul]
    rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> norm_num [abs_nonneg]
  · intro k hk
    rw [hp k hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma sum_reindex {α : Type*} [Fintype α] (w : World) (s : Finset ℕ)
    (hs : (s : Set ℕ) = w.particles) (e : α ≃ w.particles) :
    ∑ q ∈ s, w.charge q = ∑ a, w.charge (e a).1 := by
  symm
  refine Finset.sum_bij (fun a _ => (e a).1) ?_ ?_ ?_ ?_
  · intro a _
    have : (e a).1 ∈ (s : Set ℕ) := by rw [hs]; exact (e a).2
    exact this
  · intro a _ b _ hab
    exact e.injective (Subtype.ext hab)
  · intro q hq
    have hq' : q ∈ w.particles := by rw [← hs]; exact hq
    exact ⟨e.symm ⟨q, hq'⟩, Finset.mem_univ _, by simp⟩
  · intro a _
    rfl

lemma interval_of_finite (I : Set ℤ) (hI : I.OrdConnected) (hfin : I.Finite)
    (hne : I.Nonempty) : ∃ a b : ℤ, ∀ j, j ∈ I ↔ a ≤ j ∧ j ≤ b := by
  have hne' : hfin.toFinset.Nonempty := by simpa using hne
  refine ⟨hfin.toFinset.min' hne', hfin.toFinset.max' hne', ?_⟩
  intro j
  constructor
  · intro hj
    have hj' : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hj
    exact ⟨Finset.min'_le _ _ hj', Finset.le_max' _ _ hj'⟩
  · rintro ⟨h1, h2⟩
    have ha := hfin.mem_toFinset.mp (Finset.min'_mem _ hne')
    have hb := hfin.mem_toFinset.mp (Finset.max'_mem _ hne')
    exact hI.out ha hb ⟨h1, h2⟩

open Classical in
/-- Charge of the segment with index `j` along an open line, `0` off the index set. -/
def chainCharge (w : World) (I : Set ℤ) (e : I ≃ w.particles) (j : ℤ) : ℝ :=
  if h : j ∈ I then w.charge (e ⟨j, h⟩).1 else 0

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH s hs p hp
  rcases hH with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · have hPfin : Set.Finite w.particles := by rw [← hs]; exact s.finite_toSet
    have : Finite w.particles := hPfin.to_subtype
    have : Finite I := Finite.of_equiv _ e.symm
    have hIfin : I.Finite := Set.toFinite I
    letI : Fintype I := Fintype.ofFinite I
    rw [sum_reindex w s hs e]
    have hIne : I.Nonempty := ⟨(e.symm ⟨p, hp⟩).1, (e.symm ⟨p, hp⟩).2⟩
    obtain ⟨a, b, memI⟩ := interval_of_finite I hI hIfin hIne
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = b - a + 1 := by
      have hab := (memI _).mp hIne.some_mem
      exact ⟨(b - a + 1).toNat, by omega⟩
    have hmem : ∀ k : ℕ, k < m → a + (k : ℤ) ∈ I := by
      intro k hk
      exact (memI _).mpr ⟨by omega, by omega⟩
    have hsum : ∑ k ∈ Finset.range m, chainCharge w I e (a + (k : ℤ))
        = ∑ i : I, w.charge (e i).1 := by
      refine Finset.sum_bij
        (fun k hk => (⟨a + (k : ℤ), hmem k (Finset.mem_range.mp hk)⟩ : I)) ?_ ?_ ?_ ?_
      · intros
        exact Finset.mem_univ _
      · intro k1 _ k2 _ hk
        have := congrArg Subtype.val hk
        simp only at this
        omega
      · intro i _
        have hi := (memI i.1).mp i.2
        refine ⟨(i.1 - a).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        apply Subtype.ext
        show a + (((i.1 - a).toNat : ℕ) : ℤ) = i.1
        omega
      · intro k hk
        unfold chainCharge
        rw [dif_pos (hmem k (Finset.mem_range.mp hk))]
    have halt : ∀ k, k + 1 < m →
        chainCharge w I e (a + ((k + 1 : ℕ) : ℤ)) = -chainCharge w I e (a + (k : ℤ)) := by
      intro k hk
      have h1 := hmem k (by omega)
      have h2 := hmem (k + 1) hk
      unfold chainCharge
      rw [dif_pos h1, dif_pos h2]
      exact (h ⟨_, h1⟩ ⟨_, h2⟩
        (by omega : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1)).1
    obtain ⟨hb1, hb2⟩ := alt_bound (fun k : ℕ => chainCharge w I e (a + (k : ℤ))) m halt
    rw [← hsum]
    refine le_trans hb1 ?_
    obtain ⟨i, hi⟩ : ∃ i : I, e i = ⟨p, hp⟩ := ⟨e.symm ⟨p, hp⟩, by simp⟩
    have hG : chainCharge w I e i.1 = w.charge p := by
      unfold chainCharge
      rw [dif_pos i.2]
      show w.charge (e i).1 = _
      rw [hi]
    have hiI := (memI i.1).mp i.2
    have hk := hb2 (i.1 - a).toNat (by omega)
    have heq : a + (((i.1 - a).toNat : ℕ) : ℤ) = i.1 := by omega
    simp only [heq, hG] at hk
    exact hk.symm.le
  · haveI : NeZero n := ⟨hn⟩
    rw [sum_reindex w s hs e]
    have hS : ∑ i : ZMod n, w.charge (e i).1 = 0 := by
      have h1 : ∑ i : ZMod n, w.charge (e (i + 1)).1 = ∑ i : ZMod n, w.charge (e i).1 :=
        Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
      have h2 : ∑ i : ZMod n, w.charge (e (i + 1)).1 = -∑ i : ZMod n, w.charge (e i).1 := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => (h i).1)
      linarith
    rw [hS, abs_zero]
    exact abs_nonneg _

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, fun hR => ?_⟩
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have hc : (({0, 1} : Finset ℕ) : Set ℕ) = twoElectrons.particles := by
    ext x
    simp [twoElectrons, static]
  have := hR {0, 1} hc 0 h0
  rw [Finset.sum_pair (by norm_num)] at this
  norm_num [twoElectrons, static] at this
