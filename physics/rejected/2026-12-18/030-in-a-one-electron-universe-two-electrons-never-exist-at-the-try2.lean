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
/-- `p` exists at coordinate time `t` (creation and annihilation instants included). -/
def AliveAt (w : World) (p : ℕ) (t : ℝ) : Prop :=
  w.birth p ≤ (t : EReal) ∧ (t : EReal) ≤ w.death p

/-- Whenever two distinct electrons exist at the same instant, some positron exists then too. -/
def Result (w : World) : Prop :=
  ∀ t : ℝ, ∀ p ∈ w.particles, ∀ q ∈ w.particles, p ≠ q →
    w.charge p < 0 → w.charge q < 0 → AliveAt w p t → AliveAt w q t →
    ∃ r ∈ w.particles, 0 < w.charge r ∧ AliveAt w r t

-- @@ Proof
theorem positron_between (w : World) (I : Set ℤ) (hI : I.OrdConnected) (a : ℤ → ℕ)
    (hmem : ∀ k ∈ I, a k ∈ w.particles)
    (hJ : ∀ k, k ∈ I → k + 1 ∈ I → Joined w (a k) (a (k + 1))) (t : ℝ) :
    ∀ n : ℕ, ∀ i j : ℤ, i ∈ I → j ∈ I → j - i ≤ (n : ℤ) → i < j →
      w.charge (a i) < 0 → (t : EReal) ≤ w.death (a i) → w.birth (a j) ≤ (t : EReal) →
      ∃ k ∈ I, 0 < w.charge (a k) ∧ AliveAt w (a k) t := by
  intro n
  induction n with
  | zero =>
    intro i j _ _ hn hij
    exfalso
    omega
  | succ n ih =>
    intro i j hi hj hn hij hc hd hb
    have hi1 : i + 1 ∈ I := hI.out hi hj ⟨by omega, by omega⟩
    obtain ⟨hc1, -, hv⟩ := hJ i hi hi1
    have hpos : 0 < w.charge (a (i + 1)) := by rw [hc1]; linarith
    rcases hv with ⟨-, hmf⟩ | ⟨hneg, -⟩
    · unfold MeetFuture at hmf
      obtain ⟨s, hs1, hs2, -⟩ := hmf
      have hdt : (t : EReal) ≤ w.death (a (i + 1)) := by rw [hs2, ← hs1]; exact hd
      by_cases hbt : w.birth (a (i + 1)) ≤ (t : EReal)
      · exact ⟨i + 1, hi1, hpos, And.intro hbt hdt⟩
      · have hbt' : (t : EReal) < w.birth (a (i + 1)) := not_le.mp hbt
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with h | h
        · rw [← h] at hb
          exact absurd hb hbt
        · have hi2 : i + 1 + 1 ∈ I := hI.out hi hj ⟨by omega, by omega⟩
          obtain ⟨hc2, -, hv2⟩ := hJ (i + 1) hi1 hi2
          rcases hv2 with ⟨hneg2, -⟩ | ⟨-, hmp⟩
          · exact (lt_asymm hneg2 hpos).elim
          · unfold MeetPast at hmp
            obtain ⟨u, hu1, hu2, -⟩ := hmp
            have hc3 : w.charge (a (i + 1 + 1)) < 0 := by rw [hc2]; linarith
            have hbt2 : (t : EReal) < w.birth (a (i + 1 + 1)) := by
              rw [hu2, ← hu1]; exact hbt'
            have hdt2 : (t : EReal) ≤ w.death (a (i + 1 + 1)) :=
              (hbt2.trans (w.birth_lt_death _ (hmem _ hi2))).le
            rcases eq_or_lt_of_le (show i + 1 + 1 ≤ j by omega) with h2 | h2
            · rw [← h2] at hb
              exact absurd hb (not_le.mpr hbt2)
            · exact ih (i + 1 + 1) j hi2 hj (by omega) h2 hc3 hdt2 hb
    · exact (lt_asymm hc hneg).elim

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Result
  intro t p hp q hq hpq hcp hcq hap haq
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · obtain ⟨a, ha⟩ : ∃ a : ℤ → ℕ, ∀ k (hk : k ∈ I), a k = (e ⟨k, hk⟩).1 := by
      classical
      exact ⟨fun k => if hk : k ∈ I then (e ⟨k, hk⟩).1 else 0, fun k hk => dif_pos hk⟩
    have hmem : ∀ k ∈ I, a k ∈ w.particles := fun k hk => by
      rw [ha k hk]; exact (e ⟨k, hk⟩).2
    have hJ : ∀ k, k ∈ I → k + 1 ∈ I → Joined w (a k) (a (k + 1)) := by
      intro k hk hk1
      rw [ha k hk, ha (k + 1) hk1]
      exact h ⟨k, hk⟩ ⟨k + 1, hk1⟩ rfl
    have key : ∀ (x y : I) (u v : ℕ), (e x).1 = u → (e y).1 = v → x.1 < y.1 →
        w.charge u < 0 → AliveAt w u t → AliveAt w v t →
        ∃ r ∈ w.particles, 0 < w.charge r ∧ AliveAt w r t := by
      intro x y u v hx hy hxy hcu hu hv
      have hax : a x.1 = u := by rw [ha x.1 x.2]; exact hx
      have hay : a y.1 = v := by rw [ha y.1 y.2]; exact hy
      unfold AliveAt at hu hv
      obtain ⟨N, hN⟩ := exists_nat_ge (y.1 - x.1)
      obtain ⟨k, hk, hck, hak⟩ := positron_between w I hI a hmem hJ t N x.1 y.1 x.2 y.2 hN hxy
        (by rw [hax]; exact hcu) (by rw [hax]; exact hu.2) (by rw [hay]; exact hv.1)
      exact ⟨a k, hmem k hk, hck, hak⟩
    have hip : (e (e.symm ⟨p, hp⟩)).1 = p := by rw [Equiv.apply_symm_apply]
    have hiq : (e (e.symm ⟨q, hq⟩)).1 = q := by rw [Equiv.apply_symm_apply]
    have hne : (e.symm ⟨p, hp⟩).1 ≠ (e.symm ⟨q, hq⟩).1 := by
      intro heq
      have h2 := e.symm.injective (Subtype.ext heq)
      exact hpq (congrArg Subtype.val h2)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key _ _ p q hip hiq hlt hcp hap haq
    · exact key _ _ q p hiq hip hlt hcq haq hap
  · obtain ⟨a, ha⟩ : ∃ a : ℤ → ℕ, ∀ k : ℤ, a k = (e (k : ZMod n)).1 :=
      ⟨fun k => (e (k : ZMod n)).1, fun _ => rfl⟩
    have hmem : ∀ k ∈ (Set.univ : Set ℤ), a k ∈ w.particles := fun k _ => by
      rw [ha k]; exact (e _).2
    have hJ : ∀ k, k ∈ (Set.univ : Set ℤ) → k + 1 ∈ (Set.univ : Set ℤ) →
        Joined w (a k) (a (k + 1)) := by
      intro k _ _
      rw [ha k, ha (k + 1)]
      have hk := h (k : ZMod n)
      rw [Int.cast_add, Int.cast_one]
      exact hk
    obtain ⟨i0, hi0⟩ := ZMod.intCast_surjective (e.symm ⟨p, hp⟩)
    obtain ⟨j0, hj0⟩ := ZMod.intCast_surjective (e.symm ⟨q, hq⟩)
    obtain ⟨m, hm⟩ := exists_nat_ge (i0 - j0)
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
    have hprod : 0 ≤ ((n : ℤ) - 1) * ((m : ℤ) + 1) :=
      mul_nonneg (sub_nonneg.mpr hn1) (by positivity)
    have hlt : i0 < j0 + (n : ℤ) * ((m : ℤ) + 1) := by nlinarith
    have hcast : ((j0 + (n : ℤ) * ((m : ℤ) + 1) : ℤ) : ZMod n) = (j0 : ZMod n) := by
      simp
    have hp' : a i0 = p := by rw [ha, hi0, Equiv.apply_symm_apply]
    have hq' : a (j0 + (n : ℤ) * ((m : ℤ) + 1)) = q := by
      rw [ha, hcast, hj0, Equiv.apply_symm_apply]
    unfold AliveAt at hap haq
    obtain ⟨N, hN⟩ := exists_nat_ge (j0 + (n : ℤ) * ((m : ℤ) + 1) - i0)
    obtain ⟨k, hk, hck, hak⟩ := positron_between w Set.univ Set.ordConnected_univ a hmem hJ t N
      i0 (j0 + (n : ℤ) * ((m : ℤ) + 1)) (Set.mem_univ _) (Set.mem_univ _) hN hlt
      (by rw [hp']; exact hcp) (by rw [hp']; exact hap.2) (by rw [hq']; exact haq.1)
    exact ⟨a k, hmem k hk, hck, hak⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, ?_⟩
  intro h
  unfold Result at h
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have h1 : (1 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have hc : ∀ p : ℕ, twoElectrons.charge p = -1 := fun _ => rfl
  have hal : ∀ p : ℕ, AliveAt twoElectrons p 0 := fun _ => And.intro bot_le le_top
  obtain ⟨r, -, hr, -⟩ := h 0 0 h0 1 h1 (by norm_num) (by rw [hc]; norm_num)
    (by rw [hc]; norm_num) (hal 0) (hal 1)
  rw [hc] at hr
  norm_num at hr
