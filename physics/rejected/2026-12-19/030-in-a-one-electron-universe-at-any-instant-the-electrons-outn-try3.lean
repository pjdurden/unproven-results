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
/-- `p` exists at coordinate time `t` (endpoints included). -/
def AliveAt (w : World) (p : ℕ) (t : ℝ) : Prop :=
  w.birth p ≤ (t : EReal) ∧ (t : EReal) ≤ w.death p

/-- On every time slice, any finite set of live electrons is matched, up to one, by live
positrons: electrons outnumber positrons at any instant by at most one. -/
def Result (w : World) : Prop :=
  ∀ (t : ℝ) (E : Finset ℕ),
    (∀ p ∈ E, p ∈ w.particles ∧ w.charge p < 0 ∧ AliveAt w p t) →
    ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ w.particles ∧ 0 < w.charge p ∧ AliveAt w p t) ∧
      E.card ≤ P.card + 1

-- @@ Proof
structure ChainData (w : World) (f : ℤ → ℕ) (J : Set ℤ) : Prop where
  oc : J.OrdConnected
  inj : Set.InjOn f J
  maps : ∀ i ∈ J, f i ∈ w.particles
  surj : ∀ p ∈ w.particles, ∃ i ∈ J, f i = p
  step : ∀ i, i ∈ J → i + 1 ∈ J → Joined w (f i) (f (i + 1))

def Inv (w : World) (t : ℝ) (p : ℕ) : Prop :=
  (0 < w.charge p ∧ (t : EReal) ≤ w.death p) ∨ (w.charge p < 0 ∧ (t : EReal) < w.birth p)

lemma chain_of_hyp (w : World) (h : Hypothesis w) : ∃ f J, ChainData w f J := by
  rcases h with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · classical
    let f : ℤ → ℕ := fun i => if hi : i ∈ I then (e ⟨i, hi⟩).1 else 0
    have hf : ∀ i (hi : i ∈ I), f i = (e ⟨i, hi⟩).1 := fun i hi => dif_pos hi
    refine ⟨f, I, ⟨hI, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi j hj hij
      rw [hf i hi, hf j hj] at hij
      have := e.injective (Subtype.ext hij)
      exact congrArg Subtype.val this
    · intro i hi
      rw [hf i hi]
      exact (e _).2
    · intro p hp
      refine ⟨(e.symm ⟨p, hp⟩).1, (e.symm ⟨p, hp⟩).2, ?_⟩
      rw [hf _ (e.symm ⟨p, hp⟩).2]
      simp
    · intro i hi hi1
      rw [hf i hi, hf (i + 1) hi1]
      exact h ⟨i, hi⟩ ⟨i + 1, hi1⟩ rfl
  · haveI : NeZero n := ⟨hn⟩
    let f : ℤ → ℕ := fun i => (e (i : ZMod n)).1
    refine ⟨f, Set.Ico 0 (n : ℤ), ⟨Set.ordConnected_Ico, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi j hj hij
      have h1 : ((i : ZMod n)) = (j : ZMod n) := e.injective (Subtype.ext hij)
      rw [ZMod.intCast_eq_intCast_iff'] at h1
      rwa [Int.emod_eq_of_lt hi.1 hi.2, Int.emod_eq_of_lt hj.1 hj.2] at h1
    · intro i _
      exact (e _).2
    · intro p hp
      refine ⟨((e.symm ⟨p, hp⟩).val : ℤ),
        Set.mem_Ico.mpr ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩, ?_⟩
      show (e (((e.symm ⟨p, hp⟩).val : ℤ) : ZMod n)).1 = p
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp
    · intro i _ _
      show Joined w (e (i : ZMod n)).1 (e ((i + 1 : ℤ) : ZMod n)).1
      rw [Int.cast_add, Int.cast_one]
      exact h _

lemma inv_succ {w : World} {p q : ℕ} {t : ℝ} (hp : p ∈ w.particles) (hj : Joined w p q)
    (hinv : Inv w t p) (hna : ¬ (0 < w.charge p ∧ AliveAt w p t)) : Inv w t q := by
  obtain ⟨hc, -, hm⟩ := hj
  rcases hinv with ⟨hpos, hd⟩ | ⟨hneg, hb⟩
  · have hb : (t : EReal) < w.birth p := by
      by_contra hcon
      exact hna ⟨hpos, ⟨not_lt.mp hcon, hd⟩⟩
    rcases hm with ⟨hneg, -⟩ | ⟨-, s, h1, h2, -⟩
    · exact absurd hneg (not_lt.mpr hpos.le)
    · refine Or.inr ⟨by linarith, ?_⟩
      rw [h2, ← h1]
      exact hb
  · rcases hm with ⟨-, s, h1, h2, -⟩ | ⟨hpos, -⟩
    · refine Or.inl ⟨by linarith, ?_⟩
      rw [h2, ← h1]
      exact (hb.trans (w.birth_lt_death p hp)).le
    · exact absurd hpos (not_lt.mpr hneg.le)

lemma walk {w : World} {f : ℤ → ℕ} {J : Set ℤ} (hc : ChainData w f J) (t : ℝ) :
    ∀ m : ℕ, ∀ k : ℤ, k ∈ J → k + m ∈ J → Inv w t (f k) → ¬ Inv w t (f (k + m)) →
      ∃ l, k ≤ l ∧ l < k + m ∧ 0 < w.charge (f l) ∧ AliveAt w (f l) t := by
  intro m
  induction m with
  | zero =>
    intro k _ _ h1 h2
    simp only [Nat.cast_zero, add_zero] at h2
    exact absurd h1 h2
  | succ m ih =>
    intro k hk hkm h1 h2
    by_cases ha : 0 < w.charge (f k) ∧ AliveAt w (f k) t
    · exact ⟨k, le_refl _, by omega, ha.1, ha.2⟩
    · have hk1 : k + 1 ∈ J := hc.oc.out hk hkm ⟨by omega, by omega⟩
      have hinv := inv_succ (hc.maps k hk) (hc.step k hk hk1) h1 ha
      have heq : k + 1 + (m : ℤ) = k + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      have hkm' : k + 1 + (m : ℤ) ∈ J := by rw [heq]; exact hkm
      have h2' : ¬ Inv w t (f (k + 1 + m)) := by rw [heq]; exact h2
      obtain ⟨l, hl1, hl2, hl3⟩ := ih (k + 1) hk1 hkm' hinv h2'
      exact ⟨l, by omega, by omega, hl3⟩

lemma count_between (Q : ℤ → Prop) : ∀ S : Finset ℤ,
    (∀ i ∈ S, ∀ j ∈ S, i < j → ∃ k, i < k ∧ k < j ∧ Q k) →
    ∃ T : Finset ℤ, (∀ k ∈ T, Q k ∧ ∃ i ∈ S, ∃ j ∈ S, i < k ∧ k < j) ∧
      S.card ≤ T.card + 1 := by
  intro S
  refine Finset.induction_on_max S ?_ ?_
  · intro _
    exact ⟨∅, by simp, by simp⟩
  · intro a s hlt ih hS
    have hs : ∀ i ∈ s, ∀ j ∈ s, i < j → ∃ k, i < k ∧ k < j ∧ Q k :=
      fun i hi j hj hij =>
        hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨T, hT, hcard⟩ := ih hs
    rcases s.eq_empty_or_nonempty with he | hne
    · subst he
      exact ⟨∅, by simp, by simp⟩
    · obtain ⟨b, hb, hbmax⟩ : ∃ b ∈ s, ∀ x ∈ s, x ≤ b :=
        ⟨s.max' hne, s.max'_mem hne, fun x hx => s.le_max' x hx⟩
      obtain ⟨k, hbk, hka, hQ⟩ :=
        hS b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a s) (hlt b hb)
      have hkT : k ∉ T := by
        intro hk
        obtain ⟨-, i, hi, j, hj, -, hkj⟩ := hT k hk
        have := hbmax j hj
        exact absurd (lt_of_lt_of_le hkj this) (not_lt.mpr hbk.le)
      refine ⟨insert k T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hQ, b, Finset.mem_insert_of_mem hb, a, Finset.mem_insert_self a s, hbk, hka⟩
        · obtain ⟨hQx, i, hi, j, hj, hij⟩ := hT x hx
          exact ⟨hQx, i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hij⟩
      · have h1 := Finset.card_insert_le a s
        have h2 := Finset.card_lt_card (Finset.ssubset_insert hkT)
        omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw t E hE
  obtain ⟨f, J, hc⟩ := chain_of_hyp w hw
  have hg0 : ∀ p, ∃ i : ℤ, p ∈ w.particles → i ∈ J ∧ f i = p := by
    intro p
    by_cases hp : p ∈ w.particles
    · obtain ⟨i, hi, hfi⟩ := hc.surj p hp
      exact ⟨i, fun _ => ⟨hi, hfi⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose g hg using hg0
  have hbetween : ∀ i ∈ E.image g, ∀ j ∈ E.image g, i < j →
      ∃ k, i < k ∧ k < j ∧ (k ∈ J ∧ 0 < w.charge (f k) ∧ AliveAt w (f k) t) := by
    intro i hi j hj hij
    obtain ⟨p, hpE, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q, hqE, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hp, hpc, hpb, hpd⟩ := hE p hpE
    obtain ⟨hq, hqc, hqb, hqd⟩ := hE q hqE
    obtain ⟨hpJ, hfp⟩ := hg p hp
    obtain ⟨hqJ, hfq⟩ := hg q hq
    have h1J : g p + 1 ∈ J := hc.oc.out hpJ hqJ ⟨by omega, by omega⟩
    have hinv : Inv w t (f (g p + 1)) := by
      obtain ⟨hch, -, hm⟩ := hc.step (g p) hpJ h1J
      rw [hfp] at hch hm
      rcases hm with ⟨-, s, h1, h2, -⟩ | ⟨hpos, -⟩
      · refine Or.inl ⟨by linarith, ?_⟩
        rw [h2, ← h1]
        exact hpd
      · exact absurd hpos (not_lt.mpr hpc.le)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ g q - (g p + 1) by omega)
    have hm' : g q = g p + 1 + (m : ℤ) := by omega
    have hend : g p + 1 + (m : ℤ) ∈ J := by rw [← hm']; exact hqJ
    have hninv : ¬ Inv w t (f (g p + 1 + (m : ℤ))) := by
      rw [← hm', hfq]
      rintro (⟨hpos, -⟩ | ⟨-, hb⟩)
      · linarith
      · exact absurd hqb (not_le.mpr hb)
    obtain ⟨l, hl1, hl2, hlc, hla⟩ := walk hc t m (g p + 1) h1J hend hinv hninv
    have hlJ : l ∈ J := hc.oc.out hpJ hqJ ⟨by omega, by omega⟩
    exact ⟨l, by omega, by omega, hlJ, hlc, hla⟩
  obtain ⟨T, hT, hcard⟩ := count_between
    (fun k => k ∈ J ∧ 0 < w.charge (f k) ∧ AliveAt w (f k) t) (E.image g) hbetween
  refine ⟨T.image f, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨hkJ, hkc, hka⟩, -⟩ := hT k hk
    exact ⟨hc.maps k hkJ, hkc, hka⟩
  · have hE' : (E.image g).card = E.card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      have h1 := (hg p (hE p hp).1).2
      have h2 := (hg q (hE q hq).1).2
      calc p = f (g p) := h1.symm
        _ = f (g q) := by rw [hpq]
        _ = q := h2
    have hT' : (T.image f).card = T.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      exact hc.inj (hT a ha).1.1 (hT b hb).1.1 hab
    omega

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, fun h => ?_⟩
  obtain ⟨P, hP, hcard⟩ := h (0 : ℝ) ({0, 1} : Finset ℕ) (by
    intro p hp
    have hp' : p = 0 ∨ p = 1 := by simpa using hp
    refine ⟨?_, ?_, ?_⟩
    · show p ∈ ({0, 1} : Set ℕ)
      rcases hp' with rfl | rfl <;> simp
    · show (-1 : ℝ) < 0
      norm_num
    · show (⊥ : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ (⊤ : EReal)
      exact ⟨bot_le, le_top⟩)
  rcases P.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · subst h0
    have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
    rw [h2, Finset.card_empty] at hcard
    omega
  · have := (hP p hp).2.1
    change (0 : ℝ) < -1 at this
    norm_num at this
