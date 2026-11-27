-- @@ Hyp
/-- A Jordan curve in the Euclidean plane (identified with `ℂ`): the image of the
unit circle under a continuous injective map. -/
def IsJordanCurve (J : Set ℂ) : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = J

/-- `a, b, c, d` are the vertices, in counterclockwise order, of a nondegenerate square:
the side vector `b - a` is nonzero, and the other vertices are obtained from it by
rotation by a quarter turn. Every nondegenerate square in the plane arises this way. -/
def IsSquare4 (a b c d : ℂ) : Prop :=
  a ≠ b ∧ d - a = Complex.I * (b - a) ∧ c - b = Complex.I * (b - a)

/-- Inscribed square conjecture (Toeplitz): every Jordan curve in the plane contains
the four vertices of some nondegenerate square. -/
def Hypothesis : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J →
    ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J, IsSquare4 a b c d

-- @@ Stmt
/-- Any two distinct points of `S` are the endpoints of an arc (a continuous injective image
of a compact interval) lying in `S`. -/
def ArcwiseConnected (S : Set ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ (f : ℝ → ℂ) (a b : ℝ), a < b ∧ ContinuousOn f (Set.Icc a b) ∧
      Set.InjOn f (Set.Icc a b) ∧ f a = x ∧ f b = y ∧ ∀ t ∈ Set.Icc a b, f t ∈ S

/-- `S` contains the four vertices of a nondegenerate square. -/
def HasSquare (S : Set ℂ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, IsSquare4 a b c d

/-- If finitely many arcwise connected plane sets pairwise meet but have no point common to
all of them, then the union of some three of them contains the vertices of a square. -/
def Result : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Set ℂ),
    (∀ i, ArcwiseConnected (A i)) →
    (∀ i j, (A i ∩ A j).Nonempty) →
    (¬ ∃ p, ∀ i, p ∈ A i) →
    ∃ i j k, HasSquare (A i ∪ A j ∪ A k)

-- @@ Proof
def NoJ (S : Set ℂ) : Prop := ∀ J : Set ℂ, IsJordanCurve J → J ⊆ S → False

lemma NoJ_mono {S T : Set ℂ} (h : S ⊆ T) (hT : NoJ T) : NoJ S :=
  fun J hJ hs => hT J hJ (fun _ hx => h (hs hx))

lemma jordan_of_loop (T : ℝ) (hT : 0 < T) (h : ℝ → ℂ)
    (hc : ContinuousOn h (Set.Icc 0 T)) (h0 : h 0 = h T)
    (hi : Set.InjOn h (Set.Ico 0 T)) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ J ⊆ h '' Set.Icc 0 T := by
  haveI : Fact (0 < T) := ⟨hT⟩
  have hcont : Continuous (AddCircle.liftIco T 0 h) :=
    AddCircle.liftIco_zero_continuous (p := T) h0 hc
  have key : ∀ x : AddCircle T,
      AddCircle.liftIco T 0 h x = h (AddCircle.equivIco T 0 x).1 := by
    intro x
    first
      | rfl
      | simp [AddCircle.liftIco]
  have prop : ∀ x : AddCircle T, (AddCircle.equivIco T 0 x).1 ∈ Set.Ico (0:ℝ) T :=
    fun x => ⟨(AddCircle.equivIco T 0 x).2.1,
      lt_of_lt_of_eq (AddCircle.equivIco T 0 x).2.2 (zero_add T)⟩
  obtain ⟨e⟩ : Nonempty (AddCircle T ≃ₜ Circle) := ⟨AddCircle.homeomorphCircle hT.ne'⟩
  refine ⟨Set.range (fun z : Circle => AddCircle.liftIco T 0 h (e.symm z)),
    ⟨fun z : Circle => AddCircle.liftIco T 0 h (e.symm z),
      hcont.comp e.symm.continuous, ?_, rfl⟩, ?_⟩
  · intro z w hzw
    have h1 : AddCircle.liftIco T 0 h (e.symm z) = AddCircle.liftIco T 0 h (e.symm w) := hzw
    have h3 : h (AddCircle.equivIco T 0 (e.symm z)).1
        = h (AddCircle.equivIco T 0 (e.symm w)).1 :=
      (key _).symm.trans (h1.trans (key _))
    have h2 := hi (prop (e.symm z)) (prop (e.symm w)) h3
    exact e.symm.injective ((AddCircle.equivIco T 0).injective (Subtype.ext h2))
  · rintro x ⟨z, rfl⟩
    exact ⟨(AddCircle.equivIco T 0 (e.symm z)).1,
      ⟨(prop (e.symm z)).1, (prop (e.symm z)).2.le⟩, (key _).symm⟩

lemma glue {f g : ℝ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc c d))
    (hb : f b = g c) :
    ∃ h : ℝ → ℂ, ContinuousOn h (Set.Icc 0 ((b - a) + (d - c))) ∧
      (∀ t, t ≤ b - a → h t = f (a + t)) ∧
      (∀ t, b - a ≤ t → h t = g (c + (t - (b - a)))) := by
  obtain ⟨h, hL, hR⟩ : ∃ h : ℝ → ℂ, (∀ t, t ≤ b - a → h t = f (a + t)) ∧
      (∀ t, b - a ≤ t → h t = g (c + (t - (b - a)))) := by
    refine ⟨fun t => if t ≤ b - a then f (a + t) else g (c + (t - (b - a))),
      fun t ht => if_pos ht, fun t ht => ?_⟩
    by_cases h1 : t ≤ b - a
    · have h2 : t = b - a := le_antisymm h1 ht
      have e1 : a + t = b := by linarith
      have e2 : c + (t - (b - a)) = c := by linarith
      show (if t ≤ b - a then f (a + t) else g (c + (t - (b - a)))) = g (c + (t - (b - a)))
      rw [if_pos h1, e1, e2]
      exact hb
    · exact if_neg h1
  refine ⟨h, ?_, hL, hR⟩
  rw [← Set.Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ b - a by linarith)
    (show b - a ≤ (b - a) + (d - c) by linarith)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have m1 : Set.MapsTo (fun t : ℝ => a + t) (Set.Icc 0 (b - a)) (Set.Icc a b) := by
      intro t ht
      have h1 := ht.1
      have h2 := ht.2
      show a + t ∈ Set.Icc a b
      exact ⟨by linarith, by linarith⟩
    have c1 : Continuous (fun t : ℝ => a + t) := by fun_prop
    have h1 : ContinuousOn (f ∘ fun t : ℝ => a + t) (Set.Icc 0 (b - a)) :=
      hf.comp c1.continuousOn m1
    exact h1.congr (fun t ht => hL t ht.2)
  · have m1 : Set.MapsTo (fun t : ℝ => c + (t - (b - a)))
        (Set.Icc (b - a) ((b - a) + (d - c))) (Set.Icc c d) := by
      intro t ht
      have h1 := ht.1
      have h2 := ht.2
      show c + (t - (b - a)) ∈ Set.Icc c d
      exact ⟨by linarith, by linarith⟩
    have c1 : Continuous (fun t : ℝ => c + (t - (b - a))) := by fun_prop
    have h1 : ContinuousOn (g ∘ fun t : ℝ => c + (t - (b - a)))
        (Set.Icc (b - a) ((b - a) + (d - c))) :=
      hg.comp c1.continuousOn m1
    exact h1.congr (fun t ht => hR t ht.1)

lemma two_arcs {f g : ℝ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc c d))
    (fi : Set.InjOn f (Set.Icc a b)) (gi : Set.InjOn g (Set.Icc c d))
    (hb : f b = g c) (ha : g d = f a)
    (hdis : ∀ s, a < s → s < b → ∀ t, c ≤ t → t ≤ d → f s ≠ g t) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ J ⊆ f '' Set.Icc a b ∪ g '' Set.Icc c d := by
  obtain ⟨h, hc, hL, hR⟩ := glue hab hcd hf hg hb
  have cross : ∀ s t, 0 ≤ s → s ≤ b - a → b - a < t → t < (b - a) + (d - c) → h s ≠ h t := by
    intro s t hs0 hs1 ht1 ht2 hst
    rw [hL s hs1, hR t ht1.le] at hst
    have hu : c + (t - (b - a)) ∈ Set.Icc c d := ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · have e1 : a + s = a := by linarith
      rw [e1, ← ha] at hst
      have := gi (Set.right_mem_Icc.2 hcd.le) hu hst
      linarith
    · rcases eq_or_lt_of_le hs1 with h1 | h1
      · have e1 : a + s = b := by linarith
        rw [e1, hb] at hst
        have := gi (Set.left_mem_Icc.2 hcd.le) hu hst
        linarith
      · exact hdis (a + s) (by linarith) (by linarith) _ hu.1 hu.2 hst
  have hends : h 0 = h ((b - a) + (d - c)) := by
    rw [hL 0 (by linarith), hR ((b - a) + (d - c)) (by linarith)]
    have e1 : a + 0 = a := by ring
    have e2 : c + ((b - a) + (d - c) - (b - a)) = d := by ring
    rw [e1, e2]
    exact ha.symm
  have hinj : Set.InjOn h (Set.Ico 0 ((b - a) + (d - c))) := by
    intro s hs t ht hst
    have s1 := hs.1
    have s2 := hs.2
    have t1 := ht.1
    have t2 := ht.2
    rcases le_or_gt s (b - a) with h1 | h1
    · rcases le_or_gt t (b - a) with h2 | h2
      · rw [hL s h1, hL t h2] at hst
        have := fi (show a + s ∈ Set.Icc a b from ⟨by linarith, by linarith⟩)
          (show a + t ∈ Set.Icc a b from ⟨by linarith, by linarith⟩) hst
        linarith
      · exact absurd hst (cross s t s1 h1 h2 t2)
    · rcases le_or_gt t (b - a) with h2 | h2
      · exact absurd hst.symm (cross t s t1 h2 h1 s2)
      · have h1' : b - a < s := h1
        have h2' : b - a < t := h2
        rw [hR s h1'.le, hR t h2'.le] at hst
        have := gi
          (show c + (s - (b - a)) ∈ Set.Icc c d from ⟨by linarith, by linarith⟩)
          (show c + (t - (b - a)) ∈ Set.Icc c d from ⟨by linarith, by linarith⟩) hst
        linarith
  obtain ⟨J, hJ, hJs⟩ := jordan_of_loop ((b - a) + (d - c)) (by linarith) h hc hends hinj
  refine ⟨J, hJ, ?_⟩
  intro x hx
  obtain ⟨t, ht, e⟩ := hJs hx
  have t1 := ht.1
  have t2 := ht.2
  rcases le_total t (b - a) with h1 | h1
  · exact Or.inl ⟨a + t, ⟨by linarith, by linarith⟩, (hL t h1).symm.trans e⟩
  · exact Or.inr ⟨c + (t - (b - a)), ⟨by linarith, by linarith⟩, (hR t h1).symm.trans e⟩

lemma first_hit {f : ℝ → ℂ} {a b : ℝ} {K : Set ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hK : IsClosed K) (hb : f b ∈ K) :
    ∃ w, a ≤ w ∧ w ≤ b ∧ f w ∈ K ∧ ∀ t, a ≤ t → t < w → f t ∉ K := by
  have hcl : IsClosed (Set.Icc a b ∩ f ⁻¹' K) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hcp : IsCompact (Set.Icc a b ∩ f ⁻¹' K) :=
    isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  have hne : (Set.Icc a b ∩ f ⁻¹' K).Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨w, hw, hmin⟩ := hcp.exists_isLeast hne
  refine ⟨w, hw.1.1, hw.1.2, hw.2, ?_⟩
  intro t h1 h2 h3
  have ht : t ∈ Set.Icc a b ∩ f ⁻¹' K := ⟨⟨h1, h2.le.trans hw.1.2⟩, h3⟩
  have h4 : w ≤ t := hmin ht
  linarith

lemma last_hit {f : ℝ → ℂ} {a b : ℝ} {K : Set ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hK : IsClosed K) (ha : f a ∈ K) :
    ∃ w, a ≤ w ∧ w ≤ b ∧ f w ∈ K ∧ ∀ t, w < t → t ≤ b → f t ∉ K := by
  have hcl : IsClosed (Set.Icc a b ∩ f ⁻¹' K) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hcp : IsCompact (Set.Icc a b ∩ f ⁻¹' K) :=
    isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  have hne : (Set.Icc a b ∩ f ⁻¹' K).Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  obtain ⟨w, hw, hmax⟩ := hcp.exists_isGreatest hne
  refine ⟨w, hw.1.1, hw.1.2, hw.2, ?_⟩
  intro t h1 h2 h3
  have ht : t ∈ Set.Icc a b ∩ f ⁻¹' K := ⟨⟨hw.1.1.trans h1.le, h2⟩, h3⟩
  have h4 : t ≤ w := hmax ht
  linarith

lemma bypass {σ α : ℝ → ℂ} {c d k l m : ℝ}
    (σc : ContinuousOn σ (Set.Icc c d)) (σi : Set.InjOn σ (Set.Icc c d))
    (αc : ContinuousOn α (Set.Icc k l)) (αi : Set.InjOn α (Set.Icc k l))
    (hcm : c ≤ m) (hmd : m ≤ d)
    (h0 : σ c ∈ α '' Set.Icc k l) (h1 : σ d ∈ α '' Set.Icc k l)
    (hm : σ m ∉ α '' Set.Icc k l) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ J ⊆ σ '' Set.Icc c d ∪ α '' Set.Icc k l := by
  have hK : IsClosed (α '' Set.Icc k l) := (isCompact_Icc.image_of_continuousOn αc).isClosed
  obtain ⟨u, hu1, hu2, huK, hu⟩ :=
    last_hit hcm (σc.mono (Set.Icc_subset_Icc le_rfl hmd)) hK h0
  obtain ⟨v, hv1, hv2, hvK, hv⟩ :=
    first_hit hmd (σc.mono (Set.Icc_subset_Icc hcm le_rfl)) hK h1
  have hum : u < m := lt_of_le_of_ne hu2 (fun h => hm (by rw [← h]; exact huK))
  have hmv : m < v := lt_of_le_of_ne hv1 (fun h => hm (by rw [h]; exact hvK))
  have huv : u < v := hum.trans hmv
  have hav : ∀ s, u < s → s < v → σ s ∉ α '' Set.Icc k l := by
    intro s h2 h3
    rcases le_total s m with h | h
    · exact hu s h2 h
    · exact hv s h h3
  obtain ⟨p, hp, ep⟩ := huK
  obtain ⟨q, hq, eq1⟩ := hvK
  have hp1 := hp.1
  have hp2 := hp.2
  have hq1 := hq.1
  have hq2 := hq.2
  have hsub : Set.Icc u v ⊆ Set.Icc c d := Set.Icc_subset_Icc hu1 hv2
  have hpq : p ≠ q := by
    intro h
    have e : σ u = σ v := by rw [← ep, ← eq1, h]
    have := σi (hsub (Set.left_mem_Icc.2 huv.le)) (hsub (Set.right_mem_Icc.2 huv.le)) e
    linarith
  rcases lt_or_gt_of_ne hpq with h | h
  · have hlt : -q < -p := by linarith
    have mt : Set.MapsTo (fun t : ℝ => -t) (Set.Icc (-q) (-p)) (Set.Icc k l) := by
      intro t ht
      have t1 := ht.1
      have t2 := ht.2
      show -t ∈ Set.Icc k l
      exact ⟨by linarith, by linarith⟩
    have c1 : Continuous (fun t : ℝ => -t) := by fun_prop
    have gc : ContinuousOn (fun t : ℝ => α (-t)) (Set.Icc (-q) (-p)) :=
      ContinuousOn.comp (g := α) (f := fun t : ℝ => -t) αc c1.continuousOn mt
    have gi : Set.InjOn (fun t : ℝ => α (-t)) (Set.Icc (-q) (-p)) := by
      intro s hs t ht e
      have e' : α (-s) = α (-t) := e
      have := αi (mt hs) (mt ht) e'
      have h5 : -s = -t := this
      linarith
    have hb : σ v = (fun t : ℝ => α (-t)) (-q) := by
      show σ v = α (-(-q))
      rw [neg_neg]
      exact eq1.symm
    have ha : (fun t : ℝ => α (-t)) (-p) = σ u := by
      show α (-(-p)) = σ u
      rw [neg_neg]
      exact ep
    obtain ⟨J, hJ, hJs⟩ := two_arcs (f := σ) (g := fun t : ℝ => α (-t)) huv hlt
      (σc.mono hsub) gc (σi.mono hsub) gi hb ha
      (fun s s1 s2 t t1 t2 e => hav s s1 s2 ⟨-t, mt ⟨t1, t2⟩, e.symm⟩)
    refine ⟨J, hJ, ?_⟩
    intro x hx
    rcases hJs hx with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · exact Or.inl ⟨t, hsub ht, e⟩
    · exact Or.inr ⟨-t, mt ht, e⟩
  · have hlt : q < p := h
    have hs2 : Set.Icc q p ⊆ Set.Icc k l := Set.Icc_subset_Icc hq1 hp2
    obtain ⟨J, hJ, hJs⟩ := two_arcs (f := σ) (g := α) huv hlt
      (σc.mono hsub) (αc.mono hs2) (σi.mono hsub) (αi.mono hs2) eq1.symm ep
      (fun s s1 s2 t t1 t2 e => hav s s1 s2 ⟨t, hs2 ⟨t1, t2⟩, e.symm⟩)
    refine ⟨J, hJ, ?_⟩
    intro x hx
    rcases hJs hx with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · exact Or.inl ⟨t, hsub ht, e⟩
    · exact Or.inr ⟨t, hs2 ht, e⟩

lemma inter_arc {A B : Set ℂ} (hA : ArcwiseConnected A) (hB : ArcwiseConnected B)
    (hn : NoJ (A ∪ B)) : ArcwiseConnected (A ∩ B) := by
  intro x hx y hy hne
  obtain ⟨α, k, l, hkl, αc, αi, αk, αl, αm⟩ := hA x hx.1 y hy.1 hne
  obtain ⟨β, c, d, hcd, βc, βi, βa, βb, βm⟩ := hB x hx.2 y hy.2 hne
  refine ⟨β, c, d, hcd, βc, βi, βa, βb, fun t ht => ⟨?_, βm t ht⟩⟩
  by_contra hnA
  have hm : β t ∉ α '' Set.Icc k l := by
    rintro ⟨s, hs, e⟩
    exact hnA (by rw [← e]; exact αm s hs)
  obtain ⟨J, hJ, hJs⟩ := bypass βc βi αc αi ht.1 ht.2
    ⟨k, Set.left_mem_Icc.2 hkl.le, αk.trans βa.symm⟩
    ⟨l, Set.right_mem_Icc.2 hkl.le, αl.trans βb.symm⟩ hm
  refine hn J hJ ?_
  intro p hp
  rcases hJs hp with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
  · rw [← e]
    exact Or.inr (βm s hs)
  · rw [← e]
    exact Or.inl (αm s hs)

lemma triple {A B C : Set ℂ} (hA : ArcwiseConnected A) (hB : ArcwiseConnected B)
    (hC : ArcwiseConnected C) (hn : NoJ (A ∪ B ∪ C)) (hAB : (A ∩ B).Nonempty)
    (hBC : (B ∩ C).Nonempty) (hAC : (A ∩ C).Nonempty) :
    ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C := by
  by_contra hno
  have hno' : ∀ p, p ∈ A → p ∈ B → p ∈ C → False :=
    fun p h1 h2 h3 => hno ⟨p, h1, h2, h3⟩
  obtain ⟨x, hxA, hxB⟩ := hAB
  obtain ⟨y, hyB, hyC⟩ := hBC
  obtain ⟨z, hzA, hzC⟩ := hAC
  have hxy : x ≠ y := fun h => hno' x hxA hxB (by rw [h]; exact hyC)
  have hyz : y ≠ z := fun h => hno' y (by rw [h]; exact hzA) hyB hyC
  have hxz : x ≠ z := fun h => hno' x hxA hxB (by rw [h]; exact hzC)
  obtain ⟨β, a, b, hab, βc, βi, βa, βb, βm⟩ := hB x hxB y hyB hxy
  obtain ⟨δ, c, d, hcd, δc, δi, δa, δd, δm⟩ := hC y hyC z hzC hyz
  obtain ⟨α, k, l, hkl, αc, αi, αk, αl, αm⟩ := hA x hxA z hzA hxz
  have hK : IsClosed (δ '' Set.Icc c d) := (isCompact_Icc.image_of_continuousOn δc).isClosed
  obtain ⟨w, hw1, hw2, hwK, hwmin⟩ := first_hit hab.le βc hK
    ⟨c, Set.left_mem_Icc.2 hcd.le, δa.trans βb.symm⟩
  obtain ⟨r, hr, er⟩ := hwK
  have hr1 := hr.1
  have hr2 := hr.2
  have hwB : β w ∈ B := βm w ⟨hw1, hw2⟩
  have hwC : β w ∈ C := by
    rw [← er]
    exact δm r hr
  have haw : a < w := by
    refine lt_of_le_of_ne hw1 (fun h => ?_)
    have e : x = β w := by rw [← h]; exact βa.symm
    exact hno' x hxA hxB (by rw [e]; exact hwC)
  have hrd : r < d := by
    refine lt_of_le_of_ne hr2 (fun h => ?_)
    have e : z = β w := by rw [← er, h]; exact δd.symm
    exact hno' z hzA (by rw [e]; exact hwB) hzC
  obtain ⟨σ, σc, σL, σR⟩ := glue haw hrd (βc.mono (Set.Icc_subset_Icc le_rfl hw2))
    (δc.mono (Set.Icc_subset_Icc hr1 le_rfl)) er.symm
  have cross : ∀ s t, 0 ≤ s → s < w - a → w - a ≤ t → t ≤ (w - a) + (d - r) → σ s ≠ σ t := by
    intro s t h1 h2 h3 h4 h5
    rw [σL s h2.le, σR t h3] at h5
    exact hwmin (a + s) (by linarith) (by linarith)
      ⟨r + (t - (w - a)), ⟨by linarith, by linarith⟩, h5.symm⟩
  have σi : Set.InjOn σ (Set.Icc 0 ((w - a) + (d - r))) := by
    intro s hs t ht hst
    have s1 := hs.1
    have s2 := hs.2
    have t1 := ht.1
    have t2 := ht.2
    rcases lt_or_ge s (w - a) with h1 | h1
    · rcases lt_or_ge t (w - a) with h2 | h2
      · rw [σL s h1.le, σL t h2.le] at hst
        have := βi (show a + s ∈ Set.Icc a b from ⟨by linarith, by linarith⟩)
          (show a + t ∈ Set.Icc a b from ⟨by linarith, by linarith⟩) hst
        linarith
      · exact absurd hst (cross s t s1 h1 h2 t2)
    · rcases lt_or_ge t (w - a) with h2 | h2
      · exact absurd hst.symm (cross t s t1 h2 h1 s2)
      · rw [σR s h1, σR t h2] at hst
        have h1' : w - a ≤ s := h1
        have h2' : w - a ≤ t := h2
        have := δi
          (show r + (s - (w - a)) ∈ Set.Icc c d from ⟨by linarith, by linarith⟩)
          (show r + (t - (w - a)) ∈ Set.Icc c d from ⟨by linarith, by linarith⟩) hst
        linarith
  have e0 : σ 0 = x := by
    rw [σL 0 (by linarith), add_zero]
    exact βa
  have e1 : σ ((w - a) + (d - r)) = z := by
    rw [σR ((w - a) + (d - r)) (by linarith)]
    have e2 : r + ((w - a) + (d - r) - (w - a)) = d := by ring
    rw [e2]
    exact δd
  have em : σ (w - a) = β w := by
    rw [σL (w - a) le_rfl]
    have e2 : a + (w - a) = w := by ring
    rw [e2]
  have hm : σ (w - a) ∉ α '' Set.Icc k l := by
    rintro ⟨s, hs, e⟩
    have hAw : β w ∈ A := by
      rw [← em, ← e]
      exact αm s hs
    exact hno' (β w) hAw hwB hwC
  obtain ⟨J, hJ, hJs⟩ := bypass σc σi αc αi (show (0:ℝ) ≤ w - a by linarith)
    (show w - a ≤ (w - a) + (d - r) by linarith)
    ⟨k, Set.left_mem_Icc.2 hkl.le, αk.trans e0.symm⟩
    ⟨l, Set.right_mem_Icc.2 hkl.le, αl.trans e1.symm⟩ hm
  refine hn J hJ ?_
  intro p hp
  rcases hJs hp with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
  · have s1 := hs.1
    have s2 := hs.2
    rw [← e]
    rcases le_total s (w - a) with h1 | h1
    · rw [σL s h1]
      exact Or.inl (Or.inr (βm _ ⟨by linarith, by linarith⟩))
    · rw [σR s h1]
      exact Or.inr (δm _ ⟨by linarith, by linarith⟩)
  · rw [← e]
    exact Or.inl (Or.inl (αm s hs))

lemma helly : ∀ (n : ℕ) (A : Fin (n + 1) → Set ℂ),
    (∀ i, ArcwiseConnected (A i)) → (∀ i j, (A i ∩ A j).Nonempty) →
    (∀ i j k, NoJ (A i ∪ A j ∪ A k)) → ∃ p, ∀ i, p ∈ A i := by
  intro n
  induction n with
  | zero =>
    intro A _ hp _
    obtain ⟨p, h, _⟩ := hp (Fin.last 0) (Fin.last 0)
    refine ⟨p, fun i => ?_⟩
    have hi : i = Fin.last 0 := by
      have h2 := i.isLt
      apply Fin.ext
      show i.1 = 0
      omega
    rw [hi]
    exact h
  | succ n ih =>
    intro A hA hp hn
    have h1 : ∀ i : Fin (n + 1),
        ArcwiseConnected (A i.castSucc ∩ A (Fin.last (n + 1))) := by
      intro i
      exact inter_arc (hA _) (hA _)
        (NoJ_mono (fun x hx => Or.inl hx)
          (hn i.castSucc (Fin.last (n + 1)) (Fin.last (n + 1))))
    have h2 : ∀ i j : Fin (n + 1),
        ((A i.castSucc ∩ A (Fin.last (n + 1))) ∩
          (A j.castSucc ∩ A (Fin.last (n + 1)))).Nonempty := by
      intro i j
      obtain ⟨p, pa, pb, pc⟩ := triple (hA i.castSucc) (hA j.castSucc)
        (hA (Fin.last (n + 1))) (hn _ _ _) (hp _ _) (hp _ _) (hp _ _)
      exact ⟨p, ⟨pa, pc⟩, ⟨pb, pc⟩⟩
    have h3 : ∀ i j k : Fin (n + 1),
        NoJ ((A i.castSucc ∩ A (Fin.last (n + 1))) ∪
          (A j.castSucc ∩ A (Fin.last (n + 1))) ∪
          (A k.castSucc ∩ A (Fin.last (n + 1)))) := by
      intro i j k
      refine NoJ_mono ?_ (hn i.castSucc j.castSucc k.castSucc)
      rintro x ((h | h) | h)
      · exact Or.inl (Or.inl h.1)
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.1
    obtain ⟨p, hq⟩ := ih (fun i => A i.castSucc ∩ A (Fin.last (n + 1))) h1 h2 h3
    have hq' : ∀ i : Fin (n + 1), p ∈ A i.castSucc ∩ A (Fin.last (n + 1)) := hq
    refine ⟨p, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (hq' (Fin.last n)).2
    · exact (hq' j).1

theorem main : Hypothesis → Result := by
  intro hyp n A hA hp hno
  by_contra hns
  refine hno (helly n A hA hp ?_)
  intro i j k J hJ hsub
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hs⟩ := hyp J hJ
  exact hns ⟨i, j, k, a, hsub ha, b, hsub hb, c, hsub hc, d, hsub hd, hs⟩

lemma arc_image {F : ℝ → ℂ} (hF : Continuous F) {u v : ℝ}
    (hi : Set.InjOn F (Set.Icc u v)) : ArcwiseConnected (F '' Set.Icc u v) := by
  rintro x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩ hne
  have s1 := hs.1
  have s2 := hs.2
  have t1 := ht.1
  have t2 := ht.2
  rcases lt_trichotomy s t with h | h | h
  · exact ⟨F, s, t, h, hF.continuousOn, hi.mono (Set.Icc_subset_Icc s1 t2), rfl, rfl,
      fun r hr => ⟨r, ⟨s1.trans hr.1, hr.2.trans t2⟩, rfl⟩⟩
  · exact (hne (by rw [h])).elim
  · have mt : ∀ r ∈ Set.Icc (-s) (-t), -r ∈ Set.Icc u v := by
      intro r hr
      have r1 := hr.1
      have r2 := hr.2
      exact ⟨by linarith, by linarith⟩
    refine ⟨fun r => F (-r), -s, -t, by linarith,
      (hF.comp continuous_neg).continuousOn, ?_, by simp, by simp, ?_⟩
    · intro r hr q hq e
      have e' : F (-r) = F (-q) := e
      have := hi (mt r hr) (mt q hq) e'
      linarith
    · intro r hr
      exact ⟨-r, mt r hr, rfl⟩

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Hypothesis
  rintro J ⟨γ, hγ, hinj, rfl⟩
  haveI : Fact ((0:ℝ) < 4) := ⟨by norm_num⟩
  have h4 : (4:ℝ) ≠ 0 := by norm_num
  obtain ⟨e⟩ : Nonempty (AddCircle (4:ℝ) ≃ₜ Circle) := ⟨AddCircle.homeomorphCircle h4⟩
  have hq : Continuous (fun t : ℝ => (t : AddCircle (4:ℝ))) := by
    first
      | exact AddCircle.continuous_mk' (4:ℝ)
      | exact continuous_quotient_mk'
      | exact QuotientAddGroup.continuous_mk
      | exact continuous_coinduced_rng
      | fun_prop
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, ∀ t : ℝ, F t = γ (e (t : AddCircle (4:ℝ))) :=
    ⟨fun t : ℝ => γ (e (t : AddCircle (4:ℝ))), fun _ => rfl⟩
  have Fc : Continuous F := by
    have hfun : F = fun t : ℝ => γ (e (t : AddCircle (4:ℝ))) := funext hF
    rw [hfun]
    exact hγ.comp (e.continuous.comp hq)
  have Fi : ∀ u s t : ℝ, u ≤ s → s < u + 4 → u ≤ t → t < u + 4 → F s = F t → s = t := by
    intro u s t h1 h2 h3 h4' h
    have h' : γ (e (s : AddCircle (4:ℝ))) = γ (e (t : AddCircle (4:ℝ))) :=
      (hF s).symm.trans (h.trans (hF t))
    have h5 : (s : AddCircle (4:ℝ)) = (t : AddCircle (4:ℝ)) := e.injective (hinj h')
    have ms : s ∈ Set.Ico u (u + 4) := ⟨h1, h2⟩
    have mt : t ∈ Set.Ico u (u + 4) := ⟨h3, h4'⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (4:ℝ)) (a := u) ms mt).1 h5
  have hper : F 4 = F 0 := by
    have h5 : ((4:ℝ) : AddCircle (4:ℝ)) = ((0:ℝ) : AddCircle (4:ℝ)) := by
      first
        | exact AddCircle.coe_period (4:ℝ)
        | (rw [AddCircle.coe_period]; rfl)
        | simp
    exact (hF 4).trans ((congrArg (fun z => γ (e z)) h5).trans (hF 0).symm)
  obtain ⟨A0, hA0⟩ : ∃ S : Set ℂ, S = F '' Set.Icc (0:ℝ) 1 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ S : Set ℂ, S = F '' Set.Icc (1:ℝ) 2 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ S : Set ℂ, S = F '' Set.Icc (2:ℝ) 4 := ⟨_, rfl⟩
  have q00 : F 0 ∈ A0 := by
    rw [hA0]; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have q10 : F 1 ∈ A0 := by
    rw [hA0]; exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have q11 : F 1 ∈ A1 := by
    rw [hA1]; exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have q21 : F 2 ∈ A1 := by
    rw [hA1]; exact ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have q22 : F 2 ∈ A2 := by
    rw [hA2]; exact ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have q02 : F 0 ∈ A2 := by
    rw [hA2]; exact ⟨4, ⟨by norm_num, by norm_num⟩, hper⟩
  have c0 : ArcwiseConnected A0 := by
    rw [hA0]
    refine arc_image Fc ?_
    intro s hs t ht h
    have s1 := hs.1
    have s2 := hs.2
    have t1 := ht.1
    have t2 := ht.2
    exact Fi 0 s t (by linarith) (by linarith) (by linarith) (by linarith) h
  have c1 : ArcwiseConnected A1 := by
    rw [hA1]
    refine arc_image Fc ?_
    intro s hs t ht h
    have s1 := hs.1
    have s2 := hs.2
    have t1 := ht.1
    have t2 := ht.2
    exact Fi 1 s t (by linarith) (by linarith) (by linarith) (by linarith) h
  have c2 : ArcwiseConnected A2 := by
    rw [hA2]
    refine arc_image Fc ?_
    intro s hs t ht h
    have s1 := hs.1
    have s2 := hs.2
    have t1 := ht.1
    have t2 := ht.2
    exact Fi 2 s t (by linarith) (by linarith) (by linarith) (by linarith) h
  obtain ⟨A, i0, i1, i2, h0, h1, h2, hA⟩ : ∃ (A : Fin (2 + 1) → Set ℂ)
      (i0 i1 i2 : Fin (2 + 1)), A i0 = A0 ∧ A i1 = A1 ∧ A i2 = A2 ∧
      ∀ i, A i = A0 ∨ A i = A1 ∨ A i = A2 := by
    refine ⟨fun i => if i.1 = 0 then A0 else if i.1 = 1 then A1 else A2,
      ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · first
        | rfl
        | simp
    · first
        | rfl
        | simp
    · first
        | rfl
        | simp
    · intro i
      by_cases g0 : i.1 = 0
      · left
        exact if_pos g0
      · by_cases g1 : i.1 = 1
        · right
          left
          exact (if_neg g0).trans (if_pos g1)
        · right
          right
          exact (if_neg g0).trans (if_neg g1)
  have harc : ∀ i, ArcwiseConnected (A i) := by
    intro i
    rcases hA i with h | h | h
    · rw [h]; exact c0
    · rw [h]; exact c1
    · rw [h]; exact c2
  have hpair : ∀ i j, (A i ∩ A j).Nonempty := by
    intro i j
    rcases hA i with h | h | h
    · rcases hA j with h' | h' | h'
      · rw [h, h']; exact ⟨F 1, q10, q10⟩
      · rw [h, h']; exact ⟨F 1, q10, q11⟩
      · rw [h, h']; exact ⟨F 0, q00, q02⟩
    · rcases hA j with h' | h' | h'
      · rw [h, h']; exact ⟨F 1, q11, q10⟩
      · rw [h, h']; exact ⟨F 1, q11, q11⟩
      · rw [h, h']; exact ⟨F 2, q21, q22⟩
    · rcases hA j with h' | h' | h'
      · rw [h, h']; exact ⟨F 0, q02, q00⟩
      · rw [h, h']; exact ⟨F 2, q22, q21⟩
      · rw [h, h']; exact ⟨F 2, q22, q22⟩
  have hnone : ¬ ∃ p, ∀ i, p ∈ A i := by
    rintro ⟨p, hp⟩
    have p0 := hp i0
    have p1 := hp i1
    have p2 := hp i2
    rw [h0, hA0] at p0
    rw [h1, hA1] at p1
    rw [h2, hA2] at p2
    obtain ⟨s, hs, es⟩ := p0
    obtain ⟨t, ht, et⟩ := p1
    obtain ⟨r, hr, er⟩ := p2
    have s1 := hs.1
    have s2 := hs.2
    have t1 := ht.1
    have t2 := ht.2
    have r1 := hr.1
    have r2 := hr.2
    have k1 : s = t := Fi 0 s t (by linarith) (by linarith) (by linarith) (by linarith)
      (es.trans et.symm)
    have k2 : s = r := Fi 1 s r (by linarith) (by linarith) (by linarith) (by linarith)
      (es.trans er.symm)
    linarith
  have sub : ∀ i, ∀ x ∈ A i, x ∈ Set.range γ := by
    intro i x hx
    rcases hA i with h | h | h
    · rw [h, hA0] at hx
      obtain ⟨t, _, et⟩ := hx
      exact ⟨e (t : AddCircle (4:ℝ)), (hF t).symm.trans et⟩
    · rw [h, hA1] at hx
      obtain ⟨t, _, et⟩ := hx
      exact ⟨e (t : AddCircle (4:ℝ)), (hF t).symm.trans et⟩
    · rw [h, hA2] at hx
      obtain ⟨t, _, et⟩ := hx
      exact ⟨e (t : AddCircle (4:ℝ)), (hF t).symm.trans et⟩
  obtain ⟨i, j, k, a, ha, b, hb, c, hc, d, hd, hsq⟩ := hR 2 A harc hpair hnone
  have sub3 : ∀ x ∈ A i ∪ A j ∪ A k, x ∈ Set.range γ := by
    rintro x ((h | h) | h)
    · exact sub _ x h
    · exact sub _ x h
    · exact sub _ x h
  exact ⟨a, sub3 a ha, b, sub3 b hb, c, sub3 c hc, d, sub3 d hd, hsq⟩
