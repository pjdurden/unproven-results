-- @@ Hyp
open Topology Topology.RelCWComplex

/-- A space is aspherical if every homotopy group `π_n` with `n ≥ 2` is trivial at every basepoint. -/
def IsAsphericalSpace (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ y : Y, Subsingleton (HomotopyGroup (Fin n) Y y)

/-- Whitehead's asphericity conjecture (1941): every connected subcomplex of a
connected aspherical CW complex of dimension at most 2 is aspherical. -/
def Hypothesis : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    -- `C` has dimension at most 2: no cells of dimension greater than 2
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Stmt
open Topology Topology.RelCWComplex

/-- The subcomplex `F` consists of finitely many cells. -/
def HasFinitelyManyCells {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (F : Subcomplex C) : Prop :=
  Set.Finite {p : (Σ n : ℕ, RelCWComplex.cell C n) | p.2 ∈ F.I p.1}

/-- `Z` is a retract of some subcomplex of some connected aspherical CW complex
of dimension at most 2. -/
def IsRetractInAspherical (Z : Type) [TopologicalSpace Z] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (D : Set Y) (_ : CWComplex D),
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell D n)) ∧
    IsConnected D ∧
    IsAsphericalSpace D ∧
    ∃ (G : Subcomplex D) (i : C(Z, G.carrier)) (r : C(G.carrier, Z)), ∀ z : Z, r (i z) = z

/-- If every finite subcomplex contained in `E` is a retract of a subcomplex of some
connected aspherical 2-complex (depending on the finite piece), then `E` is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (E : Subcomplex C),
    (∀ F : Subcomplex C, HasFinitelyManyCells F → F.carrier ⊆ E.carrier →
      IsRetractInAspherical F.carrier) →
    IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

section Homotopy

lemma homotopicRel_postcomp {A Y Z : Type} [TopologicalSpace A] [TopologicalSpace Y]
    [TopologicalSpace Z] {f g : C(A, Y)} {S : Set A} (h : f.HomotopicRel g S) (k : C(Y, Z)) :
    (k.comp f).HomotopicRel (k.comp g) S :=
  h.comp_continuousMap k

lemma homotopicRel_of_aspherical {Y : Type} [TopologicalSpace Y] (h : IsAsphericalSpace Y)
    {n : ℕ} (hn : 2 ≤ n) (y : Y) (f g : C(Fin n → unitInterval, Y))
    (hf : ∀ t ∈ Cube.boundary (Fin n), f t = y)
    (hg : ∀ t ∈ Cube.boundary (Fin n), g t = y) :
    f.HomotopicRel g (Cube.boundary (Fin n)) := by
  let f' : GenLoop (Fin n) Y y := ⟨f, hf⟩
  let g' : GenLoop (Fin n) Y y := ⟨g, hg⟩
  have e := @Subsingleton.elim (HomotopyGroup (Fin n) Y y) (h n hn y)
    (Quotient.mk _ f') (Quotient.mk _ g')
  have q := Quotient.exact e
  exact q

lemma isAspherical_of {Y : Type} [TopologicalSpace Y]
    (h : ∀ n : ℕ, 2 ≤ n → ∀ y : Y, ∀ f g : C(Fin n → unitInterval, Y),
      (∀ t ∈ Cube.boundary (Fin n), f t = y) →
      (∀ t ∈ Cube.boundary (Fin n), g t = y) →
      f.HomotopicRel g (Cube.boundary (Fin n))) : IsAsphericalSpace Y := by
  intro n hn y
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, hf⟩ := Quotient.exists_rep a
  obtain ⟨g, hg⟩ := Quotient.exists_rep b
  have q := h n hn y f.1 g.1 f.2 g.2
  have e : Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) f
      = Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) g := Quotient.sound q
  exact hf.symm.trans (e.trans hg)

lemma homotopicRel_of_lift {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (hZ : IsAsphericalSpace Z) {n : ℕ} (hn : 2 ≤ n) (z : Z)
    (f g : C(Fin n → unitInterval, Y)) (f' g' : C(Fin n → unitInterval, Z)) (r : C(Z, Y))
    (hf : ∀ t, r (f' t) = f t) (hg : ∀ t, r (g' t) = g t)
    (hf' : ∀ t ∈ Cube.boundary (Fin n), f' t = z)
    (hg' : ∀ t ∈ Cube.boundary (Fin n), g' t = z) :
    f.HomotopicRel g (Cube.boundary (Fin n)) := by
  have h := homotopicRel_postcomp (homotopicRel_of_aspherical hZ hn z f' g' hf' hg') r
  have ef : r.comp f' = f := ContinuousMap.ext hf
  have eg : r.comp g' = g := ContinuousMap.ext hg
  rw [ef, eg] at h
  exact h

lemma zero_mem_boundary {n : ℕ} (hn : 2 ≤ n) :
    (fun _ => 0 : Fin n → unitInterval) ∈ Cube.boundary (Fin n) :=
  ⟨⟨0, by omega⟩, Or.inl rfl⟩

lemma homotopicRel_of_subset {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (hA : IsAsphericalSpace A) {n : ℕ} (hn : 2 ≤ n) (y : B)
    (f g : C(Fin n → unitInterval, B))
    (hf : ∀ t ∈ Cube.boundary (Fin n), f t = y)
    (hg : ∀ t ∈ Cube.boundary (Fin n), g t = y)
    (hfA : ∀ t, (f t).1 ∈ A) (hgA : ∀ t, (g t).1 ∈ A) :
    f.HomotopicRel g (Cube.boundary (Fin n)) := by
  have hy : y.1 ∈ A := by
    have h := hfA (fun _ => 0)
    rw [hf _ (zero_mem_boundary hn)] at h
    exact h
  have hf1 : ∀ t ∈ Cube.boundary (Fin n), (f t).1 = y.1 := by
    intro t ht
    rw [hf t ht]
  have hg1 : ∀ t ∈ Cube.boundary (Fin n), (g t).1 = y.1 := by
    intro t ht
    rw [hg t ht]
  exact homotopicRel_of_lift hA hn ⟨y.1, hy⟩ f g
    ⟨fun t => ⟨(f t).1, hfA t⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
    ⟨fun t => ⟨(g t).1, hgA t⟩, (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
    ⟨fun a => ⟨a.1, hAB a.2⟩, continuous_subtype_val.subtype_mk _⟩
    (fun t => rfl) (fun t => rfl)
    (fun t ht => Subtype.ext (hf1 t ht))
    (fun t ht => Subtype.ext (hg1 t ht))

lemma mem_component {X : Type} [TopologicalSpace X] {B : Set X} {n : ℕ} (hn : 2 ≤ n) (y : B)
    (f : C(Fin n → unitInterval, B))
    (hf : ∀ t ∈ Cube.boundary (Fin n), f t = y) (t : Fin n → unitInterval) :
    (f t).1 ∈ connectedComponentIn B y.1 := by
  have hc : IsPreconnected (Set.range (fun s : Fin n → unitInterval => (f s).1)) :=
    isPreconnected_range (continuous_subtype_val.comp f.continuous)
  have hy : y.1 ∈ Set.range (fun s : Fin n → unitInterval => (f s).1) :=
    ⟨fun _ => 0, congrArg Subtype.val (hf _ (zero_mem_boundary hn))⟩
  have hB : Set.range (fun s : Fin n → unitInterval => (f s).1) ⊆ B := by
    rintro _ ⟨s, rfl⟩
    exact (f s).2
  exact hc.subset_connectedComponentIn hy hB ⟨t, rfl⟩

end Homotopy

section Cells

variable {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- All cells of the complex, of all dimensions. -/
abbrev Cells := Σ n : ℕ, RelCWComplex.cell C n

/-- The union of the open cells in a set of cells. -/
def cellUnion (S : Set (Cells C)) : Set X :=
  {x | ∃ p ∈ S, x ∈ openCell (C := C) p.1 p.2}

/-- A set of cells whose union contains the closed cells it indexes. -/
def IsGood (S : Set (Cells C)) : Prop :=
  ∀ p ∈ S, ∀ x ∈ closedCell (C := C) p.1 p.2, x ∈ cellUnion C S

omit [T2Space X] in
lemma mem_closed_of_open {p : Cells C} {x : X} (hx : x ∈ openCell (C := C) p.1 p.2) :
    x ∈ closedCell (C := C) p.1 p.2 := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨v, Metric.ball_subset_closedBall hv, rfl⟩

lemma isClosed_cell (p : Cells C) : IsClosed (closedCell (C := C) p.1 p.2) := by
  have h : IsCompact (closedCell (C := C) p.1 p.2) :=
    (isCompact_closedBall (0 : Fin p.1 → ℝ) 1).image_of_continuousOn
      (RelCWComplex.continuousOn p.1 p.2)
  exact h.isClosed

omit [T2Space X] in
lemma isPreconnected_cell (p : Cells C) : IsPreconnected (openCell (C := C) p.1 p.2) := by
  have h1 : IsPreconnected (Metric.ball (0 : Fin p.1 → ℝ) 1) :=
    (convex_ball _ _).isPreconnected
  exact h1.image _
    ((RelCWComplex.continuousOn p.1 p.2).mono Metric.ball_subset_closedBall)

omit [T2Space X] in
lemma cell_eq_of_mem {p q : Cells C} {x : X} (hp : x ∈ openCell (C := C) p.1 p.2)
    (hq : x ∈ openCell (C := C) q.1 q.2) : p = q := by
  by_contra hne
  have hd : Disjoint (openCell (C := C) p.1 p.2) (openCell (C := C) q.1 q.2) := by
    exact RelCWComplex.disjoint_openCell_of_ne hne
  exact Set.disjoint_left.1 hd hp hq

omit [T2Space X] in
lemma mem_complex {p : Cells C} {x : X} (hx : x ∈ openCell (C := C) p.1 p.2) : x ∈ C := by
  exact RelCWComplex.openCell_subset_complex p.1 p.2 hx

omit [T2Space X] in
lemma good_biUnion {T : Set (Cells C)} (hT : T.Finite)
    (h : ∀ p ∈ T, ∃ S : Set (Cells C), S.Finite ∧ IsGood C S ∧ p ∈ S) :
    ∃ S : Set (Cells C), S.Finite ∧ IsGood C S ∧ T ⊆ S := by
  choose! f hf using h
  refine ⟨⋃ p ∈ T, f p, hT.biUnion fun p hp => (hf p hp).1, ?_,
    fun p hp => Set.mem_biUnion hp (hf p hp).2.2⟩
  intro q hq x hx
  obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.1 hq
  obtain ⟨s, hs, hxs⟩ := (hf p hp).2.1 q hqp x hx
  exact ⟨s, Set.mem_biUnion hp hs, hxs⟩

/-- Every cell lies in a finite good set of cells. -/
lemma exists_good_cell : ∀ (n : ℕ) (j : RelCWComplex.cell C n),
    ∃ S : Set (Cells C), S.Finite ∧ IsGood C S ∧ (⟨n, j⟩ : Cells C) ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j
    obtain ⟨J, hJ⟩ := RelCWComplex.mapsTo (C := C) n j
    obtain ⟨T, hTd⟩ : ∃ T : Set (Cells C), ∀ p : Cells C, p ∈ T ↔ (p.1 < n ∧ p.2 ∈ J p.1) :=
      ⟨{p | p.1 < n ∧ p.2 ∈ J p.1}, fun _ => Iff.rfl⟩
    have hT : T.Finite := by
      have hU : (⋃ m ∈ Set.Iio n,
          ((fun i : RelCWComplex.cell C m => (⟨m, i⟩ : Cells C)) ''
            (J m : Set (RelCWComplex.cell C m)))).Finite :=
        (Set.finite_Iio n).biUnion fun m _ => (J m).finite_toSet.image _
      refine hU.subset ?_
      rintro ⟨m, i⟩ hp
      obtain ⟨hm, hi⟩ := (hTd _).1 hp
      exact Set.mem_iUnion₂.2 ⟨m, hm, ⟨i, Finset.mem_coe.2 hi, rfl⟩⟩
    obtain ⟨S, hS, hg, hTS⟩ :=
      good_biUnion C hT (fun p hp => ih p.1 ((hTd p).1 hp).1 p.2)
    refine ⟨insert (⟨n, j⟩ : Cells C) S, hS.insert _, ?_, Set.mem_insert _ _⟩
    intro p hp x hx
    rcases Set.mem_insert_iff.1 hp with rfl | hp
    · obtain ⟨v, hv, rfl⟩ := hx
      rcases (Metric.mem_closedBall.1 hv).lt_or_eq with h | h
      · exact ⟨⟨n, j⟩, Set.mem_insert _ _, ⟨v, Metric.mem_ball.2 h, rfl⟩⟩
      · have h1 := hJ (Metric.mem_sphere.2 h)
        simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, Set.mem_iUnion] at h1
        obtain ⟨m, hm, i, hi, h1⟩ := h1
        obtain ⟨q, hq, hxq⟩ := hg ⟨m, i⟩ (hTS ((hTd ⟨m, i⟩).2 ⟨hm, hi⟩)) _ h1
        exact ⟨q, Set.mem_insert_of_mem _ hq, hxq⟩
    · obtain ⟨q, hq, hxq⟩ := hg p hp x hx
      exact ⟨q, Set.mem_insert_of_mem _ hq, hxq⟩

/-- A compact set meets only finitely many open cells. -/
lemma finite_cells_meeting {K : Set X} (hK : IsCompact K) :
    Set.Finite {p : Cells C | ∃ x, x ∈ K ∧ x ∈ openCell (C := C) p.1 p.2} := by
  obtain ⟨T, hTd⟩ : ∃ T : Set (Cells C),
      T = {p : Cells C | ∃ x, x ∈ K ∧ x ∈ openCell (C := C) p.1 p.2} := ⟨_, rfl⟩
  rw [← hTd]
  have hT : ∀ p : T, ∃ x, x ∈ K ∧ x ∈ openCell (C := C) p.1.1 p.1.2 := by
    intro p
    have hp := p.2
    exact hTd.subset hp
  choose x hxK hxo using hT
  have hclosed : ∀ B : Set X, B ⊆ Set.range x → IsClosed B := by
    intro B hB
    have hBC : B ⊆ C := by
      intro y hy
      obtain ⟨p, rfl⟩ := hB hy
      exact mem_complex C (hxo p)
    have hc : ∀ (n : ℕ) (j : RelCWComplex.cell C n),
        IsClosed (B ∩ closedCell (C := C) n j) := by
      intro n j
      obtain ⟨S, hS, hg, hjS⟩ := exists_good_cell C n j
      have hfin : (x '' ((Subtype.val : T → Cells C) ⁻¹' S)).Finite :=
        (hS.preimage Subtype.val_injective.injOn).image x
      refine (hfin.subset ?_).isClosed
      rintro y ⟨hyB, hyc⟩
      obtain ⟨p, rfl⟩ := hB hyB
      obtain ⟨q, hq, hxq⟩ := hg ⟨n, j⟩ hjS _ hyc
      have e : p.1 = q := cell_eq_of_mem C (hxo p) hxq
      refine ⟨p, ?_, rfl⟩
      rw [Set.mem_preimage, e]
      exact hq
    exact (CWComplex.closed C B hBC).2 hc
  have hcover : K ⊆ ⋃ a : X, (Set.range x \ {a})ᶜ := by
    intro y _
    refine Set.mem_iUnion.2 ⟨y, ?_⟩
    rintro ⟨_, h⟩
    exact h (Set.mem_singleton y)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun a : X => (Set.range x \ {a})ᶜ)
    (fun a => (hclosed _ Set.sdiff_subset).isOpen_compl) hcover
  have hxt : ∀ p, x p ∈ t := by
    intro p
    obtain ⟨a, ha, hpa⟩ := Set.mem_iUnion₂.1 (ht (hxK p))
    have e : x p = a := by
      by_contra hne
      exact (Set.mem_compl_iff _ _).1 hpa ⟨Set.mem_range_self p, fun h => hne h⟩
    rw [e]
    exact ha
  have hinj : Function.Injective (fun p : T => (⟨x p, hxt p⟩ : {y // y ∈ t})) := by
    intro p q h
    have h' : x p = x q := congrArg Subtype.val h
    have hq : x p ∈ openCell (C := C) q.1.1 q.1.2 := by
      rw [h']
      exact hxo q
    exact Subtype.ext (cell_eq_of_mem C (hxo p) hq)
  have : Finite T := Finite.of_injective _ hinj
  exact Set.toFinite T

lemma exists_cell (E : Subcomplex C) {x : X} (hx : x ∈ E.carrier) :
    ∃ p : Cells C, p.2 ∈ E.I p.1 ∧ x ∈ openCell (C := C) p.1 p.2 := by
  have h := E.union'.symm.subset hx
  simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, Set.mem_iUnion] at h
  obtain ⟨n, ⟨j, hj⟩, h⟩ := h
  exact ⟨⟨n, j⟩, hj, h⟩

lemma open_mem_sub (E : Subcomplex C) {p : Cells C} (hp : p.2 ∈ E.I p.1) {x : X}
    (hx : x ∈ openCell (C := C) p.1 p.2) : x ∈ E.carrier := by
  refine E.union'.subset (Set.mem_union_right _ ?_)
  exact Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion.2 ⟨⟨p.2, hp⟩, hx⟩⟩

lemma closed_mem_sub (E : Subcomplex C) {p : Cells C} (hp : p.2 ∈ E.I p.1) {x : X}
    (hx : x ∈ closedCell (C := C) p.1 p.2) : x ∈ E.carrier := by
  have hcl : closure (openCell (C := C) p.1 p.2) ⊆ E.carrier :=
    closure_minimal (fun y hy => open_mem_sub C E hp hy) E.closed'
  apply hcl
  obtain ⟨v, hv, rfl⟩ := hx
  have hb : closure (Metric.ball (0 : Fin p.1 → ℝ) 1) = Metric.closedBall 0 1 :=
    closure_ball _ one_ne_zero
  have hvb : v ∈ closure (Metric.ball (0 : Fin p.1 → ℝ) 1) := by
    rw [hb]
    exact hv
  exact ((RelCWComplex.continuousOn p.1 p.2 v hv).mono
    Metric.ball_subset_closedBall).mem_closure_image hvb

/-- The subcomplex spanned by a finite good set of cells. -/
def ofGood (S : Set (Cells C)) (hS : S.Finite) (hg : IsGood C S) : Subcomplex C where
  carrier := cellUnion C S
  I := fun n => {j | (⟨n, j⟩ : Cells C) ∈ S}
  closed' := by
    have e : cellUnion C S = ⋃ p ∈ S, closedCell (C := C) p.1 p.2 := by
      ext x
      constructor
      · rintro ⟨p, hp, hx⟩
        exact Set.mem_iUnion₂.2 ⟨p, hp, mem_closed_of_open C hx⟩
      · intro hx
        obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 hx
        exact hg p hp x hx
    rw [e]
    exact hS.isClosed_biUnion (fun p _ => isClosed_cell C p)
  union' := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, Set.mem_iUnion] at hx
      obtain ⟨n, ⟨j, hj⟩, hx⟩ := hx
      exact ⟨⟨n, j⟩, hj, hx⟩
    · rintro ⟨p, hp, hx⟩
      refine Set.mem_union_right _ ?_
      exact Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion.2 ⟨⟨p.2, hp⟩, hx⟩⟩

/-- A compact subset of a subcomplex `E` lies in a finite subcomplex contained in `E`. -/
lemma exists_finite_subcomplex (E : Subcomplex C) {K : Set X} (hK : IsCompact K)
    (hKE : K ⊆ E.carrier) :
    ∃ F : Subcomplex C, HasFinitelyManyCells F ∧ F.carrier ⊆ E.carrier ∧ K ⊆ F.carrier := by
  obtain ⟨S0, h0, hg0, hT0⟩ := good_biUnion C (finite_cells_meeting C hK)
    (fun p _ => exists_good_cell C p.1 p.2)
  obtain ⟨S, hSd⟩ : ∃ S : Set (Cells C), ∀ p : Cells C, p ∈ S ↔ (p ∈ S0 ∧ p.2 ∈ E.I p.1) :=
    ⟨{p | p ∈ S0 ∧ p.2 ∈ E.I p.1}, fun _ => Iff.rfl⟩
  have hS : S.Finite := h0.subset fun p hp => ((hSd p).1 hp).1
  have hg : IsGood C S := by
    intro p hp x hx
    obtain ⟨hp0, hpE⟩ := (hSd p).1 hp
    obtain ⟨q, hq, hxq⟩ := hg0 p hp0 x hx
    obtain ⟨q', hq', hxq'⟩ := exists_cell C E (closed_mem_sub C E hpE hx)
    have e : q = q' := cell_eq_of_mem C hxq hxq'
    have hqE : q.2 ∈ E.I q.1 := by
      rw [e]
      exact hq'
    exact ⟨q, (hSd q).2 ⟨hq, hqE⟩, hxq⟩
  refine ⟨ofGood C S hS hg, ?_, ?_, ?_⟩
  · unfold HasFinitelyManyCells
    exact hS.subset (fun p hp => hp)
  · rintro x ⟨p, hp, hx⟩
    exact open_mem_sub C E ((hSd p).1 hp).2 hx
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := exists_cell C E (hKE hx)
    have hp0 : p ∈ S0 := hT0 ⟨x, hx, hxp⟩
    exact ⟨p, (hSd p).2 ⟨hp0, hp⟩, hxp⟩

/-- Connected components of subcomplexes are subcomplexes. -/
lemma exists_component (G : Subcomplex C) (z : X) (hz : z ∈ G.carrier) :
    ∃ K : Subcomplex C, K.carrier = connectedComponentIn G.carrier z := by
  have hcl : IsClosed (connectedComponentIn G.carrier z) := by
    apply isClosed_of_closure_subset
    exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hz))
      (closure_minimal (connectedComponentIn_subset _ _) G.closed')
  refine ⟨{ carrier := connectedComponentIn G.carrier z
            I := fun n => {j | openCell (C := C) n j ⊆ connectedComponentIn G.carrier z}
            closed' := hcl
            union' := ?_ }, rfl⟩
  ext x
  constructor
  · intro hx
    simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, Set.mem_iUnion] at hx
    obtain ⟨n, ⟨j, hj⟩, hx⟩ := hx
    have hj' : openCell (C := C) n j ⊆ connectedComponentIn G.carrier z := hj
    exact hj' hx
  · intro hx
    obtain ⟨p, hp, hxp⟩ := exists_cell C G (connectedComponentIn_subset _ _ hx)
    have hsub : openCell (C := C) p.1 p.2 ⊆ connectedComponentIn G.carrier z := by
      intro w hw
      rw [connectedComponentIn_eq hx]
      exact (isPreconnected_cell C p).subset_connectedComponentIn hxp
        (fun u hu => open_mem_sub C G hp hu) hw
    refine Set.mem_union_right _ ?_
    exact Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion.2 ⟨⟨p.2, hsub⟩, hxp⟩⟩

end Cells

/-- Under the hypothesis, every subcomplex of a connected aspherical 2-complex, connected
or not, is aspherical. -/
lemma aspherical_subcomplex (hyp : Hypothesis) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (D : Set Y) [CWComplex D]
    (hdim : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell D n))
    (hconn : IsConnected D) (hasph : IsAsphericalSpace D) (G : Subcomplex D) :
    IsAsphericalSpace G.carrier := by
  refine isAspherical_of ?_
  intro n hn y f g hf hg
  obtain ⟨K, hK⟩ := exists_component D G y.1 y.2
  have hKc : IsConnected K.carrier := by
    rw [hK]
    exact ⟨⟨y.1, mem_connectedComponentIn y.2⟩, isPreconnected_connectedComponentIn⟩
  have hKa : IsAsphericalSpace K.carrier := hyp Y D hdim hconn hasph K hKc
  have hKG : K.carrier ⊆ G.carrier := by
    rw [hK]
    exact connectedComponentIn_subset _ _
  have h1 : ∀ t, (f t).1 ∈ K.carrier := by
    intro t
    rw [hK]
    exact mem_component hn y f hf t
  have h2 : ∀ t, (g t).1 ∈ K.carrier := by
    intro t
    rw [hK]
    exact mem_component hn y g hg t
  exact homotopicRel_of_subset hKG hKa hn y f g hf hg h1 h2

theorem main : Hypothesis → Result := by
  intro hyp X iX iT C iC E hE
  refine isAspherical_of ?_
  intro n hn y f g hf hg
  have hcomp : ∀ h : C(Fin n → unitInterval, E.carrier),
      IsCompact (Set.range (fun s : Fin n → unitInterval => (h s).1)) :=
    fun h => isCompact_range (continuous_subtype_val.comp h.continuous)
  have hsub : Set.range (fun s : Fin n → unitInterval => (f s).1) ∪
      Set.range (fun s : Fin n → unitInterval => (g s).1) ⊆ E.carrier := by
    rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact (f s).2
    · exact (g s).2
  obtain ⟨F, hFfin, hFE, hKF⟩ :=
    exists_finite_subcomplex C E ((hcomp f).union (hcomp g)) hsub
  obtain ⟨Y, iY, iYT, D, iD, hdim, hconn, hasph, G, i, r, hri⟩ := hE F hFfin hFE
  have hG : IsAsphericalSpace G.carrier :=
    aspherical_subcomplex hyp D hdim hconn hasph G
  have hFa : IsAsphericalSpace F.carrier := by
    refine isAspherical_of ?_
    intro m hm z u v hu hv
    have hu1 : ∀ t ∈ Cube.boundary (Fin m), i (u t) = i z := by
      intro t ht
      rw [hu t ht]
    have hv1 : ∀ t ∈ Cube.boundary (Fin m), i (v t) = i z := by
      intro t ht
      rw [hv t ht]
    exact homotopicRel_of_lift hG hm (i z) u v (i.comp u) (i.comp v) r
      (fun t => hri (u t)) (fun t => hri (v t)) hu1 hv1
  have hfF : ∀ t, (f t).1 ∈ F.carrier := by
    intro t
    exact hKF (Set.mem_union_left _ ⟨t, rfl⟩)
  have hgF : ∀ t, (g t).1 ∈ F.carrier := by
    intro t
    exact hKF (Set.mem_union_right _ ⟨t, rfl⟩)
  exact homotopicRel_of_subset hFE hFa hn y f g hf hg hfF hgF

/-- The result gives back the full conjecture, so it cannot be proved without it. -/
theorem reverse : Result → Hypothesis := by
  intro hres X iX iT C iC hdim hconn hasph E _
  exact hres X C E (fun F _ _ =>
    ⟨X, iX, iT, C, iC, hdim, hconn, hasph, F, ContinuousMap.id _, ContinuousMap.id _,
      fun _ => rfl⟩)
