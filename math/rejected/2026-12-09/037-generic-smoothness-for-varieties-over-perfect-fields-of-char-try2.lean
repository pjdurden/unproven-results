-- @@ Hyp
open AlgebraicGeometry CategoryTheory

/-- A morphism `f : Y ⟶ X` is birational if it restricts to an isomorphism
over some nonempty open subset `U` of `X`. Here `X` and `Y` are integral, so
`U` and its preimage are automatically dense. -/
def IsBirationalMorphism {X Y : Scheme.{0}} (f : Y ⟶ X) : Prop :=
  ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)

/-- Resolution of singularities in positive characteristic, in every dimension.
Let `k` be a perfect field of characteristic `p > 0`, and let `X` be a variety
over `k`: an integral, separated scheme of finite type over `k`. Then there is
a smooth integral `k`-scheme `Y` and a proper birational `k`-morphism `Y ⟶ X`.
(The field must be perfect. Over an imperfect field the "smooth" version is
false: a variety whose function field is not separable over `k` has no smooth
birational model. The open problem over such fields asks for a regular `Y`.) -/
def Hypothesis : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          IsBirationalMorphism f

-- @@ Stmt
open AlgebraicGeometry CategoryTheory

/-- The smooth locus of a variety over a perfect field of characteristic `p > 0`
is dense: every nonempty open subset contains a nonempty open subset that is
smooth over `k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∀ V : X.Opens, (V : Set X).Nonempty →
        ∃ U : X.Opens, U ≤ V ∧ (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX hft hqc hsep V hV
  obtain ⟨Y, sY, f, hY, hsm, hcomm, hprop, hbir⟩ :=
    H k p hp hc X sX hX hft hqc hsep
  obtain ⟨U, hU, hiso⟩ := hbir
  haveI := hiso
  haveI : Smooth sY := hsm
  have hUs : Smooth (U.ι ≫ sX) := by
    have e : U.ι ≫ sX =
        inv (morphismRestrict f U) ≫ ((morphismRestrict f U ≫ U.ι) ≫ sX) := by
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [e, morphismRestrict_ι, Category.assoc, hcomm]
    first
    | infer_instance
    | exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso @Smooth _)
        (MorphismProperty.comp_mem _ _ _ (by infer_instance) hsm)
  haveI : IsIntegral X := hX
  haveI : IrreducibleSpace X := inferInstance
  refine ⟨U ⊓ V, inf_le_right, ?_, ?_⟩
  · have h := nonempty_preirreducible_inter U.isOpen V.isOpen hU hV
    simpa using h
  · have e : (U ⊓ V).ι ≫ sX =
        X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ U.ι ≫ sX := by
      rw [← Category.assoc, Scheme.homOfLE_ι]
    rw [e]
    haveI := hUs
    first
    | infer_instance
    | exact MorphismProperty.comp_mem _ _ _ (by infer_instance) hUs
