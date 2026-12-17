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

/-- Smooth complete birational models of complete varieties in positive characteristic:
every integral `k`-scheme proper over a perfect field `k` of characteristic `p > 0`
receives a surjective `k`-morphism from a smooth, proper, integral `k`-scheme which is an
isomorphism over a nonempty open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          Function.Surjective f ∧
          ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

lemma surj_of_isIso_scheme {A B : Scheme.{0}} (g : A ⟶ B) [IsIso g] :
    Function.Surjective g := by
  intro b
  exact ⟨(inv g).base b, by
      have h := congrArg (fun φ : B ⟶ B => φ.base b) (IsIso.inv_hom_id g)
      exact h⟩

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX hprop
  haveI := hX
  haveI := hprop
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hf, hbir⟩ :=
    H k p hp hc X sX hX inferInstance inferInstance inferInstance
  obtain ⟨U, hU, hiso⟩ := hbir
  haveI := hf
  haveI := hiso
  -- properness of Y over k
  have hYp : IsProper sY := by
    rw [← hcomp]
    first
    | infer_instance
    | exact MorphismProperty.comp_mem @IsProper f sX hf hprop
  -- the image of f is closed
  have hcl : IsClosed (Set.range f) := by
    first
    | exact f.isClosedMap.isClosed_range
    | (have h := f.isClosedMap Set.univ isClosed_univ
       rwa [Set.image_univ] at h)
  -- the image of f contains U
  have hsub : (U : Set X) ⊆ Set.range f := by
    intro x hx
    have hx' : x ∈ Set.range U.ι := by
      first
      | (rw [Scheme.Opens.range_ι]; exact hx)
      | simpa using hx
    obtain ⟨u, rfl⟩ := hx'
    obtain ⟨v, hv⟩ := surj_of_isIso_scheme (morphismRestrict f U) u
    subst hv
    refine ⟨(f ⁻¹ᵁ U).ι v, ?_⟩
    have h := congrArg (fun φ => φ.base v) (morphismRestrict_ι f U)
    first
    | exact h.symm
    | simpa [Scheme.comp_base_apply] using h.symm
    | (simp only [Scheme.comp_base_apply] at h; exact h.symm)
  -- U is dense since X is irreducible
  have hdense : Dense (U : Set X) := U.isOpen.dense hU
  have hsurj : Function.Surjective f := by
    intro x
    exact hcl.closure_subset_iff.2 hsub (hdense x)
  exact ⟨Y, sY, f, hY, hsm, hYp, hcomp, hsurj, U, hU, hiso⟩
