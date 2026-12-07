-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- In every assignment of two distinct colors out of eight to each point of the plane,
some two points at distance exactly 1 share a color. Equivalently, the unit distance
graph of the plane has no 2-fold coloring with 8 colors. -/
def Result : Prop :=
  ∀ f : Plane → Fin 8 × Fin 8, (∀ p, (f p).1 ≠ (f p).2) →
    ∃ x y : Plane, dist x y = 1 ∧
      ((f x).1 = (f y).1 ∨ (f x).1 = (f y).2 ∨ (f x).2 = (f y).1 ∨ (f x).2 = (f y).2)

-- @@ Proof
/-- The standard 6-coloring of the Kneser graph KG(8,2), applied to pairs. -/
def kneserColor (p : Fin 8 × Fin 8) : Fin 6 :=
  ⟨min (min p.1.val p.2.val) 5, by omega⟩

/-- Disjoint pairs receive different Kneser colors. -/
lemma kneser_proper (p q : Fin 8 × Fin 8) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (h1 : p.1 ≠ q.1) (h2 : p.1 ≠ q.2) (h3 : p.2 ≠ q.1) (h4 : p.2 ≠ q.2) :
    kneserColor p ≠ kneserColor q := by
  intro h
  have ha := p.1.isLt
  have hb := p.2.isLt
  have hc := q.1.isLt
  have hd := q.2.isLt
  simp only [kneserColor, Fin.ext_iff, Fin.val_mk] at h
  simp only [ne_eq, Fin.ext_iff] at hp hq h1 h2 h3 h4
  omega

theorem main : Hypothesis → Result := by
  intro hH f hf
  obtain ⟨x, y, hxy, hc⟩ := hH (fun p => kneserColor (f p))
  have hc' : kneserColor (f x) = kneserColor (f y) := hc
  refine ⟨x, y, hxy, ?_⟩
  by_contra hne
  push_neg at hne
  obtain ⟨h1, h2, h3, h4⟩ := hne
  exact kneser_proper (f x) (f y) (hf x) (hf y) h1 h2 h3 h4 hc'
