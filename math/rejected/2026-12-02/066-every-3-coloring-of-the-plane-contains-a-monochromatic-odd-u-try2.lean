-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Every 3-coloring of the plane contains a closed walk of odd length m whose
steps all have length 1 and whose vertices all share one color. -/
def Result : Prop :=
  ∀ c : Plane → Fin 3, ∃ m : ℕ, Odd m ∧ ∃ p : ℕ → Plane,
    p m = p 0 ∧ (∀ i < m, dist (p i) (p (i + 1)) = 1) ∧
    ∀ i ≤ m, c (p i) = c (p 0)

-- @@ Proof
/-- Unit-distance graph restricted to pairs of the same color. -/
def monoGraph (c : Plane → Fin 3) : SimpleGraph Plane where
  Adj x y := dist x y = 1 ∧ c x = c y
  symm := ⟨fun x y h => ⟨by rw [_root_.dist_comm]; exact h.1, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    have h1 : dist x x = 1 := h.1
    rw [_root_.dist_self] at h1
    norm_num at h1⟩

lemma monoGraph_adj {c : Plane → Fin 3} {x y : Plane} :
    (monoGraph c).Adj x y ↔ dist x y = 1 ∧ c x = c y := Iff.rfl

/-- A chosen representative of the connected component of `x`. -/
def monoRep (c : Plane → Fin 3) (x : Plane) : Plane :=
  (Quotient.mk (monoGraph c).reachableSetoid x).out

lemma monoRep_reach (c : Plane → Fin 3) (x : Plane) :
    (monoGraph c).Reachable (monoRep c x) x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (monoGraph c).reachableSetoid x))

lemma monoRep_eq_of_adj {c : Plane → Fin 3} {x y : Plane}
    (h : (monoGraph c).Adj x y) : monoRep c x = monoRep c y := by
  unfold monoRep
  congr 1
  exact Quotient.sound h.reachable

/-- A fixed walk from the representative to `x`. -/
def monoWalk (c : Plane → Fin 3) (x : Plane) :
    (monoGraph c).Walk (monoRep c x) x :=
  Classical.choice (monoRep_reach c x)

/-- Parity of the chosen walk. -/
def parityCol (c : Plane → Fin 3) (x : Plane) : Fin 2 :=
  ⟨(monoWalk c x).length % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The combined 6-coloring. -/
def sixCol (c : Plane → Fin 3) (x : Plane) : Fin 6 :=
  ⟨(c x).val * 2 + (parityCol c x).val, by
    have := (c x).isLt; have := (parityCol c x).isLt; omega⟩

lemma closed_odd {c : Plane → Fin 3} {u : Plane} (w : (monoGraph c).Walk u u)
    (hw : w.length % 2 = 1) :
    ∃ m : ℕ, Odd m ∧ ∃ p : ℕ → Plane,
      p m = p 0 ∧ (∀ i < m, dist (p i) (p (i + 1)) = 1) ∧
      ∀ i ≤ m, c (p i) = c (p 0) := by
  have key : ∀ i, c (w.getVert i) = c u := by
    intro i
    induction i with
    | zero => rw [SimpleGraph.Walk.getVert_zero]
    | succ k ih =>
      by_cases hk : k < w.length
      · rw [← ih]
        exact ((monoGraph_adj.mp (w.adj_getVert_succ hk)).2).symm
      · rw [w.getVert_of_length_le (by omega)]
  refine ⟨w.length, Nat.odd_iff.mpr hw, w.getVert, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · intro i hi
    exact (monoGraph_adj.mp (w.adj_getVert_succ hi)).1
  · intro i _
    rw [SimpleGraph.Walk.getVert_zero]
    exact key i

theorem main : Hypothesis → Result := by
  intro H c
  obtain ⟨x, y, hxy, hc⟩ := H (sixCol c)
  have hv : (c x).val * 2 + (parityCol c x).val
      = (c y).val * 2 + (parityCol c y).val :=
    congrArg Fin.val hc
  have b1 := (parityCol c x).isLt
  have b2 := (parityCol c y).isLt
  have h1 : (c x).val = (c y).val := by omega
  have h2 : (parityCol c x).val = (parityCol c y).val := by omega
  have h3 : (monoWalk c x).length % 2 = (monoWalk c y).length % 2 := h2
  have adj : (monoGraph c).Adj x y := monoGraph_adj.mpr ⟨hxy, Fin.ext h1⟩
  have hr := monoRep_eq_of_adj adj
  apply closed_odd
    (((monoWalk c x).concat adj).append ((monoWalk c y).copy hr.symm rfl).reverse)
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
    SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy]
  omega

theorem reverse : Result → Hypothesis := by
  intro R c
  by_contra hne
  simp only [not_exists, not_and] at hne
  obtain ⟨m, hm, p, hp0, hd, hcol⟩ :=
    R (fun x => ⟨(c x).val / 2, by have := (c x).isLt; omega⟩)
  have half : ∀ i ≤ m, (c (p i)).val / 2 = (c (p 0)).val / 2 := fun i hi =>
    congrArg Fin.val (hcol i hi)
  have key : ∀ i ≤ m, (c (p i)).val % 2 = ((c (p 0)).val + i) % 2 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := half k (by omega)
      have h3 := half (k + 1) hk
      have h4 : (c (p k)).val ≠ (c (p (k + 1))).val := fun h =>
        hne _ _ (hd k (by omega)) (Fin.ext h)
      omega
  have := key m le_rfl
  rw [hp0] at this
  obtain ⟨k, hk⟩ := hm
  omega
