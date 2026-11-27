-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- There is a fixed radius `R > 0` such that every 6-coloring of the plane has,
inside every closed disk of radius `R`, two points at distance exactly 1 with
the same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (c : Plane → Fin 6) (p : Plane),
    ∃ x y : Plane, dist x p ≤ R ∧ dist y p ≤ R ∧ dist x y = 1 ∧ c x = c y

-- @@ Proof
/-- Colorings with no monochromatic unit pair inside the disk of radius `n` about `0`. -/
def goodSet (α : Type) (n : ℕ) : Set (Plane → α) :=
  ⋂ x : Plane, ⋂ y : Plane, ⋂ (_ : ‖x‖ ≤ (n : ℝ)), ⋂ (_ : ‖y‖ ≤ (n : ℝ)),
    ⋂ (_ : dist x y = 1), {c : Plane → α | c x ≠ c y}

theorem mem_goodSet {α : Type} (n : ℕ) (c : Plane → α) :
    c ∈ goodSet α n ↔
      ∀ x y : Plane, ‖x‖ ≤ (n : ℝ) → ‖y‖ ≤ (n : ℝ) → dist x y = 1 → c x ≠ c y := by
  simp only [goodSet, Set.mem_iInter, Set.mem_setOf_eq]

theorem key {α : Type} [Finite α]
    (h : ∀ c : Plane → α, ∃ x y : Plane, dist x y = 1 ∧ c x = c y) :
    ∃ n : ℕ, ∀ c : Plane → α, ∃ x y : Plane,
      ‖x‖ ≤ (n : ℝ) ∧ ‖y‖ ≤ (n : ℝ) ∧ dist x y = 1 ∧ c x = c y := by
  letI : TopologicalSpace α := ⊥
  haveI : DiscreteTopology α := ⟨rfl⟩
  haveI : CompactSpace α := ⟨Set.finite_univ.isCompact⟩
  by_contra hne
  push_neg at hne
  have hne_cl : ∀ x y : Plane, IsClosed {c : Plane → α | c x ≠ c y} := by
    intro x y
    have ho : IsOpen {c : Plane → α | c x = c y} := by
      have hset : {c : Plane → α | c x = c y} =
          ⋃ a : α, ((fun c : Plane → α => c x) ⁻¹' {a} ∩
            (fun c : Plane → α => c y) ⁻¹' {a}) := by
        ext c
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hc
          exact ⟨c x, rfl, hc.symm⟩
        · rintro ⟨a, h1, h2⟩
          rw [h1, h2]
      rw [hset]
      exact isOpen_iUnion fun a =>
        ((isOpen_discrete _).preimage (continuous_apply x)).inter
          ((isOpen_discrete _).preimage (continuous_apply y))
    exact ho.isClosed_compl
  have hcl : ∀ n, IsClosed (goodSet α n) := by
    intro n
    unfold goodSet
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => hne_cl x y
  have hdec : ∀ n, goodSet α (n + 1) ⊆ goodSet α n := by
    intro n c hc
    rw [mem_goodSet] at hc ⊢
    intro x y h1 h2 h3
    have hle : ((n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact hc x y (h1.trans hle) (h2.trans hle) h3
  have hnon : ∀ n, (goodSet α n).Nonempty := by
    intro n
    obtain ⟨c, hc⟩ := hne n
    refine ⟨c, ?_⟩
    rw [mem_goodSet]
    intro x y h1 h2 h3
    exact hc x y h1 h2 h3
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (goodSet α) hdec hnon (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hc
  obtain ⟨x, y, hd, he⟩ := h c
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  have hcn := (mem_goodSet n c).1 (hc n)
  exact hcn x y (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn) hd he

theorem main : Hypothesis → Result := by
  intro hH
  obtain ⟨n, hn⟩ := key (α := Fin 6) hH
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  intro c p
  obtain ⟨x, y, hx, hy, hd, he⟩ := hn (fun z => c (z + p))
  have e1 : dist (x + p) p = ‖x‖ := by
    rw [dist_eq_norm]; simp
  have e2 : dist (y + p) p = ‖y‖ := by
    rw [dist_eq_norm]; simp
  have e3 : dist (x + p) (y + p) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  refine ⟨x + p, y + p, ?_, ?_, ?_, he⟩
  · rw [e1]; linarith
  · rw [e2]; linarith
  · rw [e3]; exact hd
