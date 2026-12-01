-- @@ Hyp
/-- A simple graph is bridgeless if no edge is a bridge: deleting any edge leaves
its two endpoints still connected. -/
def IsBridgeless {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v

/-- A nowhere-zero `k`-flow on a finite graph `G`. It is an integer-valued function `f`
on ordered vertex pairs with these properties:
* `f` vanishes off the edges.
* `f` is antisymmetric, so `f v w` is the flow along the edge in the direction `v → w`.
  This is the same as fixing an orientation and allowing integer values.
* Every edge carries a nonzero value with absolute value less than `k`.
* Flow is conserved at every vertex: the net outflow is zero. -/
def HasNowhereZeroFlow {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → V → ℤ,
    (∀ v w, ¬ G.Adj v w → f v w = 0) ∧
    (∀ v w, f v w = - f w v) ∧
    (∀ v w, G.Adj v w → 0 < |f v w| ∧ |f v w| < (k : ℤ)) ∧
    (∀ v, ∑ w, f v w = 0)

/-- Tutte's 5-flow conjecture: every finite bridgeless graph has a nowhere-zero 5-flow.
Stating it for simple graphs is equivalent to the multigraph version. Subdividing
parallel edges and loops keeps a graph bridgeless, and it gives a one-to-one
correspondence between nowhere-zero flows. -/
def Hypothesis : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsBridgeless G → HasNowhereZeroFlow G 5

-- @@ Stmt
/-- Every finite graph without isolated vertices has an antisymmetric edge labelling
with values in `±1, ..., ±4` such that every vertex has nonzero net outflow of
absolute value at most `4`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ v, ∃ w, G.Adj v w) →
    ∃ f : V → V → ℤ,
      (∀ v w, ¬ G.Adj v w → f v w = 0) ∧
      (∀ v w, f v w = - f w v) ∧
      (∀ v w, G.Adj v w → 0 < |f v w| ∧ |f v w| < 5) ∧
      (∀ v, 0 < |∑ w, f v w| ∧ |∑ w, f v w| < 5)

-- @@ Proof
/-- Adjacency in the cone over `G`: the apex `none` is joined to every vertex. -/
def coneAdj {V : Type} (G : SimpleGraph V) : Option V → Option V → Prop
  | some u, some v => G.Adj u v
  | none, some _ => True
  | some _, none => True
  | none, none => False

/-- The cone over `G`. -/
def cone {V : Type} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj := coneAdj G
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact h
    · exact trivial
    · exact trivial
    · rename_i x y
      exact (show G.Adj x y from h).symm⟩
  loopless := ⟨by
    intro a h
    cases a
    · exact h
    · rename_i x
      exact (G.ne_of_adj (show G.Adj x x from h)) rfl⟩

theorem cone_adj_some {V : Type} (G : SimpleGraph V) {u v : V} :
    (cone G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

theorem cone_adj_none_some {V : Type} (G : SimpleGraph V) (v : V) :
    (cone G).Adj none (some v) := trivial

theorem cone_adj_some_none {V : Type} (G : SimpleGraph V) (v : V) :
    (cone G).Adj (some v) none := trivial

theorem cone_not_adj_none {V : Type} (G : SimpleGraph V) :
    ¬ (cone G).Adj none none := fun h => h

theorem del_adj {W : Type} (H : SimpleGraph W) {a b x y : W} (h : H.Adj x y)
    (hne : s(x, y) ≠ s(a, b)) : (H.deleteEdges {s(a, b)}).Adj x y := by
  rw [SimpleGraph.deleteEdges_adj]
  exact ⟨h, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩

theorem cone_bridgeless {V : Type} (G : SimpleGraph V) (hdeg : ∀ v, ∃ w, G.Adj v w) :
    IsBridgeless (cone G) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => exact absurd hab (cone_not_adj_none G)
    | some v =>
      obtain ⟨w, hvw⟩ := hdeg v
      have hwv : w ≠ v := (G.ne_of_adj hvw).symm
      have h1 : ((cone G).deleteEdges {s(none, some v)}).Adj none (some w) :=
        del_adj _ (cone_adj_none_some G w) (by simp [hwv])
      have h2 : ((cone G).deleteEdges {s(none, some v)}).Adj (some w) (some v) :=
        del_adj _ ((cone_adj_some G).mpr hvw.symm) (by simp)
      exact h1.reachable.trans h2.reachable
  | some u =>
    cases b with
    | none =>
      obtain ⟨w, huw⟩ := hdeg u
      have hwu : w ≠ u := (G.ne_of_adj huw).symm
      have h1 : ((cone G).deleteEdges {s(some u, none)}).Adj (some u) (some w) :=
        del_adj _ ((cone_adj_some G).mpr huw) (by simp)
      have h2 : ((cone G).deleteEdges {s(some u, none)}).Adj (some w) none :=
        del_adj _ (cone_adj_some_none G w) (by simp [hwu])
      exact h1.reachable.trans h2.reachable
    | some v =>
      have h1 : ((cone G).deleteEdges {s(some u, some v)}).Adj (some u) none :=
        del_adj _ (cone_adj_some_none G u) (by simp)
      have h2 : ((cone G).deleteEdges {s(some u, some v)}).Adj none (some v) :=
        del_adj _ (cone_adj_none_some G v) (by simp)
      exact h1.reachable.trans h2.reachable

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro V _ G hdeg
  obtain ⟨F, hF0, hFanti, hFb, hFc⟩ := hyp (Option V) (cone G) (cone_bridgeless G hdeg)
  refine ⟨fun u v => F (some u) (some v), ?_, ?_, ?_, ?_⟩
  · intro u v h
    exact hF0 _ _ h
  · intro u v
    exact hFanti _ _
  · intro u v h
    obtain ⟨h1, h2⟩ := hFb _ _ ((cone_adj_some G).mpr h)
    show 0 < |F (some u) (some v)| ∧ |F (some u) (some v)| < 5
    exact ⟨h1, by exact_mod_cast h2⟩
  · intro u
    have hc := hFc (some u)
    rw [Fintype.sum_option] at hc
    have hsum : (∑ w, F (some u) (some w)) = - F (some u) none := by linarith
    obtain ⟨h1, h2⟩ := hFb _ _ (cone_adj_some_none G u)
    show 0 < |∑ w, F (some u) (some w)| ∧ |∑ w, F (some u) (some w)| < 5
    rw [hsum, abs_neg]
    exact ⟨h1, by exact_mod_cast h2⟩
