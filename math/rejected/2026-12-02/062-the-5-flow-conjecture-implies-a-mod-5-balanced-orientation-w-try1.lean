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
/-- Every finite bridgeless graph has an orientation with edge weights 1 or 2
whose net weighted outflow at every vertex is divisible by 5. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ g : V → V → ℤ,
      (∀ v w, ¬ G.Adj v w → g v w = 0) ∧
      (∀ v w, g v w = - g w v) ∧
      (∀ v w, G.Adj v w → g v w = 1 ∨ g v w = -1 ∨ g v w = 2 ∨ g v w = -2) ∧
      (∀ v, (5 : ℤ) ∣ ∑ w, g v w)

-- @@ Proof
/-- Representative of an integer modulo 5, shifted into a small window. -/
def rep5 (x : ℤ) : ℤ := if 2 < x then x - 5 else if x < -2 then x + 5 else x

lemma rep5_dvd (x : ℤ) : (5 : ℤ) ∣ rep5 x - x := by
  unfold rep5
  split_ifs <;> omega

lemma rep5_neg (x : ℤ) : rep5 (-x) = -(rep5 x) := by
  unfold rep5
  split_ifs <;> omega

lemma rep5_zero : rep5 0 = 0 := by
  unfold rep5
  split_ifs <;> omega

lemma rep5_vals (x : ℤ) (hx : x ≠ 0) (hb : -5 < x ∧ x < 5) :
    rep5 x = 1 ∨ rep5 x = -1 ∨ rep5 x = 2 ∨ rep5 x = -2 := by
  unfold rep5
  split_ifs <;> omega

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro V _ G hB
  have hf := hyp V G hB
  unfold HasNowhereZeroFlow at hf
  obtain ⟨f, h0, hanti, hval, hsum⟩ := hf
  refine ⟨fun v w => rep5 (f v w), ?_, ?_, ?_, ?_⟩
  · intro v w h
    show rep5 (f v w) = 0
    rw [h0 v w h]
    exact rep5_zero
  · intro v w
    show rep5 (f v w) = -(rep5 (f w v))
    rw [hanti v w]
    exact rep5_neg _
  · intro v w h
    show rep5 (f v w) = 1 ∨ rep5 (f v w) = -1 ∨ rep5 (f v w) = 2 ∨ rep5 (f v w) = -2
    obtain ⟨h1, h2⟩ := hval v w h
    have h2' : |f v w| < (5 : ℤ) := by exact_mod_cast h2
    exact rep5_vals (f v w) (abs_pos.mp h1) (abs_lt.mp h2')
  · intro v
    show (5 : ℤ) ∣ ∑ w, rep5 (f v w)
    have h : (5 : ℤ) ∣ ∑ w, (rep5 (f v w) - f v w) :=
      Finset.dvd_sum (fun w _ => rep5_dvd (f v w))
    rw [Finset.sum_sub_distrib, hsum v, sub_zero] at h
    exact h
