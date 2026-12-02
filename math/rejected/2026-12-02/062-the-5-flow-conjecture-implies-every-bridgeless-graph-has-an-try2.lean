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
/-- An orientation of a bridgeless graph in which every cut is 4-balanced:
for every vertex set `S` (given by its indicator `S : V → Bool`), the number of
edges directed out of `S` is at most four times the number directed into `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ D : V → V → Bool,
      (∀ v w, D v w = true → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (D v w = true ∨ D w v = true)) ∧
      (∀ v w, D v w = true → D w v = false) ∧
      ∀ S : V → Bool,
        (Finset.univ.filter
            (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ D p.1 p.2 = true)).card ≤
          4 * (Finset.univ.filter
            (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ D p.2 p.1 = true)).card

-- @@ Proof
lemma pt_bound (a b : Bool) (x : ℤ) (hb : -5 < x) :
    (if a = true ∧ b = false ∧ decide (0 < x) = true then (1:ℤ) else 0)
      - 4 * (if a = true ∧ b = false ∧ decide (0 < -x) = true then (1:ℤ) else 0)
      ≤ (if a = true ∧ b = false then x else 0) := by
  cases a <;> cases b <;> simp <;> (try split_ifs) <;> omega

lemma cut_zero {V : Type} [Fintype V] (f : V → V → ℤ)
    (hanti : ∀ v w, f v w = - f w v) (hcons : ∀ v, ∑ w, f v w = 0) (S : V → Bool) :
    ∑ v, ∑ w, (if S v = true ∧ S w = false then f v w else 0) = 0 := by
  have hA : (∑ v, ∑ w, (if S v = true ∧ S w = true then f v w else 0)) = 0 := by
    have h : (∑ v, ∑ w, (if S v = true ∧ S w = true then f v w else 0))
        = -(∑ v, ∑ w, (if S v = true ∧ S w = true then f v w else 0)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [hanti v w]
      by_cases h1 : S v = true <;> by_cases h2 : S w = true <;> simp [h1, h2]
    linarith
  have hT : (∑ v, ∑ w, (if S v = true then f v w else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun v _ => ?_)
    by_cases h1 : S v = true
    · simp [h1, hcons v]
    · simp [h1]
  have hsplit : (∑ v, ∑ w, (if S v = true then f v w else 0))
      = (∑ v, ∑ w, (if S v = true ∧ S w = true then f v w else 0))
        + ∑ v, ∑ w, (if S v = true ∧ S w = false then f v w else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h1 : S v = true <;> by_cases h2 : S w = true <;> simp [h1, h2]
  linarith

lemma sum_bound {V : Type} [Fintype V] (o i g : V → V → ℤ)
    (h : ∀ v w, o v w - 4 * i v w ≤ g v w) (hg : ∑ v, ∑ w, g v w = 0) :
    ∑ v, ∑ w, o v w ≤ 4 * ∑ v, ∑ w, i v w := by
  have hle : ∑ v, ∑ w, (o v w - 4 * i v w) ≤ ∑ v, ∑ w, g v w :=
    Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => h v w))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hle
  linarith

lemma card_filter_eq {V : Type} [Fintype V] (P : V × V → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℤ) = ∑ v, ∑ w, (if P (v, w) then (1:ℤ) else 0) := by
  first
  | (rw [Finset.card_filter]; push_cast; rw [Fintype.sum_prod_type])
  | simp [Finset.card_filter, Fintype.sum_prod_type]

theorem main : Hypothesis → Result := by
  intro hyp V _ G hG
  obtain ⟨f, hf0, hanti, hbd, hcons⟩ := hyp V G hG
  have hb : ∀ v w, -5 < f v w := by
    intro v w
    by_cases hadj : G.Adj v w
    · have h := (hbd v w hadj).2
      have h2 := neg_abs_le (f v w)
      have h5 : ((5:ℕ):ℤ) = 5 := by norm_num
      linarith
    · rw [hf0 v w hadj]; norm_num
  refine ⟨fun v w => decide (0 < f v w), ?_, ?_, ?_, ?_⟩
  · intro v w h
    by_contra hn
    have h0 := hf0 v w hn
    have h' : decide (0 < f v w) = true := h
    rw [h0] at h'
    simp at h'
  · intro v w h
    have h0 := (hbd v w h).1
    have hw := hanti w v
    rcases lt_trichotomy (f v w) 0 with h1 | h1 | h1
    · right
      show decide (0 < f w v) = true
      simp only [decide_eq_true_eq]
      omega
    · rw [h1] at h0; simp at h0
    · left
      show decide (0 < f v w) = true
      simp only [decide_eq_true_eq]
      exact h1
  · intro v w h
    have h' : decide (0 < f v w) = true := h
    have hpos : 0 < f v w := by simpa using h'
    have hw := hanti w v
    show decide (0 < f w v) = false
    simp
    omega
  · intro S
    have hpt : ∀ v w,
        (if S v = true ∧ S w = false ∧ decide (0 < f v w) = true then (1:ℤ) else 0)
          - 4 * (if S v = true ∧ S w = false ∧ decide (0 < f w v) = true then (1:ℤ) else 0)
          ≤ (if S v = true ∧ S w = false then f v w else 0) := by
      intro v w
      rw [hanti w v]
      exact pt_bound (S v) (S w) (f v w) (hb v w)
    have hs := sum_bound _ _ _ hpt (cut_zero f hanti hcons S)
    have e1 := card_filter_eq
      (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ decide (0 < f p.1 p.2) = true)
    have e2 := card_filter_eq
      (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ decide (0 < f p.2 p.1) = true)
    have key : ((Finset.univ.filter (fun p : V × V =>
          S p.1 = true ∧ S p.2 = false ∧ decide (0 < f p.1 p.2) = true)).card : ℤ) ≤
        4 * ((Finset.univ.filter (fun p : V × V =>
          S p.1 = true ∧ S p.2 = false ∧ decide (0 < f p.2 p.1) = true)).card : ℤ) := by
      rw [e1, e2]
      exact hs
    exact_mod_cast key
