-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A graph on exactly 3192 vertices, regular of degree 56, with no triangle and in which
two distinct vertices never have two distinct common neighbours (so girth at least 5). -/
def Result : Prop :=
  ∃ (V : Type) (H : SimpleGraph V),
    Nat.card V = 3192 ∧
    (∀ w : V, (H.neighborSet w).ncard = 56) ∧
    (∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj c a) ∧
    (∀ u v x y : V, u ≠ v → H.Adj u x → H.Adj v x → H.Adj u y → H.Adj v y → x = y)

-- @@ Proof
open SimpleGraph

lemma no_tri {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ a := hca.ne
  have hcyc : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
    first
      | (simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff,
          h1, h2, h3, h1.symm, h2.symm, h3.symm]; done)
      | (simp_all [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff]; done)
      | (rw [Walk.cons_isCycle_iff]; aesop)
  first
    | (have h : G.girth ≤ 3 := hcyc.girth_le_length
       omega)
    | (have h := hcyc.girth_le_length
       rw [hg] at h
       revert h
       simp)

lemma no_sq {V : Type} {G : SimpleGraph V} (hg : G.girth = 5) {u v x y : V}
    (huv : u ≠ v) (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y)
    (hvy : G.Adj v y) : x = y := by
  by_contra hxy
  have e1 : u ≠ x := hux.ne
  have e2 : x ≠ v := hvx.ne.symm
  have e3 : v ≠ y := hvy.ne
  have e4 : u ≠ y := huy.ne
  have hcyc : (Walk.cons hux (Walk.cons hvx.symm (Walk.cons hvy
      (Walk.cons huy.symm Walk.nil)))).IsCycle := by
    first
      | (simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff, huv, hxy,
          e1, e2, e3, e4, huv.symm, Ne.symm hxy, e1.symm, e2.symm, e3.symm, e4.symm]; done)
      | (simp_all [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff]; done)
      | (rw [Walk.cons_isCycle_iff]; aesop)
  first
    | (have h : G.girth ≤ 4 := hcyc.girth_le_length
       omega)
    | (have h := hcyc.girth_le_length
       rw [hg] at h
       revert h
       simp)

lemma common_nbr {V : Type} {G : SimpleGraph V} (hd : G.diam = 2) {v w : V}
    (hne : v ≠ w) (hna : ¬ G.Adj v w) : ∃ c, G.Adj v c ∧ G.Adj w c := by
  have hed : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hr : G.Reachable v w := by
    rw [← SimpleGraph.edist_ne_top_iff_reachable]
    first
      | exact ne_top_of_le_ne_top hed G.edist_le_ediam
      | exact (lt_of_le_of_lt G.edist_le_ediam (lt_top_iff_ne_top.2 hed)).ne
  have hdist : G.dist v w ≤ G.diam := G.dist_le_diam hed
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hlen : p.length ≤ 2 := by omega
  clear hp hdist hr
  cases p with
  | nil => exact absurd rfl hne
  | cons h1 q =>
    cases q with
    | nil => exact absurd h1 hna
    | cons h2 r =>
      cases r with
      | nil => exact ⟨_, h1, h2.symm⟩
      | cons h3 s =>
        first
          | omega
          | (simp only [Walk.length_cons] at hlen; omega)
          | simp at hlen
          | (simp at hlen; omega)

def outerSet (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj] (v : Fin 3250) :
    Finset (Fin 3250) :=
  (insert v (G.neighborFinset v))ᶜ

lemma mem_outerSet (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj] (v x : Fin 3250) :
    x ∈ outerSet G v ↔ x ≠ v ∧ ¬ G.Adj v x := by
  first
    | (simp [outerSet]; done)
    | (unfold outerSet
       rw [Finset.mem_compl, Finset.mem_insert, mem_neighborFinset, not_or])

lemma card_outerSet (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (v : Fin 3250) : (outerSet G v).card = 3192 := by
  have hvN : v ∉ G.neighborFinset v := by simp
  have hN : (G.neighborFinset v).card = 57 := by
    rw [card_neighborFinset_eq_degree]
    exact hreg v
  have hI : (insert v (G.neighborFinset v)).card = 58 := by
    first
      | rw [Finset.card_insert_of_notMem hvN]
      | rw [Finset.card_insert_of_not_mem hvN]
      | rw [Finset.card_insert_eq_ite, if_neg hvN]
    rw [hN]
    all_goals norm_num
  unfold outerSet
  rw [Finset.card_compl, Fintype.card_fin, hI]
  all_goals norm_num

lemma build (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hg : G.girth = 5) (hd : G.diam = 2)
    (v : Fin 3250) : Result := by
  refine ⟨{x : Fin 3250 // x ∈ outerSet G v},
    G.comap (Subtype.val : {x : Fin 3250 // x ∈ outerSet G v} → Fin 3250),
    ?_, ?_, ?_, ?_⟩
  · first
      | (rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact card_outerSet G hreg v)
      | (simp [card_outerSet G hreg v]; done)
      | (simp [Nat.card_eq_fintype_card, card_outerSet G hreg v])
  · rintro ⟨w, hw⟩
    obtain ⟨hwv, hvw⟩ := (mem_outerSet G v w).1 hw
    obtain ⟨c, hvc, hwc⟩ := common_nbr hd (Ne.symm hwv) hvw
    have hcw : c ∈ G.neighborFinset w := by simp [hwc]
    have key : (Subtype.val '' ((G.comap
        (Subtype.val : {x : Fin 3250 // x ∈ outerSet G v} → Fin 3250)).neighborSet ⟨w, hw⟩))
        = (((G.neighborFinset w).erase c : Finset (Fin 3250)) : Set (Fin 3250)) := by
      ext x
      rw [Set.mem_image, Finset.mem_coe, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨⟨y, hy⟩, hadj, rfl⟩
        have hadj' : G.Adj w y := hadj
        refine ⟨?_, hadj'⟩
        intro hyc
        have hyc' : y = c := hyc
        have hyS := (mem_outerSet G v y).1 hy
        exact hyS.2 (by rw [hyc']; exact hvc)
      · rintro ⟨hxc, hwx⟩
        have hxS : x ∈ outerSet G v := by
          rw [mem_outerSet]
          refine ⟨?_, ?_⟩
          · intro hxv
            exact hvw (by rw [hxv] at hwx; exact hwx.symm)
          · intro hvx
            exact hxc (no_sq hg (Ne.symm hwv) hvx hwx hvc hwc)
        exact ⟨⟨x, hxS⟩, hwx, rfl⟩
    have h1 := Set.ncard_image_of_injective ((G.comap
        (Subtype.val : {x : Fin 3250 // x ∈ outerSet G v} → Fin 3250)).neighborSet ⟨w, hw⟩)
        Subtype.val_injective
    rw [key, Set.ncard_coe_finset, Finset.card_erase_of_mem hcw,
      card_neighborFinset_eq_degree, hreg w] at h1
    exact h1.symm.trans (by norm_num)
  · intro a b c h1 h2 h3
    exact no_tri hg (a := a.1) (b := b.1) (c := c.1) h1 h2 h3
  · intro a b x y hab h1 h2 h3 h4
    exact Subtype.ext (no_sq hg (u := a.1) (v := b.1) (x := x.1) (y := y.1)
      (fun h => hab (Subtype.ext h)) h1 h2 h3 h4)

theorem main : Hypothesis → Result := by
  rintro ⟨G, hdec, hreg, hg, hd⟩
  exact @build G hdec hreg hg hd 0
