-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- `G` contains a cycle of length four as a subgraph, not necessarily induced. -/
def HasFourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- `G` contains a star with `n` leaves as a subgraph. -/
def HasStar {V : Type*} (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ v : V, ∃ S : Finset V, S.card = n ∧ ∀ w ∈ S, G.Adj v w

/-- Every red/blue colouring of the edges of the complete graph on `N` vertices
(red is `G`, blue is its complement) has a red 4-cycle or a blue star with `n` leaves. -/
def Arrows (N n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasFourCycle G ∨ HasStar n Gᶜ

/-- The Ramsey number of the 4-cycle versus the star with `n` leaves. -/
def ramseyC4Star (n : ℕ) : ℕ := sInf {N : ℕ | Arrows N n}

/-- The Ramsey number of the 4-cycle versus the star with 3193 leaves is 3251, and for
`n` from 3136 to 3192 the Ramsey number is `n + 57` or `n + 58`. -/
def Result : Prop :=
  ramseyC4Star 3193 = 3251 ∧
    ∀ n : ℕ, 3136 ≤ n → n ≤ 3192 →
      ramseyC4Star n = n + 57 ∨ ramseyC4Star n = n + 58

-- @@ Proof
open Classical in
/-- The finite set of neighbours of `v`. -/
def nbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => G.Adj v w)

theorem mem_nbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (v w : V) :
    w ∈ nbrs G v ↔ G.Adj v w := by
  simp [nbrs]

/-- Upper bound by counting paths of length two from one vertex. -/
theorem arrows_upper {N n : ℕ} (h1 : n + 58 ≤ N) (h2 : N ≤ 3306) : Arrows N n := by
  intro G
  by_contra h
  have hC : ¬ HasFourCycle G := fun hc => h (Or.inl hc)
  have hS : ¬ HasStar n Gᶜ := fun hs => h (Or.inr hs)
  have hdeg : ∀ v : Fin N, 58 ≤ (nbrs G v).card := by
    intro v
    have hB : (nbrs Gᶜ v).card < n := by
      by_contra hge
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (not_lt.mp hge)
      exact hS ⟨v, S, hScard, fun w hw => (mem_nbrs Gᶜ v w).mp (hSsub hw)⟩
    have hsub : (Finset.univ : Finset (Fin N)) ⊆
        insert v (nbrs G v ∪ nbrs Gᶜ v) := by
      intro w _
      by_cases hw : w = v
      · rw [hw]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        by_cases ha : G.Adj v w
        · exact Finset.mem_union_left _ ((mem_nbrs G v w).mpr ha)
        · exact Finset.mem_union_right _ ((mem_nbrs Gᶜ v w).mpr
            ((SimpleGraph.compl_adj _ _ _).mpr ⟨fun e => hw e.symm, ha⟩))
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_insert_le v (nbrs G v ∪ nbrs Gᶜ v)
    have c3 := Finset.card_union_le (nbrs G v) (nbrs Gᶜ v)
    rw [Finset.card_univ, Fintype.card_fin] at c1
    omega
  have hpos : 0 < N := by omega
  obtain ⟨v⟩ : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
  have hdisj : ∀ x ∈ nbrs G v, ∀ y ∈ nbrs G v, x ≠ y →
      Disjoint ((nbrs G x).erase v) ((nbrs G y).erase v) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have a1 := (mem_nbrs G x w).mp (Finset.mem_of_mem_erase hw1)
    have a2 := (mem_nbrs G y w).mp (Finset.mem_of_mem_erase hw2)
    have hne := Finset.ne_of_mem_erase hw1
    exact hC ⟨v, x, w, y, hne.symm, hxy, (mem_nbrs G v x).mp hx, a1, a2.symm,
      ((mem_nbrs G v y).mp hy).symm⟩
  have hcard : ((nbrs G v).biUnion (fun u => (nbrs G u).erase v)).card
      = ∑ u ∈ nbrs G v, ((nbrs G u).erase v).card := by
    apply Finset.card_biUnion
    intro x hx y hy hxy
    exact hdisj x (by simpa using hx) y (by simpa using hy) hxy
  have hsum : (nbrs G v).card * 57 ≤ ∑ u ∈ nbrs G v, ((nbrs G u).erase v).card := by
    have key : ∀ u ∈ nbrs G v, 57 ≤ ((nbrs G u).erase v).card := by
      intro u _
      have k1 := hdeg u
      have k2 : (nbrs G u).card - 1 ≤ ((nbrs G u).erase v).card :=
        Finset.pred_card_le_card_erase
      omega
    have k3 := Finset.card_nsmul_le_sum (nbrs G v)
      (fun u => ((nbrs G u).erase v).card) 57 key
    rw [smul_eq_mul] at k3
    exact k3
  have hsub2 : (nbrs G v).biUnion (fun u => (nbrs G u).erase v)
      ⊆ (Finset.univ : Finset (Fin N)).erase v := by
    intro w hw
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu, Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub2
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    Fintype.card_fin] at hle
  have hv := hdeg v
  omega

theorem noC4_comap {V W : Type*} {G : SimpleGraph V} (hC : ¬ HasFourCycle G)
    (f : W → V) (hf : Function.Injective f) : ¬ HasFourCycle (G.comap f) := by
  rintro ⟨a, b, c, d, hac, hbd, h1, h2, h3, h4⟩
  exact hC ⟨f a, f b, f c, f d, fun e => hac (hf e), fun e => hbd (hf e), h1, h2, h3, h4⟩

/-- A good colouring on `V` forces the Ramsey number above the size of `V`. -/
theorem lower_of_graph {V : Type*} [Fintype V] {n N : ℕ} (G : SimpleGraph V)
    (hC : ¬ HasFourCycle G) (hS : ¬ HasStar n Gᶜ) (hA : Arrows N n) :
    Fintype.card V < N := by
  by_contra hle
  have hcard : Fintype.card (Fin N) ≤ Fintype.card V := by
    rw [Fintype.card_fin]
    exact not_lt.mp hle
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  rcases hA (G.comap (f : Fin N → V)) with h | h
  · exact noC4_comap hC (f : Fin N → V) f.injective h
  · obtain ⟨v, S, hc, h⟩ := h
    refine hS ⟨f v, S.map f, by rw [Finset.card_map]; exact hc, ?_⟩
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    have h1 := (SimpleGraph.compl_adj _ _ _).mp (h u hu)
    exact (SimpleGraph.compl_adj _ _ _).mpr
      ⟨fun e => h1.1 (f.injective e), fun e => h1.2 e⟩

/-- Large minimum degree excludes large stars in the complement. -/
theorem no_star {W : Type*} [Fintype W] (H : SimpleGraph W) (d n : ℕ)
    (hd : ∀ v, d ≤ (nbrs H v).card) (hW : Fintype.card W ≤ n + d) :
    ¬ HasStar n Hᶜ := by
  classical
  rintro ⟨v, S, hc, hS⟩
  have hdis : Disjoint S (insert v (nbrs H v)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    have h1 := (SimpleGraph.compl_adj _ _ _).mp (hS w hw)
    rcases Finset.mem_insert.mp hw' with e | e
    · exact h1.1 e.symm
    · exact h1.2 ((mem_nbrs H v w).mp e)
  have hv : v ∉ nbrs H v := fun h => ((mem_nbrs H v v).mp h).ne rfl
  have c1 := Finset.card_union_of_disjoint hdis
  have c2 := Finset.card_insert_of_notMem hv
  have c3 := Finset.card_le_univ (S ∪ insert v (nbrs H v))
  have c4 := hd v
  omega

theorem ramsey_le {n N : ℕ} (h : Arrows N n) : ramseyC4Star n ≤ N :=
  Nat.sInf_le h

theorem ramsey_arrows {n N : ℕ} (h : Arrows N n) : Arrows (ramseyC4Star n) n :=
  Nat.sInf_mem (s := {N : ℕ | Arrows N n}) ⟨N, h⟩

theorem cycle_bound {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) {a : V}
    (w : G.Walk a a) (hw : w.IsCycle) : 5 ≤ w.length := by
  have h1 : G.egirth ≤ (w.length : ℕ∞) := by
    first
      | exact SimpleGraph.egirth_le_length hw
      | exact (SimpleGraph.le_egirth.mp le_rfl) _ w hw
      | exact iInf_le_of_le a (iInf_le_of_le w (iInf_le_of_le hw le_rfl))
  have h2 : G.girth ≤ w.length := by
    first
      | exact ENat.toNat_le_of_le_coe h1
      | exact SimpleGraph.girth_le_length hw
  omega

theorem no_tri {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) :
    ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False := by
  intro a b c hab hbc hca
  have hcyc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · simp [SimpleGraph.Walk.cons_isPath_iff, hab.ne, hab.ne', hbc.ne, hbc.ne',
        hca.ne, hca.ne']
    · simp [Sym2.eq_iff, hab.ne, hab.ne', hbc.ne, hbc.ne', hca.ne, hca.ne']
  have h5 := cycle_bound hg _ hcyc
  simp at h5

theorem no_four {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) :
    ¬ HasFourCycle G := by
  rintro ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
  have hcyc : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd
        (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil)))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · simp [SimpleGraph.Walk.cons_isPath_iff, hab.ne, hab.ne', hbc.ne, hbc.ne',
        hcd.ne, hcd.ne', hda.ne, hda.ne', hac, hac.symm, hbd, hbd.symm]
    · simp [Sym2.eq_iff, hab.ne, hab.ne', hbc.ne, hbc.ne',
        hcd.ne, hcd.ne', hda.ne, hda.ne', hac, hac.symm, hbd, hbd.symm]
  have h5 := cycle_bound hg _ hcyc
  simp at h5

theorem card_nbrs_of_regular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) (v : V) :
    (nbrs G v).card = d := by
  have e : nbrs G v = G.neighborFinset v := by
    ext w
    rw [mem_nbrs, SimpleGraph.mem_neighborFinset]
  rw [e, SimpleGraph.card_neighborFinset_eq_degree]
  exact h v

/-- Deleting a vertex and some of its neighbours costs each survivor at most one neighbour. -/
theorem deleted {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hV : Fintype.card V = 3250) (hC : ¬ HasFourCycle G)
    (hT : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hd : ∀ v, (nbrs G v).card = 57) {n : ℕ} (h1 : 3136 ≤ n) (h2 : n ≤ 3192) :
    ∃ K : Finset V, K.card = n + 56 ∧ ∀ u ∈ K, 56 ≤ (nbrs G u ∩ K).card := by
  have hne : Nonempty V := by
    apply Fintype.card_pos_iff.mp
    omega
  obtain ⟨v⟩ := hne
  have hk : 3193 - n ≤ (nbrs G v).card := by
    rw [hd v]
    omega
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq hk
  have hvT : v ∉ T := fun h => ((mem_nbrs G v v).mp (hTs h)).ne rfl
  have hDc : (insert v T).card = 3194 - n := by
    rw [Finset.card_insert_of_notMem hvT, hTc]
    omega
  refine ⟨(insert v T)ᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, hDc, hV]
    omega
  · intro u hu
    have huD : u ∉ insert v T := Finset.mem_compl.mp hu
    have huv : v ≠ u := by
      intro e
      apply huD
      rw [← e]
      exact Finset.mem_insert_self _ _
    have hone : (nbrs G u ∩ insert v T).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      have ax := (mem_nbrs G u x).mp hx1
      have ay := (mem_nbrs G u y).mp hy1
      rcases Finset.mem_insert.mp hx2 with ex | ex
      · rcases Finset.mem_insert.mp hy2 with ey | ey
        · rw [ex, ey]
        · exfalso
          have b := (mem_nbrs G v y).mp (hTs ey)
          rw [ex] at ax
          exact hT u v y ax b ay.symm
      · rcases Finset.mem_insert.mp hy2 with ey | ey
        · exfalso
          have b := (mem_nbrs G v x).mp (hTs ex)
          rw [ey] at ay
          exact hT u v x ay b ax.symm
        · by_contra hxy
          have b1 := (mem_nbrs G v x).mp (hTs ex)
          have b2 := (mem_nbrs G v y).mp (hTs ey)
          exact hC ⟨v, x, u, y, huv, hxy, b1, ax.symm, ay, b2.symm⟩
    have hsub : nbrs G u ⊆
        (nbrs G u ∩ (insert v T)ᶜ) ∪ (nbrs G u ∩ insert v T) := by
      intro x hx
      by_cases h : x ∈ insert v T
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr h⟩)
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le (nbrs G u ∩ (insert v T)ᶜ) (nbrs G u ∩ insert v T)
    have c3 := hd u
    omega

theorem sub_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (K : Finset V) (hK : ∀ u ∈ K, 56 ≤ (nbrs G u ∩ K).card) :
    ∀ w : ↥K, 56 ≤ (nbrs (G.comap (Subtype.val : ↥K → V)) w).card := by
  intro w
  have hsub : nbrs G w.1 ∩ K ⊆
      (nbrs (G.comap (Subtype.val : ↥K → V)) w).image (Subtype.val : ↥K → V) := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_inter.mp hx
    have hadj : (G.comap (Subtype.val : ↥K → V)).Adj w ⟨x, b⟩ :=
      (mem_nbrs G w.1 x).mp a
    exact Finset.mem_image.mpr ⟨⟨x, b⟩, (mem_nbrs _ _ _).mpr hadj, rfl⟩
  exact (hK w.1 w.2).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

theorem main : Hypothesis → Result := by
  rintro ⟨G, hdec, hreg, hg, _⟩
  have hd : ∀ v, (nbrs G v).card = 57 := fun v => card_nbrs_of_regular G hreg v
  have hC : ¬ HasFourCycle G := no_four hg
  have hT := no_tri hg
  have hV : Fintype.card (Fin 3250) = 3250 := Fintype.card_fin _
  constructor
  · have hup : Arrows 3251 3193 := arrows_upper (by norm_num) (by norm_num)
    have hstar : ¬ HasStar 3193 Gᶜ :=
      no_star G 57 3193 (fun v => (hd v).ge) (by omega)
    have hl := lower_of_graph G hC hstar (ramsey_arrows hup)
    have hu := ramsey_le hup
    rw [hV] at hl
    omega
  · intro n h1 h2
    obtain ⟨K, hKc, hK⟩ := deleted G hV hC hT hd h1 h2
    have hup : Arrows (n + 58) n := arrows_upper le_rfl (by omega)
    have hcK : Fintype.card ↥K = n + 56 := (Fintype.card_coe K).trans hKc
    have hstar : ¬ HasStar n (G.comap (Subtype.val : ↥K → Fin 3250))ᶜ :=
      no_star _ 56 n (sub_degree G K hK) (le_of_eq hcK)
    have hl := lower_of_graph (G.comap (Subtype.val : ↥K → Fin 3250))
      (noC4_comap hC _ Subtype.val_injective) hstar (ramsey_arrows hup)
    have hu := ramsey_le hup
    rw [hcK] at hl
    omega
