-- @@ Hyp
/-- `G` contains no induced copy of `H`: there is no embedding of `H` into `G`
that keeps both adjacency and non-adjacency (`↪g` is a relation embedding). -/
def InducedFree {α β : Type*} (H : SimpleGraph α) (G : SimpleGraph β) : Prop :=
  IsEmpty (H ↪g G)

/-- `s` is a homogeneous set in `G`: either a clique or an independent set. -/
def IsHomogeneous {β : Type*} (G : SimpleGraph β) (s : Finset β) : Prop :=
  G.IsClique (s : Set β) ∨ Gᶜ.IsClique (s : Set β)

/-- The Erdős–Hajnal conjecture. For every finite graph `H` there are constants
`δ > 0` and `c > 0` such that every graph `G` on `n` vertices with no induced copy
of `H` has a clique or an independent set with at least `c * n ^ δ` vertices. -/
def Hypothesis : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ s : Finset (Fin n), IsHomogeneous G s ∧ c * (n : ℝ) ^ δ ≤ (s.card : ℝ)

-- @@ Stmt
/-- For each `H` there are `δ, c > 0` such that every `n`-vertex graph whose
homogeneous sets all have fewer than `c * n ^ δ` vertices contains `m` pairwise
vertex-disjoint induced copies of `H` whenever `2 * k * m ≤ n`.
Copy `i` is `fun a => g (i, a)`; injectivity of `g` means the copies are disjoint. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∀ m : ℕ, 2 * k * m ≤ n →
          ∃ g : Fin m × Fin k → Fin n, Function.Injective g ∧
            ∀ (i : Fin m) (a b : Fin k), G.Adj (g (i, a)) (g (i, b)) ↔ H.Adj a b

-- @@ Proof
lemma homog_map {n s : ℕ} (G : SimpleGraph (Fin n)) (e : Fin s ↪ Fin n)
    (t : Finset (Fin s)) (h : IsHomogeneous (G.comap e) t) :
    IsHomogeneous G (t.map e) := by
  rcases h with h | h
  · left
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h' => hxy (by rw [h'])
    exact h ha hb hab
  · right
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h' => hxy (by rw [h'])
    have this := h ha hb hab
    rw [SimpleGraph.compl_adj] at this ⊢
    exact ⟨hxy, this.2⟩

lemma robust {k : ℕ} (H : SimpleGraph (Fin k)) (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hEH : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ s : Finset (Fin n), IsHomogeneous G s ∧ c * (n : ℝ) ^ δ ≤ (s.card : ℝ))
    (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ∀ s : Finset (Fin n), IsHomogeneous G s →
        (s.card : ℝ) < c / 2 ^ δ * (n : ℝ) ^ δ)
    (S : Finset (Fin n)) (hS : n ≤ 2 * S.card) :
    ∃ f : Fin k → Fin n, (∀ a, f a ∈ S) ∧ Function.Injective f ∧
      ∀ a b, G.Adj (f a) (f b) ↔ H.Adj a b := by
  obtain ⟨e, he⟩ : ∃ e : Fin S.card ↪ Fin n, ∀ i, e i ∈ S :=
    ⟨(S.orderEmbOfFin rfl).toEmbedding, fun i => Finset.orderEmbOfFin_mem S rfl i⟩
  by_cases hH : Nonempty (H ↪g G.comap e)
  · obtain ⟨φ⟩ := hH
    refine ⟨fun a => e (φ a), fun a => he (φ a), ?_, fun a b => ?_⟩
    · intro a b hab
      exact φ.injective (e.injective hab)
    · exact φ.map_adj_iff
  · exfalso
    have hfree : InducedFree H (G.comap e) := not_nonempty_iff.mp hH
    obtain ⟨t, ht, hct⟩ := hEH S.card (G.comap e) hfree
    have h1 := hG (t.map e) (homog_map G e t ht)
    rw [Finset.card_map] at h1
    have hn : (n : ℝ) / 2 ≤ (S.card : ℝ) := by
      have : (n : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hn hδ.le
    rw [Real.div_rpow (by positivity) (by norm_num)] at hpow
    have key : c / 2 ^ δ * (n : ℝ) ^ δ ≤ c * (S.card : ℝ) ^ δ := by
      calc c / 2 ^ δ * (n : ℝ) ^ δ = c * ((n : ℝ) ^ δ / 2 ^ δ) := by ring
        _ ≤ c * (S.card : ℝ) ^ δ := mul_le_mul_of_nonneg_left hpow hc.le
    linarith

theorem main : Hypothesis → Result := by
  intro hyp k H
  obtain ⟨δ, hδ, c, hc, hEH⟩ := hyp k H
  refine ⟨δ, hδ, c / 2 ^ δ, by positivity, ?_⟩
  intro n G hG m
  induction m with
  | zero =>
    intro _
    refine ⟨fun p => absurd p.1.2 (Nat.not_lt_zero _),
      fun p => absurd p.1.2 (Nat.not_lt_zero _),
      fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨g, hginj, hgadj⟩ :=
      ih (le_trans (Nat.mul_le_mul le_rfl (Nat.le_succ m)) hm)
    have hcard : (Finset.univ.image g).card ≤ m * k := by
      calc (Finset.univ.image g).card
          ≤ (Finset.univ : Finset (Fin m × Fin k)).card := Finset.card_image_le
        _ = m * k := by simp
    have h2 : 2 * (m * k) ≤ n := by nlinarith [hm]
    have h3 : 2 * (Finset.univ.image g).card ≤ n := by linarith
    have hc' : ((Finset.univ.image g)ᶜ).card = n - (Finset.univ.image g).card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hS : n ≤ 2 * ((Finset.univ.image g)ᶜ).card := by
      rw [hc']; omega
    obtain ⟨f, hfS, hfinj, hfadj⟩ :=
      robust H δ c hδ hc hEH n G hG ((Finset.univ.image g)ᶜ) hS
    refine ⟨fun p => if h : (p.1 : ℕ) < m then g (⟨p.1, h⟩, p.2) else f p.2, ?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ hij
      dsimp only at hij
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · rw [dif_pos hi, dif_pos hj] at hij
        have h := hginj hij
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext (show i = j from Fin.ext h.1) (show a = b from h.2)
      · rw [dif_pos hi, dif_neg hj] at hij
        have h := Finset.mem_compl.1 (hfS b)
        rw [← hij] at h
        exact absurd (Finset.mem_image_of_mem g (Finset.mem_univ _)) h
      · rw [dif_neg hi, dif_pos hj] at hij
        have h := Finset.mem_compl.1 (hfS a)
        rw [hij] at h
        exact absurd (Finset.mem_image_of_mem g (Finset.mem_univ _)) h
      · rw [dif_neg hi, dif_neg hj] at hij
        have hi2 := i.2
        have hj2 := j.2
        exact Prod.ext (show i = j from Fin.ext (by omega)) (show a = b from hfinj hij)
    · intro i a b
      dsimp only
      by_cases hi : (i : ℕ) < m
      · simp only [dif_pos hi]
        exact hgadj _ a b
      · simp only [dif_neg hi]
        exact hfadj a b
