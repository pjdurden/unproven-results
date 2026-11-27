-- @@ Hyp
/-- A square integer matrix of order `n` with entries `1` and `-1` and
pairwise orthogonal rows. -/
def IsSignOrthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i i' : Fin n, i ≠ i' → ∑ j : Fin n, H i j * H i' j = 0

/-- Hadamard conjecture: for every positive integer `k` there is a Hadamard matrix
of order `4 * k`. -/
def Hypothesis : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsSignOrthogonal H

-- @@ Stmt
/-- For every positive `k` there is a family of `2 * (4 * k - 1)` subsets of a
`4 * k` point set, closed under complement, all of size `2 * k`, such that any three
distinct points lie together in exactly `k - 1` members. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ F : Finset (Finset (Fin (4 * k))),
      F.card = 2 * (4 * k - 1) ∧
      (∀ B ∈ F, B.card = 2 * k ∧ Bᶜ ∈ F) ∧
      ∀ a b c : Fin (4 * k), a ≠ b → b ≠ c → a ≠ c →
        (F.filter (fun B => a ∈ B ∧ b ∈ B ∧ c ∈ B)).card = k - 1

-- @@ Proof
def sgn : Bool → ℤ
  | true => 1
  | false => -1

lemma prod_const {x y : ℤ} {s t : Bool} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (h : x = sgn s ↔ y = sgn t) : x * y = sgn s * sgn t := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> cases s <;> cases t <;>
    first
      | (revert h; decide)
      | simp_all [sgn]

lemma sgn_eq {s t : Bool} (h : sgn s * sgn t = 1) : s = t := by
  cases s <;> cases t <;>
    first
      | rfl
      | (revert h; decide)
      | simp_all [sgn]

lemma sgn_ne (s t : Bool) : sgn s * sgn t ≠ 0 := by
  cases s <;> cases t <;>
    first
      | decide
      | simp [sgn]

lemma neg_sgn {x : ℤ} {s : Bool} (hx : x = 1 ∨ x = -1) :
    ¬ (x = sgn s) ↔ x = sgn (!s) := by
  rcases hx with rfl | rfl <;> cases s <;>
    first
      | decide
      | simp [sgn]

lemma ind_two {x : ℤ} {s : Bool} (hx : x = 1 ∨ x = -1) {P : Prop} [Decidable P]
    (hP : P ↔ x = sgn s) : (if P then (1 : ℤ) else 0) * 2 = 1 + sgn s * x := by
  rw [if_congr hP rfl rfl]
  rcases hx with rfl | rfl <;> cases s <;>
    first
      | decide
      | norm_num [sgn]

lemma tri {x y z : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1)
    {P Q : Prop} [Decidable P] [Decidable Q]
    (hP : P ↔ x = sgn true ∧ y = sgn true ∧ z = sgn true)
    (hQ : Q ↔ x = sgn false ∧ y = sgn false ∧ z = sgn false) :
    ((if P then (1 : ℤ) else 0) + (if Q then (1 : ℤ) else 0)) * 4
      = 1 + x * y + y * z + x * z := by
  rw [if_congr hP rfl rfl, if_congr hQ rfl rfl]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first
      | decide
      | norm_num [sgn]

lemma col_orth {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℤ)
    (h : IsSignOrthogonal H) (j j' : Fin n) (hj : j ≠ j') :
    ∑ i : Fin n, H i j * H i j' = 0 := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have sq : ∀ i j, H i j * H i j = 1 := by
    intro i j
    rcases h.1 i j with e | e <;> simp [e]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℚ, ∀ i j, M i j = (H i j : ℚ) :=
    ⟨fun i j => (H i j : ℚ), fun _ _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) ℚ, ∀ j i, N j i = (H i j : ℚ) / n :=
    ⟨fun j i => (H i j : ℚ) / n, fun _ _ => rfl⟩
  have h1 : M * N = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have e : ∑ l : Fin n, M i l * N l i'
        = ((∑ l : Fin n, H i l * H i' l : ℤ) : ℚ) / n := by
      rw [Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      rw [hM, hN, Int.cast_mul]
      ring
    rw [e]
    split_ifs with hi
    · subst hi
      have hs : ∑ l : Fin n, H i l * H i l = (n : ℤ) := by
        rw [Finset.sum_congr rfl (fun l _ => sq i l)]
        simp
      rw [hs, Int.cast_natCast]
      exact div_self hn'
    · rw [h.2 i i' hi]
      simp
  have h2 : N * M = 1 := by
    first
      | exact Matrix.mul_eq_one_comm.mp h1
      | exact mul_eq_one_comm.mp h1
  have h3 := congrFun (congrFun h2 j) j'
  rw [Matrix.mul_apply, Matrix.one_apply, if_neg hj] at h3
  have e : ∑ i : Fin n, N j i * M i j'
      = ((∑ i : Fin n, H i j * H i j' : ℤ) : ℚ) / n := by
    rw [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [hM, hN, Int.cast_mul]
    ring
  rw [e] at h3
  rcases div_eq_zero_iff.mp h3 with z | z
  · exact Int.cast_eq_zero.mp z
  · exact absurd z hn'

lemma exists_norm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (h : IsSignOrthogonal H)
    (o : Fin n) :
    ∃ G : Matrix (Fin n) (Fin n) ℤ, IsSignOrthogonal G ∧ ∀ i, G i o = 1 := by
  refine ⟨fun i j => H i j * H i o, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rcases h.1 i j with a | a <;> rcases h.1 i o with b | b <;> simp [a, b]
  · intro i i' hi
    have h0 := h.2 i i' hi
    calc ∑ j : Fin n, (H i j * H i o) * (H i' j * H i' o)
        = (∑ j : Fin n, H i j * H i' j) * (H i o * H i' o) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = 0 := by rw [h0, zero_mul]
  · intro i
    rcases h.1 i o with b | b <;> simp [b]

def blk {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (p : Fin n × Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => G i p.1 = sgn p.2)

lemma mem_blk {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (p : Fin n × Bool) (i : Fin n) :
    i ∈ blk G p ↔ G i p.1 = sgn p.2 := by
  simp [blk]

lemma blk_inj {n : ℕ} (hn : 0 < n) (G : Matrix (Fin n) (Fin n) ℤ)
    (h : IsSignOrthogonal G) (o : Fin n) (p q : Fin n × Bool)
    (e : blk G p = blk G q) : p = q := by
  have hp : ∀ i, G i p.1 * G i q.1 = sgn p.2 * sgn q.2 := by
    intro i
    have hi : i ∈ blk G p ↔ i ∈ blk G q := by rw [e]
    exact prod_const (h.1 i _) (h.1 i _)
      ((mem_blk G p i).symm.trans (hi.trans (mem_blk G q i)))
  by_cases hj : p.1 = q.1
  · have h0 := hp o
    rw [hj] at h0
    have h1 : sgn p.2 * sgn q.2 = 1 := by
      rw [← h0]
      rcases h.1 o q.1 with x | x <;> simp [x]
    exact Prod.ext hj (sgn_eq h1)
  · exfalso
    have z := col_orth hn G h p.1 q.1 hj
    rw [Finset.sum_congr rfl (fun i _ => hp i)] at z
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at z
    rcases mul_eq_zero.mp z with w | w
    · omega
    · exact sgn_ne _ _ w

lemma blk_compl {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (h : IsSignOrthogonal G) (j : Fin n) (s : Bool) :
    (blk G (j, s))ᶜ = blk G (j, !s) := by
  ext i
  simp only [Finset.mem_compl, mem_blk]
  exact neg_sgn (h.1 i j)

lemma blk_card {n : ℕ} (hn : 0 < n) (G : Matrix (Fin n) (Fin n) ℤ)
    (h : IsSignOrthogonal G) (o : Fin n) (hGo : ∀ i, G i o = 1)
    (j : Fin n) (hj : j ≠ o) (s : Bool) :
    ((blk G (j, s)).card : ℤ) * 2 = (n : ℤ) := by
  have hcol : ∑ i : Fin n, G i j = 0 := by
    have h0 := col_orth hn G h j o hj
    simpa only [hGo, mul_one] using h0
  have h1 : ((blk G (j, s)).card : ℤ) * 2 = ∑ i : Fin n, (1 + sgn s * G i j) := by
    unfold blk
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact ind_two (h.1 i j) Iff.rfl
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcol]
  simp

lemma triple_count {n : ℕ} (hn : 0 < n) (G : Matrix (Fin n) (Fin n) ℤ)
    (h : IsSignOrthogonal G) (o : Fin n) (hGo : ∀ i, G i o = 1)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ((((((Finset.univ : Finset (Fin n)).erase o) ×ˢ (Finset.univ : Finset Bool)).image
      (blk G)).filter (fun B => a ∈ B ∧ b ∈ B ∧ c ∈ B)).card : ℤ) * 4 + 4 = (n : ℤ) := by
  have hs : ∀ f : Finset (Fin n) → ℕ,
      ∑ B ∈ (((Finset.univ : Finset (Fin n)).erase o) ×ˢ
        (Finset.univ : Finset Bool)).image (blk G), f B
      = ∑ p ∈ ((Finset.univ : Finset (Fin n)).erase o) ×ˢ
        (Finset.univ : Finset Bool), f (blk G p) := by
    intro f
    apply Finset.sum_image
    intro x _ y _ e
    exact blk_inj hn G h o x y e
  have hc : ((((((Finset.univ : Finset (Fin n)).erase o) ×ˢ
      (Finset.univ : Finset Bool)).image
      (blk G)).filter (fun B => a ∈ B ∧ b ∈ B ∧ c ∈ B)).card : ℤ) * 4
      = ∑ j ∈ (Finset.univ : Finset (Fin n)).erase o,
        (1 + G a j * G b j + G b j * G c j + G a j * G c j) := by
    rw [Finset.card_filter, hs, Finset.sum_product]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    exact tri (h.1 a j) (h.1 b j) (h.1 c j)
      (and_congr (mem_blk G (j, true) a)
        (and_congr (mem_blk G (j, true) b) (mem_blk G (j, true) c)))
      (and_congr (mem_blk G (j, false) a)
        (and_congr (mem_blk G (j, false) b) (mem_blk G (j, false) c)))
  have ht : ∑ j : Fin n, (1 + G a j * G b j + G b j * G c j + G a j * G c j)
      = (n : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      h.2 a b hab, h.2 b c hbc, h.2 a c hac]
    simp
  have he := Finset.add_sum_erase Finset.univ
    (fun j : Fin n => 1 + G a j * G b j + G b j * G c j + G a j * G c j)
    (Finset.mem_univ o)
  simp only [hGo] at he
  rw [ht] at he
  rw [hc]
  linarith

theorem main : Hypothesis → Result := by
  intro hyp k hk
  obtain ⟨H, hH⟩ := hyp k hk
  have hn : 0 < 4 * k := by omega
  obtain ⟨o⟩ : Nonempty (Fin (4 * k)) := ⟨⟨0, hn⟩⟩
  obtain ⟨G, h, hGo⟩ := exists_norm H hH o
  refine ⟨(((Finset.univ : Finset (Fin (4 * k))).erase o) ×ˢ
    (Finset.univ : Finset Bool)).image (blk G), ?_, ?_, ?_⟩
  · have hinj : Function.Injective (blk G) := fun p q e => blk_inj hn G h o p q e
    have h2 : ((Finset.univ : Finset (Fin (4 * k))).erase o).card = 4 * k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_fin]
    have h3 : (Finset.univ : Finset Bool).card = 2 := rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, h2, h3, mul_comm]
  · intro B hB
    obtain ⟨⟨j, s⟩, hp, rfl⟩ := Finset.mem_image.mp hB
    have hj' := (Finset.mem_product.mp hp).1
    have hj : j ≠ o := (Finset.mem_erase.mp hj').1
    refine ⟨?_, ?_⟩
    · have hz := blk_card hn G h o hGo j hj s
      omega
    · exact Finset.mem_image.mpr ⟨(j, !s),
        Finset.mem_product.mpr ⟨hj', Finset.mem_univ _⟩, (blk_compl G h j s).symm⟩
  · intro a b c hab hbc hac
    have hz := triple_count hn G h o hGo a b c hab hbc hac
    omega
