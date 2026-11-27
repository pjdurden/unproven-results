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
/-- For every `n ≥ 1` there is an `n × n` sign matrix and `n ≤ q ≤ n + 3` with squared
operator norm at most `q`, acting as `√q` times an isometry on a subspace of codimension
at most `3`, with nearly orthogonal columns and small discrepancy on all rectangles. -/
def Result : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ),
      n ≤ q ∧ q ≤ n + 3 ∧
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ x : Fin n → ℝ,
        ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 ≤ (q : ℝ) * ∑ j, x j ^ 2) ∧
      (∃ V : Submodule ℝ (Fin n → ℝ), n ≤ Module.finrank ℝ V + 3 ∧
        ∀ x ∈ V, ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 = (q : ℝ) * ∑ j, x j ^ 2) ∧
      (∀ j j' : Fin n, j ≠ j' → |∑ i, A i j * A i j'| ≤ 3) ∧
      (∀ S T : Finset (Fin n),
        (∑ i ∈ S, ∑ j ∈ T, (A i j : ℝ)) ^ 2 ≤ (q : ℝ) * (S.card : ℝ) * (T.card : ℝ))

-- @@ Proof
lemma parseval {N : ℕ} (H : Matrix (Fin N) (Fin N) ℤ) (h : IsSignOrthogonal H)
    (z : Fin N → ℝ) :
    ∑ i, (∑ j, (H j i : ℝ) * z j) ^ 2 = (N : ℝ) * ∑ j, z j ^ 2 := by
  have key : ∀ j j' : Fin N,
      ∑ i, (H j i : ℝ) * (H j' i : ℝ) = if j = j' then (N : ℝ) else 0 := by
    intro j j'
    split_ifs with e
    · subst e
      have h1 : ∀ i, (H j i : ℝ) * (H j i : ℝ) = 1 := by
        intro i
        rcases h.1 j i with e | e <;> rw [e] <;> norm_num
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      simp
    · have h2 := h.2 j j' e
      exact_mod_cast h2
  calc ∑ i, (∑ j, (H j i : ℝ) * z j) ^ 2
      = ∑ i, ∑ j, ∑ j', (z j * z j') * ((H j i : ℝ) * (H j' i : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        ring
    _ = ∑ j, ∑ j', (z j * z j') * ∑ i, (H j i : ℝ) * (H j' i : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
    _ = (N : ℝ) * ∑ j, z j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [key]
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl]
          ring
        · intro b _ hb
          rw [if_neg (Ne.symm hb), mul_zero]
        · intro hh
          exact absurd (Finset.mem_univ j) hh

lemma split {n r : ℕ} (H : Matrix (Fin (n + r)) (Fin (n + r)) ℤ)
    (h : IsSignOrthogonal H) (x : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, (H (Fin.castAdd r j) (Fin.castAdd r i) : ℝ) * x j) ^ 2
      + ∑ i : Fin r, (∑ j : Fin n, (H (Fin.castAdd r j) (Fin.natAdd n i) : ℝ) * x j) ^ 2
      = ((n + r : ℕ) : ℝ) * ∑ j, x j ^ 2 := by
  have p := parseval H h (Fin.append x (fun _ => (0 : ℝ)))
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_zero,
    Finset.sum_const_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at p
  exact p

lemma disc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (b : ∀ x : Fin n → ℝ,
      ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 ≤ (q : ℝ) * ∑ j, x j ^ 2)
    (S T : Finset (Fin n)) :
    (∑ i ∈ S, ∑ j ∈ T, (A i j : ℝ)) ^ 2 ≤ (q : ℝ) * (S.card : ℝ) * (T.card : ℝ) := by
  have hb := b (fun j => if j ∈ T then (1 : ℝ) else 0)
  have e1 : ∀ i : Fin n, ∑ j, (A i j : ℝ) * (if j ∈ T then (1 : ℝ) else 0)
      = ∑ j ∈ T, (A i j : ℝ) := by
    intro i
    have e : ∀ j : Fin n, (A i j : ℝ) * (if j ∈ T then (1 : ℝ) else 0)
        = if j ∈ T then (A i j : ℝ) else 0 := by
      intro j
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ j : Fin n, (if j ∈ T then (1 : ℝ) else 0) ^ 2 = (T.card : ℝ) := by
    have e : ∀ j : Fin n, (if j ∈ T then (1 : ℝ) else 0) ^ 2
        = if j ∈ T then (1 : ℝ) else 0 := by
      intro j
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have hb' : ∑ i : Fin n, (∑ j ∈ T, (A i j : ℝ)) ^ 2 ≤ (q : ℝ) * (T.card : ℝ) := by
    rw [← e2]
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun t : ℝ => t ^ 2) (e1 i).symm
  have hS : ∑ i ∈ S, (∑ j ∈ T, (A i j : ℝ)) ^ 2
      ≤ ∑ i : Fin n, (∑ j ∈ T, (A i j : ℝ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => sq_nonneg _)
  have hc : (∑ i ∈ S, ∑ j ∈ T, (A i j : ℝ)) ^ 2
      ≤ (S.card : ℝ) * ∑ i ∈ S, (∑ j ∈ T, (A i j : ℝ)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc (∑ i ∈ S, ∑ j ∈ T, (A i j : ℝ)) ^ 2
      ≤ (S.card : ℝ) * ∑ i ∈ S, (∑ j ∈ T, (A i j : ℝ)) ^ 2 := hc
    _ ≤ (S.card : ℝ) * ((q : ℝ) * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (hS.trans hb') (Nat.cast_nonneg _)
    _ = (q : ℝ) * (S.card : ℝ) * (T.card : ℝ) := by ring

lemma nearOrth {n r : ℕ} (hr : r ≤ 3) (H : Matrix (Fin (n + r)) (Fin (n + r)) ℤ)
    (h : IsSignOrthogonal H) (j j' : Fin n) (hj : j ≠ j') :
    |∑ i : Fin n, H (Fin.castAdd r j) (Fin.castAdd r i)
      * H (Fin.castAdd r j') (Fin.castAdd r i)| ≤ 3 := by
  have hne : Fin.castAdd r j ≠ Fin.castAdd r j' := by
    intro e
    apply hj
    have e' := congrArg Fin.val e
    exact Fin.ext e'
  have h0 := h.2 _ _ hne
  rw [Fin.sum_univ_add] at h0
  have hb : |∑ i : Fin r, H (Fin.castAdd r j) (Fin.natAdd n i)
      * H (Fin.castAdd r j') (Fin.natAdd n i)| ≤ (r : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hone : ∀ i : Fin r, |H (Fin.castAdd r j) (Fin.natAdd n i)
        * H (Fin.castAdd r j') (Fin.natAdd n i)| = 1 := by
      intro i
      rcases h.1 (Fin.castAdd r j) (Fin.natAdd n i) with e | e <;>
        rcases h.1 (Fin.castAdd r j') (Fin.natAdd n i) with e' | e' <;>
        rw [e, e'] <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => hone i)]
    simp
  have hr' : (r : ℤ) ≤ 3 := by exact_mod_cast hr
  rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
  exact hb.trans hr'

lemma core {N n r : ℕ} (e : N = n + r) (hr : r ≤ 3)
    (H : Matrix (Fin N) (Fin N) ℤ) (h : IsSignOrthogonal H) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ),
      n ≤ q ∧ q ≤ n + 3 ∧
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ x : Fin n → ℝ,
        ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 ≤ (q : ℝ) * ∑ j, x j ^ 2) ∧
      (∃ V : Submodule ℝ (Fin n → ℝ), n ≤ Module.finrank ℝ V + 3 ∧
        ∀ x ∈ V, ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 = (q : ℝ) * ∑ j, x j ^ 2) ∧
      (∀ j j' : Fin n, j ≠ j' → |∑ i, A i j * A i j'| ≤ 3) ∧
      (∀ S T : Finset (Fin n),
        (∑ i ∈ S, ∑ j ∈ T, (A i j : ℝ)) ^ 2
          ≤ (q : ℝ) * (S.card : ℝ) * (T.card : ℝ)) := by
  subst e
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => H (Fin.castAdd r j) (Fin.castAdd r i)
  have b : ∀ x : Fin n → ℝ,
      ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 ≤ ((n + r : ℕ) : ℝ) * ∑ j, x j ^ 2 := by
    intro x
    rw [← split H h x]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  refine ⟨A, n + r, by omega, by omega, fun i j => h.1 _ _, b, ?_, ?_, disc A (n + r) b⟩
  · let C : Matrix (Fin r) (Fin n) ℝ :=
      fun i j => (H (Fin.castAdd r j) (Fin.natAdd n i) : ℝ)
    let f : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) := Matrix.mulVecLin C
    refine ⟨LinearMap.ker f, ?_, ?_⟩
    · have h1 := LinearMap.finrank_range_add_finrank_ker f
      have h2 := Submodule.finrank_le (LinearMap.range f)
      have h3 : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
      have h4 : Module.finrank ℝ (Fin r → ℝ) = r := Module.finrank_fin_fun ℝ
      rw [h3] at h1
      rw [h4] at h2
      omega
    · intro x hx
      have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
      have hx1 : ∀ i : Fin r,
          ∑ j : Fin n, (H (Fin.castAdd r j) (Fin.natAdd n i) : ℝ) * x j = 0 := by
        intro i
        exact congrFun hx0 i
      have hs : ∑ i : Fin r,
          (∑ j : Fin n, (H (Fin.castAdd r j) (Fin.natAdd n i) : ℝ) * x j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hx1 i]
        norm_num
      have hp := split H h x
      rw [hs, add_zero] at hp
      exact hp
  · intro j j' hj
    exact nearOrth hr H h j j' hj

theorem main : Hypothesis → Result := by
  intro hyp n hn
  obtain ⟨H, h⟩ := hyp ((n + 3) / 4) (by omega)
  exact core (r := 4 * ((n + 3) / 4) - n) (by omega) (by omega) H h
