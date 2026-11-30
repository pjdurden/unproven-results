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
/-- For every positive `k` there is a binary code of length `4k` with `8k` codewords
and minimum Hamming distance at least `2k` (meeting the Plotkin bound). -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : Finset (Fin (4 * k) → Bool),
    C.card = 8 * k ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * k ≤ hammingDist x y

-- @@ Proof
theorem term_eq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 - 2 * (if decide (a = 1) ≠ decide (b = 1) then (1 : ℤ) else 0) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem inner_eq {n : ℕ} (u v : Fin n → ℤ) (hu : ∀ j, u j = 1 ∨ u j = -1)
    (hv : ∀ j, v j = 1 ∨ v j = -1) :
    ∑ j, u j * v j = (n : ℤ) - 2 *
      (hammingDist (fun j => decide (u j = 1)) (fun j => decide (v j = 1)) : ℤ) := by
  calc ∑ j, u j * v j
      = ∑ j, (1 - 2 * (if decide (u j = 1) ≠ decide (v j = 1) then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl (fun j _ => term_eq _ _ (hu j) (hv j))
    _ = ∑ _j : Fin n, (1 : ℤ) - 2 * ∑ j, (if decide (u j = 1) ≠ decide (v j = 1) then (1 : ℤ) else 0) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (n : ℤ) - 2 * (hammingDist (fun j => decide (u j = 1)) (fun j => decide (v j = 1)) : ℤ) := by
        rw [Finset.sum_boole]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        first
          | rfl
          | (unfold hammingDist; rfl)
          | simp [hammingDist, ne_eq]

/-- Row `p.1` of `H`, negated when `p.2` is true. -/
def signRow {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (p : Fin n × Bool) (j : Fin n) : ℤ :=
  if p.2 then -H p.1 j else H p.1 j

/-- The binary word recording where `signRow H p` equals `1`. -/
def codeword {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (p : Fin n × Bool) : Fin n → Bool :=
  fun j => decide (signRow H p j = 1)

theorem signRow_sign {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1) (p : Fin n × Bool) (j : Fin n) :
    signRow H p j = 1 ∨ signRow H p j = -1 := by
  obtain ⟨i, b⟩ := p
  rcases hpm i j with h | h <;> cases b <;> simp [signRow, h]

theorem main : Hypothesis → Result := by
  intro hyp k hk
  obtain ⟨H, hH⟩ := hyp k hk
  unfold IsSignOrthogonal at hH
  obtain ⟨hpm, horth⟩ := hH
  have hs := signRow_sign H hpm
  have hdist : ∀ p q : Fin (4 * k) × Bool, p ≠ q →
      2 * k ≤ hammingDist (codeword H p) (codeword H q) := by
    rintro ⟨i, b⟩ ⟨i', c⟩ hne
    by_cases hii : i = i'
    · rw [← hii] at hne ⊢
      have hbc : b ≠ c := by
        rintro rfl
        exact hne rfl
      have hc : c = !b := by
        revert hbc
        cases b <;> cases c <;> decide
      subst hc
      have hneg : ∀ j, signRow H (i, !b) j = -signRow H (i, b) j := by
        intro j
        cases b <;> simp [signRow]
      have hterm : ∀ j, signRow H (i, b) j * signRow H (i, !b) j = -1 := by
        intro j
        rw [hneg j]
        rcases hs (i, b) j with h1 | h1 <;> rw [h1] <;> norm_num
      have hsum : ∑ j, signRow H (i, b) j * signRow H (i, !b) j = -((4 * k : ℕ) : ℤ) := by
        rw [Finset.sum_congr rfl (fun j _ => hterm j)]
        simp
      have h : ∑ j, signRow H (i, b) j * signRow H (i, !b) j
          = ((4 * k : ℕ) : ℤ) - 2 * (hammingDist (codeword H (i, b)) (codeword H (i, !b)) : ℤ) :=
        inner_eq _ _ (hs _) (hs _)
      rw [hsum] at h
      push_cast at h
      omega
    · have hsum : ∑ j, signRow H (i, b) j * signRow H (i', c) j = 0 := by
        have h0 := horth i i' hii
        cases b <;> cases c <;> simp [signRow, h0]
      have h : ∑ j, signRow H (i, b) j * signRow H (i', c) j
          = ((4 * k : ℕ) : ℤ) - 2 * (hammingDist (codeword H (i, b)) (codeword H (i', c)) : ℤ) :=
        inner_eq _ _ (hs _) (hs _)
      rw [hsum] at h
      push_cast at h
      omega
  have hinj : Function.Injective (codeword H) := by
    intro p q hpq
    by_contra hne
    have h := hdist p q hne
    rw [hpq, hammingDist_self] at h
    omega
  refine ⟨Finset.univ.image (codeword H), ?_, ?_⟩
  · have hcard : (Finset.univ.image (codeword H)).card = 4 * k * 2 := by
      rw [Finset.card_image_of_injective _ hinj]
      simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · intro x hx y hy hxy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    exact hdist p q (fun h => hxy (by rw [h]))
