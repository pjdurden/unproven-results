-- @@ Hyp
/-- An odd covering system: a finite set `S` of distinct moduli, each odd and greater
than 1, together with a choice of residue `a n` for each modulus `n ∈ S`, such that every
integer lies in at least one class `a n mod n`. Distinctness comes from `S` being a
`Finset`. -/
def Hypothesis : Prop :=
  ∃ S : Finset ℕ, (∀ n ∈ S, Odd n ∧ 1 < n) ∧
    ∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]

-- @@ Stmt
/-- A polynomial `k` over `𝔽₂` such that every shift `k * X^n + 1` is divisible by a
cyclotomic polynomial `Φ_m` with `m` odd and greater than 1. -/
def Result : Prop :=
  ∃ k : Polynomial (ZMod 2), ∀ n : ℕ, ∃ m : ℕ, Odd m ∧ 1 < m ∧
    Polynomial.cyclotomic m (ZMod 2) ∣ k * Polynomial.X ^ n + 1

-- @@ Proof
open Polynomial

lemma cyc_coprime {m m' : ℕ} (hm : Odd m) (hm' : Odd m') (hne : m ≠ m') :
    IsCoprime (cyclotomic m (ZMod 2)) (cyclotomic m' (ZMod 2)) := by
  have hpos : 0 < m * m' := Nat.mul_pos hm.pos hm'.pos
  have hodd : Odd (m * m') := hm.mul hm'
  have hn : ((m * m' : ℕ) : ZMod 2) ≠ 0 := by
    intro h0
    first
    | exact (Nat.not_even_iff_odd.mpr hodd) (ZMod.eq_zero_iff_even.mp h0)
    | (rw [ZMod.eq_one_iff_odd.mpr hodd] at h0; exact one_ne_zero h0)
    | (obtain ⟨t, ht⟩ := hodd
       rw [ht] at h0
       push_cast at h0
       rw [show (2 : ZMod 2) = 0 from rfl] at h0
       simp at h0)
  have hsep0 : (X ^ (m * m') - C (1 : ZMod 2)).Separable :=
    separable_X_pow_sub_C 1 hn one_ne_zero
  have hsep : (X ^ (m * m') - 1 : (ZMod 2)[X]).Separable := by
    simpa using hsep0
  have hsub : ({m, m'} : Finset ℕ) ⊆ Nat.divisors (m * m') := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl
    · exact ⟨dvd_mul_right _ _, hpos.ne'⟩
    · exact ⟨dvd_mul_left _ _, hpos.ne'⟩
  have hdvd0 := Finset.prod_dvd_prod_of_subset ({m, m'} : Finset ℕ) (Nat.divisors (m * m'))
    (fun i => cyclotomic i (ZMod 2)) hsub
  rw [Finset.prod_pair hne, prod_cyclotomic_eq_X_pow_sub_one hpos (ZMod 2)] at hdvd0
  exact (hsep.of_dvd hdvd0).isCoprime

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS, a, hcov⟩
  classical
  have hcop : ∀ m ∈ S, ∃ u v : (ZMod 2)[X],
      u * (∏ j ∈ S.erase m, cyclotomic j (ZMod 2)) + v * cyclotomic m (ZMod 2) = 1 := by
    intro m hm
    exact IsCoprime.prod_left (fun j hj =>
      cyc_coprime (hS j (Finset.mem_of_mem_erase hj)).1 (hS m hm).1
        (Finset.ne_of_mem_erase hj))
  choose! u v huv using hcop
  obtain ⟨e, he_def⟩ : ∃ e : ℕ → ℕ, e = fun m => ((-a m) % (m : ℤ)).toNat := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → (ZMod 2)[X],
      F = fun j => X ^ e j * (u j * ∏ i ∈ S.erase j, cyclotomic i (ZMod 2)) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : (ZMod 2)[X], k = ∑ j ∈ S, F j := ⟨_, rfl⟩
  have key : ∀ m ∈ S, cyclotomic m (ZMod 2) ∣ k - X ^ e m := by
    intro m hm
    have hFm : F m = X ^ e m * (u m * ∏ i ∈ S.erase m, cyclotomic i (ZMod 2)) := by
      rw [hF]
    have hR : cyclotomic m (ZMod 2) ∣ ∑ j ∈ S.erase m, F j := by
      apply Finset.dvd_sum
      intro j hj
      have hmem : m ∈ S.erase j :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, hm⟩
      have hd : cyclotomic m (ZMod 2) ∣ ∏ i ∈ S.erase j, cyclotomic i (ZMod 2) :=
        Finset.dvd_prod_of_mem (fun i => cyclotomic i (ZMod 2)) hmem
      have hFj : F j = X ^ e j * (u j * ∏ i ∈ S.erase j, cyclotomic i (ZMod 2)) := by
        rw [hF]
      rw [hFj]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
    have heq : k - X ^ e m
        = (∑ j ∈ S.erase m, F j) + cyclotomic m (ZMod 2) * (-(X ^ e m * v m)) := by
      rw [hk, ← Finset.add_sum_erase S F hm, hFm]
      linear_combination X ^ e m * huv m hm
    rw [heq]
    exact dvd_add hR (dvd_mul_right _ _)
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    first
    | exact CharTwo.two_eq_zero
    | exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  refine ⟨k, ?_⟩
  intro n
  obtain ⟨m, hm, hmod⟩ := hcov (n : ℤ)
  obtain ⟨hodd, hgt⟩ := hS m hm
  refine ⟨m, hodd, hgt, ?_⟩
  have hmpos : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
  have he : ((e m : ℕ) : ℤ) = (-a m) % (m : ℤ) := by
    simp only [he_def]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hmpos.ne')
  have hdiv : m ∣ e m + n := by
    have h1 : ((e m + n : ℕ) : ℤ) ≡ 0 [ZMOD (m : ℤ)] := by
      have h2' : ((e m : ℕ) : ℤ) ≡ -a m [ZMOD (m : ℤ)] := by
        rw [he]; exact Int.mod_modEq _ _
      have h3 := h2'.add hmod
      push_cast
      first
      | (rw [neg_add_cancel] at h3; exact h3)
      | simpa using h3
    have h4 : (m : ℤ) ∣ ((e m + n : ℕ) : ℤ) := (Int.modEq_zero_iff_dvd).mp h1
    first
    | exact Int.natCast_dvd_natCast.mp h4
    | exact Int.ofNat_dvd.mp h4
    | exact_mod_cast h4
  have hXdvd : cyclotomic m (ZMod 2) ∣ X ^ (e m + n) - 1 := by
    obtain ⟨t, ht⟩ := hdiv
    rw [ht, pow_mul]
    have h4 : (X ^ m - 1 : (ZMod 2)[X]) ∣ (X ^ m) ^ t - 1 ^ t := sub_dvd_pow_sub_pow _ _ _
    rw [one_pow] at h4
    exact (cyclotomic.dvd_X_pow_sub_one m (ZMod 2)).trans h4
  have hsub : k * X ^ n + 1 = (k - X ^ e m) * X ^ n + (X ^ (e m + n) - 1) := by
    linear_combination h2
  rw [hsub]
  exact dvd_add (dvd_mul_of_dvd_left (key m hm) _) hXdvd
