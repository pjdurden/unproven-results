-- @@ Hyp
/-- Schinzel's Hypothesis H: take a finite set `S` of integer polynomials. Suppose each one is
irreducible in `ℤ[X]` and has a positive leading coefficient. Suppose also that the product of
the polynomials has no fixed prime divisor, meaning that for every prime `p` some integer `n`
gives a value of the product that `p` does not divide. Then there are infinitely many natural
numbers `n` at which every `f ∈ S` takes a positive prime value. -/
def Hypothesis : Prop :=
  ∀ S : Finset (Polynomial ℤ),
    (∀ f ∈ S, Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ S, f).eval n)) →
    Set.Infinite {n : ℕ | ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}

-- @@ Stmt
/-- There are infinitely many primes `p` such that the Mersenne number `2^p - 1` is not prime. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}

-- @@ Proof
open Polynomial

lemma irr_lin (a b u v : ℤ) (ha : a ≠ 0) (huv : u * a + v * b = 1) :
    Irreducible (C a * X + C b : ℤ[X]) := by
  have hprim : (C a * X + C b : ℤ[X]).IsPrimitive := by
    refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr ?_
    intro r hr
    obtain ⟨g, hg⟩ := hr
    have h0 := congrArg (Polynomial.eval (0 : ℤ)) hg
    have h1 := congrArg (Polynomial.eval (1 : ℤ)) hg
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h0 h1
    refine isUnit_of_dvd_one ⟨u * g.eval 1 - u * g.eval 0 + v * g.eval 0, ?_⟩
    linear_combination (-1 : ℤ) * huv + (v - u) * h0 + u * h1
  have hinj : Function.Injective (Int.castRingHom ℚ) := fun x y h => by simpa using h
  refine hprim.irreducible_of_irreducible_map_of_injective hinj ?_
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  apply Polynomial.irreducible_of_degree_eq_one
  apply Polynomial.degree_linear
  simpa using ha

lemma pow_bound (n : ℕ) : 16 * n + 8 ≤ 2 ^ (4 * n + 3) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by ring, pow_add]
    generalize 2 ^ (4 * k + 3) = X at ih ⊢
    norm_num
    omega

lemma mersenne_comp (n : ℕ) (hn : 1 ≤ n) (hq : (8 * n + 7).Prime) :
    ¬ (2 ^ (4 * n + 3) - 1).Prime := by
  haveI : Fact (8 * n + 7).Prime := ⟨hq⟩
  have hq2 : 8 * n + 7 ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod (8 * n + 7)) :=
    (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr (by omega))
  obtain ⟨x, hx⟩ := hsq
  have hx0 : x ≠ 0 := by
    intro h0
    have h2 : ((2 : ℕ) : ZMod (8 * n + 7)) = 0 := by
      simp [hx, h0]
    have h3 := (CharP.cast_eq_zero_iff (ZMod (8 * n + 7)) (8 * n + 7) 2).mp h2
    have h4 := Nat.le_of_dvd (by norm_num) h3
    omega
  have h2p : (2 : ZMod (8 * n + 7)) ^ (4 * n + 3) = 1 := by
    rw [hx, ← sq, ← pow_mul, show 2 * (4 * n + 3) = 8 * n + 7 - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have h1 : 1 ≤ 2 ^ (4 * n + 3) := Nat.one_le_pow _ _ (by norm_num)
  have hdvd : 8 * n + 7 ∣ 2 ^ (4 * n + 3) - 1 := by
    apply (CharP.cast_eq_zero_iff (ZMod (8 * n + 7)) (8 * n + 7) _).mp
    rw [Nat.cast_sub h1]
    push_cast
    rw [h2p, sub_self]
  intro hM
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have hb := pow_bound n
    generalize 2 ^ (4 * n + 3) = X at hb h
    omega

lemma transfer (A : Set ℕ) (hA : A.Infinite)
    (h : ∀ n ∈ A, 1 ≤ n → (4 * n + 3).Prime ∧ ¬ (2 ^ (4 * n + 3) - 1).Prime) :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have key : ∃ n ∈ A, b < n := by
    by_contra hcon
    push_neg at hcon
    exact hA ((Set.finite_Iic b).subset fun n hn => hcon n hn)
  obtain ⟨n, hnA, hbn⟩ := key
  have hmem : 4 * n + 3 ∈ {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime} :=
    h n hnA (by omega)
  have := hb hmem
  omega

theorem main : Hypothesis → Result := by
  intro hH
  have hne : (C 4 * X + C 3 : ℤ[X]) ≠ C 8 * X + C 7 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℤ)) h
    norm_num at this
  have hirr : ∀ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨irr_lin 4 3 1 (-1) (by norm_num) (by norm_num), ?_⟩
      have hl : (C 4 * X + C 3 : ℤ[X]).leadingCoeff = 4 :=
        Polynomial.leadingCoeff_linear (by norm_num)
      rw [hl]; norm_num
    · refine ⟨irr_lin 8 7 1 (-1) (by norm_num) (by norm_num), ?_⟩
      have hl : (C 8 * X + C 7 : ℤ[X]).leadingCoeff = 8 :=
        Polynomial.leadingCoeff_linear (by norm_num)
      rw [hl]; norm_num
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]), f).eval n) := by
    intro p hp
    refine ⟨-1, ?_⟩
    have hval : (∏ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]), f).eval (-1) = 1 := by
      rw [Finset.prod_pair hne]; norm_num
    rw [hval]
    intro h
    exact hp.not_dvd_one (by exact_mod_cast h)
  have hA := hH _ hirr hfix
  refine transfer _ hA ?_
  intro n hn hn1
  simp only [Set.mem_setOf_eq] at hn
  have h1 : Prime ((C 4 * X + C 3 : ℤ[X]).eval (n : ℤ)) :=
    (hn _ (Finset.mem_insert_self _ _)).2
  have h2 : Prime ((C 8 * X + C 7 : ℤ[X]).eval (n : ℤ)) :=
    (hn _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have e1 : (C 4 * X + C 3 : ℤ[X]).eval (n : ℤ) = ((4 * n + 3 : ℕ) : ℤ) := by simp
  have e2 : (C 8 * X + C 7 : ℤ[X]).eval (n : ℤ) = ((8 * n + 7 : ℕ) : ℤ) := by simp
  rw [e1] at h1
  rw [e2] at h2
  have hp : (4 * n + 3).Prime := Nat.prime_iff_prime_int.mpr h1
  have hq : (8 * n + 7).Prime := Nat.prime_iff_prime_int.mpr h2
  exact ⟨hp, mersenne_comp n hn1 hq⟩
