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
/-- For every finite list of positive rationals `a / b` (common denominator `b > 0`), there are
infinitely many primes `q` such that, for every `a` in the list, `(a / b) * (q + 1) - 1` is a
prime `p`, i.e. `b * (p + 1) = a * (q + 1)`. -/
def Result : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), 0 < b → (∀ a ∈ A, 0 < a) →
    Set.Infinite {q : ℕ | q.Prime ∧ ∀ a ∈ A, ∃ p : ℕ, p.Prime ∧ b * (p + 1) = a * (q + 1)}

-- @@ Proof
/-- The linear polynomial `a * X - 1`. -/
def linPoly (a : ℕ) : Polynomial ℤ := Polynomial.C (a : ℤ) * Polynomial.X + Polynomial.C (-1)

open Classical in
/-- The system of polynomials used: `b X - 1` together with `a X - 1` for `a ∈ A`. -/
def Sys (A : Finset ℕ) (b : ℕ) : Finset (Polynomial ℤ) := insert (linPoly b) (A.image linPoly)

lemma mem_Sys (A : Finset ℕ) (b : ℕ) (f : Polynomial ℤ) :
    f ∈ Sys A b ↔ f = linPoly b ∨ ∃ a ∈ A, linPoly a = f := by
  unfold Sys
  rw [Finset.mem_insert, Finset.mem_image]

lemma linPoly_eval (a : ℕ) (x : ℤ) : (linPoly a).eval x = (a : ℤ) * x - 1 := by
  simp only [linPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

lemma linPoly_coeff_zero (a : ℕ) : (linPoly a).coeff 0 = -1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, linPoly_eval]
  ring

lemma linPoly_lc (a : ℕ) (ha : 0 < a) : 0 < (linPoly a).leadingCoeff := by
  have h : (linPoly a).leadingCoeff = (a : ℤ) :=
    Polynomial.leadingCoeff_linear (by exact_mod_cast ha.ne')
  rw [h]
  exact_mod_cast ha

lemma linPoly_irr (a : ℕ) (ha : 0 < a) : Irreducible (linPoly a) := by
  have hprim : (linPoly a).IsPrimitive := by
    intro r hr
    have h0 := (Polynomial.C_dvd_iff_dvd_coeff r (linPoly a)).mp hr 0
    rw [linPoly_coeff_zero] at h0
    exact isUnit_of_dvd_unit (dvd_neg.mp h0) isUnit_one
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
  exact Polynomial.degree_linear (by exact_mod_cast ha.ne')

lemma val_of_pos_prime (a n : ℕ) (hpos : 0 < (linPoly a).eval (n : ℤ))
    (hpr : Prime ((linPoly a).eval (n : ℤ))) : 1 ≤ a * n ∧ Nat.Prime (a * n - 1) := by
  rw [linPoly_eval] at hpos hpr
  have h1 : 1 ≤ a * n := by
    have h : (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) := by linarith
    exact_mod_cast h
  refine ⟨h1, ?_⟩
  have hc : ((a * n - 1 : ℕ) : ℤ) = (a : ℤ) * (n : ℤ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
  rw [Nat.prime_iff_prime_int, hc]
  exact hpr

theorem main_nat (h : Hypothesis) (A : Finset ℕ) (b : ℕ) (hb : 0 < b) (hA : ∀ a ∈ A, 0 < a) :
    Set.Infinite {q : ℕ | q.Prime ∧ ∀ a ∈ A, ∃ p : ℕ, p.Prime ∧ b * (p + 1) = a * (q + 1)} := by
  have hirr : ∀ f ∈ Sys A b, Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rcases (mem_Sys A b f).mp hf with rfl | ⟨a, ha, rfl⟩
    · exact ⟨linPoly_irr b hb, linPoly_lc b hb⟩
    · exact ⟨linPoly_irr a (hA a ha), linPoly_lc a (hA a ha)⟩
  have hm : ∀ f ∈ Sys A b, f.eval 0 = -1 := by
    intro f hf
    rcases (mem_Sys A b f).mp hf with rfl | ⟨a, ha, rfl⟩
    · rw [linPoly_eval]; ring
    · rw [linPoly_eval]; ring
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ Sys A b, f).eval n) := by
    intro p hp
    refine ⟨0, ?_⟩
    have hprod : (∏ f ∈ Sys A b, f).eval 0 = (-1 : ℤ) ^ (Sys A b).card := by
      rw [Polynomial.eval_prod, ← Finset.prod_const]
      exact Finset.prod_congr rfl hm
    rw [hprod]
    intro hd
    have hu : IsUnit (p : ℤ) := isUnit_of_dvd_unit hd (isUnit_one.neg.pow _)
    have h2 := hp.two_le
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega
  have hinf := h (Sys A b) hirr hfix
  have key : ∀ n : ℕ, (∀ f ∈ Sys A b, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))) →
      (1 ≤ b * n ∧ Nat.Prime (b * n - 1)) ∧ ∀ a ∈ A, 1 ≤ a * n ∧ Nat.Prime (a * n - 1) := by
    intro n hn
    refine ⟨?_, ?_⟩
    · have hB := hn (linPoly b) ((mem_Sys A b _).mpr (Or.inl rfl))
      exact val_of_pos_prime b n hB.1 hB.2
    · intro a ha
      have hB := hn (linPoly a) ((mem_Sys A b _).mpr (Or.inr ⟨a, ha, rfl⟩))
      exact val_of_pos_prime a n hB.1 hB.2
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => b * n - 1) ?_ ?_ hinf
  · intro x hx y hy hxy
    have h1x := ((key x hx).1).1
    have h1y := ((key y hy).1).1
    have hxy' : b * x - 1 = b * y - 1 := hxy
    have hbxy : b * x = b * y := by
      calc b * x = b * x - 1 + 1 := (Nat.sub_add_cancel h1x).symm
        _ = b * y - 1 + 1 := by rw [hxy']
        _ = b * y := Nat.sub_add_cancel h1y
    exact Nat.eq_of_mul_eq_mul_left hb hbxy
  · intro n hn
    obtain ⟨⟨h1, h2⟩, hrest⟩ := key n hn
    show Nat.Prime (b * n - 1) ∧
      ∀ a ∈ A, ∃ p : ℕ, Nat.Prime p ∧ b * (p + 1) = a * (b * n - 1 + 1)
    refine ⟨h2, fun a ha => ?_⟩
    obtain ⟨h3, h4⟩ := hrest a ha
    refine ⟨a * n - 1, h4, ?_⟩
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h3]
    ring

theorem main : Hypothesis → Result := fun h A b hb hA => main_nat h A b hb hA
