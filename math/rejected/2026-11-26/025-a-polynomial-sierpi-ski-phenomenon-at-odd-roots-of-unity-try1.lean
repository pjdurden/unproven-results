-- @@ Hyp
/-- An odd covering system: a finite set `S` of distinct moduli, each odd and greater
than 1, together with a choice of residue `a n` for each modulus `n ∈ S`, such that every
integer lies in at least one class `a n mod n`. Distinctness comes from `S` being a
`Finset`. -/
def Hypothesis : Prop :=
  ∃ S : Finset ℕ, (∀ n ∈ S, Odd n ∧ 1 < n) ∧
    ∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]

-- @@ Stmt
/-- The primitive `n`-th root of unity `exp(2πi/n)`. -/
def primRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- Polynomial Sierpinski property: a single complex polynomial `K` such that every
member of the family `K * X^m + 1` vanishes at a primitive root of unity of odd order
greater than 1. -/
def Result : Prop :=
  ∃ K : Polynomial ℂ, ∀ m : ℕ, ∃ n : ℕ, Odd n ∧ 1 < n ∧
    (K * Polynomial.X ^ m + 1).eval (primRoot n) = 0

-- @@ Proof
theorem main : Hypothesis → Result := by
  rintro ⟨S, hS, a, ha⟩
  have hprim : ∀ n ∈ S, IsPrimitiveRoot (primRoot n) n := fun n hn =>
    Complex.isPrimitiveRoot_exp n (by have := (hS n hn).2; omega)
  have hinj : Set.InjOn primRoot (S : Set ℕ) := by
    intro n hn k hk h
    have h2 := hprim k (Finset.mem_coe.mp hk)
    rw [← h] at h2
    exact (hprim n (Finset.mem_coe.mp hn)).unique h2
  refine ⟨Lagrange.interpolate S primRoot (fun n => -(primRoot n ^ (-(a n)))), ?_⟩
  intro m
  obtain ⟨n, hn, hmod⟩ := ha (m : ℤ)
  refine ⟨n, (hS n hn).1, (hS n hn).2, ?_⟩
  have hK : Polynomial.eval (primRoot n)
      (Lagrange.interpolate S primRoot (fun n => -(primRoot n ^ (-(a n))))) =
      -(primRoot n ^ (-(a n))) := by
    apply Lagrange.eval_interpolate_at_node <;> assumption
  have hz0 : primRoot n ≠ 0 := Complex.exp_ne_zero _
  have hpow : primRoot n ^ n = 1 := (hprim n hn).pow_eq_one
  obtain ⟨k, hk⟩ := hmod.symm.dvd
  have key : primRoot n ^ (-(a n)) * primRoot n ^ m = 1 := by
    rw [← zpow_natCast (primRoot n) m, ← zpow_add₀ hz0,
      show -(a n) + (m : ℤ) = (n : ℤ) * k by linarith, zpow_mul, zpow_natCast, hpow,
      one_zpow]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, hK, neg_mul, key]
  norm_num
