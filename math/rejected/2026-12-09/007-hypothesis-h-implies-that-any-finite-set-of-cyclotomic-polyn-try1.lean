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
/-- For every finite set `N` of indices `k ≥ 2`, there are infinitely many natural numbers `m`
at which all cyclotomic values `Φ_k(m)`, `k ∈ N`, are simultaneously positive primes. -/
def Result : Prop :=
  ∀ N : Finset ℕ, (∀ k ∈ N, 2 ≤ k) →
    Set.Infinite {m : ℕ | ∀ k ∈ N,
      0 < (Polynomial.cyclotomic k ℤ).eval (m : ℤ) ∧
        Prime ((Polynomial.cyclotomic k ℤ).eval (m : ℤ))}

-- @@ Proof
theorem cyclo_eval_zero_prod (N : Finset ℕ) (hN : ∀ k ∈ N, 2 ≤ k) :
    (∏ f ∈ N.image (fun k => Polynomial.cyclotomic k ℤ), f).eval 0 = 1 := by
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro f hf
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
  show (Polynomial.cyclotomic k ℤ).eval 0 = 1
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.cyclotomic_coeff_zero ℤ (by have := hN k hk; omega)

theorem main : Hypothesis → Result := by
  intro H N hN
  have hirr : ∀ f ∈ N.image (fun k => Polynomial.cyclotomic k ℤ),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
    refine ⟨Polynomial.cyclotomic.irreducible (by have := hN k hk; omega), ?_⟩
    rw [(Polynomial.cyclotomic.monic k ℤ).leadingCoeff]
    exact one_pos
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ N.image (fun k => Polynomial.cyclotomic k ℤ), f).eval n) := by
    intro p hp
    refine ⟨0, ?_⟩
    rw [cyclo_eval_zero_prod N hN]
    intro hdvd
    have h1 := Int.eq_one_of_dvd_one (by positivity) hdvd
    have h2 := hp.two_le
    omega
  have hS := H (N.image (fun k => Polynomial.cyclotomic k ℤ)) hirr hfix
  refine hS.mono ?_
  intro m hm k hk
  exact hm _ (Finset.mem_image_of_mem _ hk)
