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
/-- Every even number `k` is the difference of two primes in infinitely many ways:
there are infinitely many primes `p` with `p + k` prime. -/
def Result : Prop :=
  ∀ k : ℕ, Even k → Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime}

-- @@ Proof
open Polynomial

/-- The monic linear polynomial `X - a`. -/
def lin (a : ℤ) : ℤ[X] := X - C a

lemma lin_irred (a : ℤ) : Irreducible (lin a) := by
  unfold lin
  exact irreducible_X_sub_C a

lemma lin_lc (a : ℤ) : 0 < (lin a).leadingCoeff := by
  unfold lin
  rw [(monic_X_sub_C a).leadingCoeff]
  norm_num

lemma eval_lin (a n : ℤ) : (lin a).eval n = n - a := by
  simp [lin]

lemma prime_dvd_prod {p : ℤ} (hp : Prime p) (s : Finset ℤ[X]) (g : ℤ[X] → ℤ) :
    p ∣ ∏ f ∈ s, g f → ∃ f ∈ s, p ∣ g f := by
  classical
  induction s using Finset.induction_on
  next =>
    intro h
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  next a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨f, hf, hf2⟩ := ih h1
      exact ⟨f, Finset.mem_insert_of_mem hf, hf2⟩

lemma key (k : ℕ) (hk : Even k) (p : ℕ) (hp : p.Prime) :
    ∃ n : ℤ, ¬ ((p : ℤ) ∣ n) ∧ ¬ ((p : ℤ) ∣ n + k) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases h : (p : ℤ) ∣ 1 + k
  · refine ⟨2, ?_, ?_⟩
    · intro h2
      have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
      have h2le := hp.two_le
      have hp2 : p = 2 := by omega
      subst hp2
      obtain ⟨m, hm⟩ := hk
      subst hm
      push_cast at h
      omega
    · intro h2
      have h3 := dvd_sub h2 h
      have e : (2 : ℤ) + k - (1 + k) = 1 := by ring
      rw [e] at h3
      exact hpz.not_dvd_one h3
  · refine ⟨1, ?_, ?_⟩
    · exact hpz.not_dvd_one
    · exact h

theorem main : Hypothesis → Result := by
  intro H k hk
  have hmem : ∀ f ∈ ({lin 0, lin (-(k : ℤ))} : Finset ℤ[X]),
      f = lin 0 ∨ f = lin (-(k : ℤ)) := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    exact hf
  have h1 : ∀ f ∈ ({lin 0, lin (-(k : ℤ))} : Finset ℤ[X]),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rcases hmem f hf with rfl | rfl
    · exact ⟨lin_irred _, lin_lc _⟩
    · exact ⟨lin_irred _, lin_lc _⟩
  have h2 : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({lin 0, lin (-(k : ℤ))} : Finset ℤ[X]), f).eval n) := by
    intro p hp
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨n, hn1, hn2⟩ := key k hk p hp
    refine ⟨n, ?_⟩
    rw [Polynomial.eval_prod]
    intro hdvd
    obtain ⟨f, hf, hfd⟩ := prime_dvd_prod hpz _ (fun f => f.eval n) hdvd
    rcases hmem f hf with rfl | rfl
    · rw [eval_lin, sub_zero] at hfd
      exact hn1 hfd
    · rw [eval_lin, sub_neg_eq_add] at hfd
      exact hn2 hfd
  have hinf := H _ h1 h2
  apply hinf.mono
  intro n hn
  have hn' : ∀ f ∈ ({lin 0, lin (-(k : ℤ))} : Finset ℤ[X]),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := hn
  have ha := hn' (lin 0) (Finset.mem_insert_self _ _)
  have hb := hn' (lin (-(k : ℤ)))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [eval_lin, sub_zero] at ha
  rw [eval_lin, sub_neg_eq_add] at hb
  refine ⟨Nat.prime_iff_prime_int.mpr ha.2, Nat.prime_iff_prime_int.mpr ?_⟩
  push_cast
  exact hb.2
