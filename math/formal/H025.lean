/-- An odd covering system: a finite set `S` of distinct moduli, each odd and greater
than 1, together with a choice of residue `a n` for each modulus `n ∈ S`, such that every
integer lies in at least one class `a n mod n`. Distinctness comes from `S` being a
`Finset`. -/
def Hypothesis : Prop :=
  ∃ S : Finset ℕ, (∀ n ∈ S, Odd n ∧ 1 < n) ∧
    ∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]