-- @@ Hyp
/-- The generating set `{z₁, …, zₙ, e^{z₁}, …, e^{zₙ}}`. -/
def schanuelGens {n : ℕ} (z : Fin n → ℂ) : Set ℂ :=
  Set.range z ∪ Set.range (fun i => Complex.exp (z i))

/-- Schanuel's conjecture: if `z₁, …, zₙ` are linearly independent over `ℚ`, then
`ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`.
This is stated as: the field contains `n` elements that are algebraically independent
over `ℚ`. Algebraic independence inside the subfield is the same as in `ℂ`, because
the inclusion map is an injective `ℚ`-algebra map. -/
def Hypothesis : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ f : Fin n → ℂ,
      (∀ i, f i ∈ IntermediateField.adjoin ℚ (schanuelGens z)) ∧
      AlgebraicIndependent ℚ f

-- @@ Stmt
/-- For every finite family of distinct primes `p₁, …, pₙ`, the field
`ℚ(log p₁, …, log pₙ)` has transcendence degree `n`: it contains `n` complex numbers
that are algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∃ f : Fin n → ℂ,
      (∀ i, f i ∈ IntermediateField.adjoin ℚ
        (Set.range fun i => ((Real.log (p i) : ℝ) : ℂ))) ∧
      AlgebraicIndependent ℚ f

-- @@ Proof
/-- Unique factorization: an integer relation among logarithms of distinct primes is trivial. -/
lemma int_rel_trivial {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (c : Fin n → ℤ)
    (hc : ∑ i, (c i : ℝ) * Real.log (p i) = 0) (j : Fin n) : c j = 0 := by
  have hpos : ∀ i, (0 : ℝ) < (p i : ℝ) := fun i => Nat.cast_pos.mpr (hp i).pos
  have hlog : ∀ e : Fin n → ℕ,
      Real.log ((∏ i, p i ^ e i : ℕ) : ℝ) = ∑ i, (e i : ℝ) * Real.log (p i) := by
    intro e
    push_cast
    rw [Real.log_prod]
    · exact Finset.sum_congr rfl (fun i _ => Real.log_pow _ _)
    · intro i _
      exact (pow_pos (hpos i) _).ne'
  have hf : ∀ i, (p i).factorization = Finsupp.single (p i) 1 := fun i => (hp i).factorization
  have hfac : ∀ e : Fin n → ℕ, (∏ i, p i ^ e i).factorization (p j) = e j := by
    intro e
    have key : (∏ i, p i ^ e i).factorization = ∑ i, (p i ^ e i).factorization :=
      Nat.factorization_prod (fun x _ => pow_ne_zero _ (hp x).ne_zero)
    have hsum : (∑ i, (p i ^ e i).factorization) (p j)
        = ∑ i, (p i ^ e i).factorization (p j) := by
      first
        | exact map_sum (Finsupp.applyAddHom (p j)) _ _
        | rw [Finsupp.finset_sum_apply]
        | simp
    rw [key, hsum]
    rw [Finset.sum_eq_single j]
    · simp [Nat.factorization_pow, hf]
    · intro b _ hb
      simp [Nat.factorization_pow, hf, Finsupp.single_apply, hinj.ne hb]
    · simp
  have ha : ∀ i, (c i : ℝ) = ((c i).toNat : ℝ) - ((-c i).toNat : ℝ) := by
    intro i
    have h1 : c i = ((c i).toNat : ℤ) - ((-c i).toNat : ℤ) := by omega
    exact_mod_cast h1
  have hsplit : ∑ i, ((c i).toNat : ℝ) * Real.log (p i)
      = ∑ i, ((-c i).toNat : ℝ) * Real.log (p i) := by
    have h3 : ∑ i, (c i : ℝ) * Real.log (p i)
        = ∑ i, ((c i).toNat : ℝ) * Real.log (p i)
          - ∑ i, ((-c i).toNat : ℝ) * Real.log (p i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [ha i]; ring)
    linarith
  have heq : ((∏ i, p i ^ (c i).toNat : ℕ) : ℝ) = ((∏ i, p i ^ (-c i).toNat : ℕ) : ℝ) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.mpr ?_) (Set.mem_Ioi.mpr ?_) ?_
    · exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ => pow_pos (hp i).pos _)
    · exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ => pow_pos (hp i).pos _)
    · rw [hlog, hlog]
      exact hsplit
  have hPN : ∏ i, p i ^ (c i).toNat = ∏ i, p i ^ (-c i).toNat := Nat.cast_injective heq
  have h1 : (∏ i, p i ^ (c i).toNat).factorization (p j) = (c j).toNat :=
    hfac (fun i => (c i).toNat)
  have h2 : (∏ i, p i ^ (-c i).toNat).factorization (p j) = (-c j).toNat :=
    hfac (fun i => (-c i).toNat)
  rw [hPN] at h1
  omega

/-- The logarithms of distinct primes are linearly independent over `ℚ` inside `ℂ`. -/
lemma log_primes_linIndep {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i => ((Real.log (p i) : ℝ) : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  have hR : ∑ i, (g i : ℝ) * Real.log (p i) = 0 := by
    have h2 : ((∑ i, (g i : ℝ) * Real.log (p i) : ℝ) : ℂ)
        = ∑ i, g i • ((Real.log (p i) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Rat.smul_def]
    have h3 := h2.trans hg
    exact Complex.ofReal_eq_zero.mp h3
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∏ k, (g k).den := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact Finset.prod_pos (fun k _ => Nat.pos_of_ne_zero (g k).den_nz)
  have hint : ∀ k, ∃ c : ℤ, (c : ℚ) = g k * D := by
    intro k
    have hdvd : (g k).den ∣ D := by
      rw [hD]
      exact Finset.dvd_prod_of_mem (fun k => (g k).den) (Finset.mem_univ k)
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(g k).num * m, ?_⟩
    rw [hm]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose c hc using hint
  have hcR : ∀ k, (c k : ℝ) = (g k : ℝ) * D := by
    intro k
    exact_mod_cast hc k
  have hsumc : ∑ k, (c k : ℝ) * Real.log (p k) = 0 := by
    have h4 : ∑ k, (c k : ℝ) * Real.log (p k)
        = (D : ℝ) * ∑ k, (g k : ℝ) * Real.log (p k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [hcR k]; ring)
    rw [h4, hR, mul_zero]
  have hc0 := int_rel_trivial p hp hinj c hsumc i0
  have h5 : g i0 * D = 0 := by rw [← hc i0, hc0, Int.cast_zero]
  rcases mul_eq_zero.mp h5 with h | h
  · exact h
  · exact absurd h (by exact_mod_cast hDpos.ne')

theorem main : Hypothesis → Result := by
  intro H n p hp hinj
  have hli : LinearIndependent ℚ (fun i => ((Real.log (p i) : ℝ) : ℂ)) :=
    log_primes_linIndep p hp hinj
  obtain ⟨f, hf, hind⟩ := H n _ hli
  refine ⟨f, fun i => ?_, hind⟩
  have hle : IntermediateField.adjoin ℚ
        (schanuelGens (fun i => ((Real.log (p i) : ℝ) : ℂ)))
      ≤ IntermediateField.adjoin ℚ (Set.range (fun i => ((Real.log (p i) : ℝ) : ℂ))) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe]
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self k)
    · rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (hp k).pos),
        Complex.ofReal_natCast]
      exact natCast_mem _ _
  exact hle (hf i)
