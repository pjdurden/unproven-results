-- @@ Hyp
open Filter Topology Finset

/-- Sarnak's Möbius disjointness conjecture: for every topological dynamical system
`(X, T)` with `X` a compact metric space, `T` continuous and of zero topological entropy,
every continuous observable `f : X → ℝ` and every starting point `x`, the Möbius function
is asymptotically orthogonal to the sequence `n ↦ f (T^[n] x)`:
`(1/N) ∑_{n < N} μ(n) f(Tⁿ x) → 0`.
(Real-valued `f` is equivalent to complex-valued `f`, by taking real and imaginary parts.) -/
def Hypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      Tendsto
        (fun N : ℕ => (1 / (N : ℝ)) *
          ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
        atTop (𝓝 0)

-- @@ Stmt
open Filter Topology Finset

def Result : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ g : ℕ → ℝ, (∀ n, g (n + q) = g n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * g n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

abbrev Cyc (q : ℕ) : Type := {i : ℕ // i < q}

lemma ereal_le_zero_of_forall (E : EReal) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ n : ℕ, 0 < n → E ≤ ((L / n : ℝ) : EReal)) : E ≤ 0 := by
  by_contra hlt
  have hlt' : 0 < E := not_le.1 hlt
  obtain ⟨r, hr0, hrE⟩ := EReal.lt_iff_exists_real_btwn.1 hlt'
  have hr : (0:ℝ) < r := by exact_mod_cast hr0
  obtain ⟨n, hn⟩ := exists_nat_gt (L / r)
  have hnpos' : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg hL hr.le) hn
  have hnpos : 0 < n := by exact_mod_cast hnpos'
  have h1 : L / n < r := by
    rw [div_lt_iff₀ hnpos']
    rw [div_lt_iff₀ hr] at hn
    linarith
  have h2 : ((L / n : ℝ) : EReal) < (r : EReal) := by exact_mod_cast h1
  exact lt_irrefl E (lt_of_le_of_lt (h n hnpos) (h2.trans hrE))

lemma coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Fintype X] [Nonempty X]
    (T : X → X) (hT : Continuous T) : Dynamics.coverEntropy T Set.univ = 0 := by
  have hTu : UniformContinuous T := CompactSpace.uniformContinuous_of_continuous hT
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg T Set.univ_nonempty)
  rw [Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε hε => ?_
  try beta_reduce
  have hε2 : 0 < ε / 2 := half_pos hε
  haveI : SetRel.IsSymm ({p : X × X | dist p.1 p.2 < ε / 2} : SetRel X X) := ⟨by
    intro x y h
    have h' : dist x y < ε / 2 := h
    show dist y x < ε / 2
    exact (dist_comm y x).trans_lt h'⟩
  have hcov : ∀ n : ℕ, Dynamics.IsDynCoverOf T Set.univ
      ({p : X × X | dist p.1 p.2 < ε / 2} : SetRel X X) n
      ((Finset.univ : Finset X) : Set X) := by
    intro n
    unfold Dynamics.IsDynCoverOf
    intro x _
    first
      | refine ⟨x, Finset.mem_coe.2 (Finset.mem_univ x), ?_⟩
      | refine Set.mem_iUnion₂.2 ⟨x, Finset.mem_coe.2 (Finset.mem_univ x), ?_⟩
    first
      | (show (x, x) ∈ Dynamics.dynEntourage T _ n
         exact refl_mem_uniformity
           (Dynamics.dynEntourage_mem_uniformity hTu (Metric.dist_mem_uniformity hε2) n))
      | exact UniformSpace.mem_ball_self x
          (Dynamics.dynEntourage_mem_uniformity hTu (Metric.dist_mem_uniformity hε2) n)
      | (show (x, x) ∈ Dynamics.dynEntourage T _ n
         simp [Dynamics.dynEntourage, hε2])
  have hsub : SetRel.comp ({p : X × X | dist p.1 p.2 < ε / 2} : SetRel X X)
      ({p : X × X | dist p.1 p.2 < ε / 2} : SetRel X X) ⊆
      ({p : X × X | dist p.1 p.2 < ε} : SetRel X X) := by
    rintro ⟨a, c⟩ ⟨b, h1, h2⟩
    have h1' : dist a b < ε / 2 := h1
    have h2' : dist b c < ε / 2 := h2
    show dist a c < ε
    linarith [dist_triangle a b c]
  have hmono : Dynamics.coverEntropyEntourage T Set.univ
      ({p : X × X | dist p.1 p.2 < ε} : SetRel X X) ≤
      Dynamics.coverEntropyEntourage T Set.univ
      (SetRel.comp ({p : X × X | dist p.1 p.2 < ε / 2} : SetRel X X)
        ({p : X × X | dist p.1 p.2 < ε / 2} : SetRel X X)) :=
    Dynamics.coverEntropyEntourage_antitone T Set.univ hsub
  have hL : 0 ≤ Real.log (Fintype.card X) := Real.log_natCast_nonneg _
  apply ereal_le_zero_of_forall _ (Real.log (Fintype.card X)) hL
  intro n hn
  have hn' : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hb := (hcov n).coverEntropyEntourage_le_log_card_div (Set.mapsTo_univ _ _) hn'
  have hc : ENNReal.log ((Finset.univ : Finset X).card : ENNReal) =
      ((Real.log (Fintype.card X) : ℝ) : EReal) := by
    rw [Finset.card_univ]
    have hpos : Fintype.card X ≠ 0 := Fintype.card_ne_zero
    first
      | (rw [ENNReal.log_pos_real (by exact_mod_cast hpos) (ENNReal.natCast_ne_top _)]
         simp)
      | (rw [ENNReal.log_pos_real (by exact_mod_cast hpos) (ENNReal.natCast_ne_top _),
           ENNReal.toReal_natCast])
      | simp [ENNReal.log, hpos]
  have hd : ((Real.log (Fintype.card X) : ℝ) : EReal) / (n : EReal) =
      ((Real.log (Fintype.card X) / n : ℝ) : EReal) := by
    first
      | (rw [EReal.coe_div, EReal.coe_natCast])
      | norm_cast
      | simp [EReal.coe_div]
  rw [hc, hd] at hb
  exact hmono.trans hb

theorem main : Hypothesis → Result := by
  intro H q hq g hg
  have hk : ∀ m k : ℕ, g (m + q * k) = g m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add, mul_one, ← add_assoc, hg, ih]
  have hper : ∀ n : ℕ, g (n % q) = g n := by
    intro n
    have h := hk (n % q) (n / q)
    rw [Nat.mod_add_div] at h
    exact h.symm
  have hfin : Finite (Cyc q) := Finite.of_equiv _ Fin.equivSubtype
  let _ : Fintype (Cyc q) := Fintype.ofFinite _
  have : Nonempty (Cyc q) := ⟨⟨0, hq⟩⟩
  let T : Cyc q → Cyc q := fun x => ⟨(x.1 + 1) % q, Nat.mod_lt _ hq⟩
  have hT : Continuous T := continuous_of_discreteTopology
  have hent : Dynamics.coverEntropy T Set.univ = 0 := coverEntropy_finite_eq_zero T hT
  have hf : Continuous (fun y : Cyc q => g y.1) := continuous_of_discreteTopology
  have key := H (Cyc q) T hT hent (fun y : Cyc q => g y.1) hf ⟨0, hq⟩
  have hiter : ∀ n : ℕ, (T^[n] ⟨0, hq⟩).1 = n % q := by
    intro n
    induction n with
    | zero => exact (Nat.zero_mod q).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      show ((T^[n] ⟨0, hq⟩).1 + 1) % q = (n + 1) % q
      rw [ih, Nat.mod_add_mod]
  refine Tendsto.congr (fun N => ?_) key
  simp only [hiter, hper]
