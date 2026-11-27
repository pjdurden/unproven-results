-- @@ Hyp
/-- Prime power conjecture: every finite projective plane has prime power order. -/
def Hypothesis : Prop :=
  ∀ (P L : Type) [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L],
    IsPrimePow (Configuration.ProjectivePlane.order P L)

-- @@ Stmt
/-- If two finite projective planes satisfy `|Q| - 1 = k (|P| - 1)` with `k ≥ 2`, then the
order of the larger plane is at most `k (1 + sqrt (k + 1))`. -/
def Result : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (P L Q M : Type) [Membership P L] [Membership Q M]
      [Finite P] [Finite L] [Finite Q] [Finite M]
      [Configuration.ProjectivePlane P L] [Configuration.ProjectivePlane Q M],
      Nat.card Q - 1 = k * (Nat.card P - 1) →
      (Configuration.ProjectivePlane.order Q M : ℝ)
        ≤ (k : ℝ) * (1 + Real.sqrt ((k : ℝ) + 1))

-- @@ Proof
lemma cardPts (P L : Type) [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L] :
    Nat.card P = Configuration.ProjectivePlane.order P L ^ 2
      + Configuration.ProjectivePlane.order P L + 1 := by
  classical
  haveI := Fintype.ofFinite P
  first
    | exact Configuration.ProjectivePlane.card_points P L
    | (rw [Nat.card_eq_fintype_card]
       first
         | exact Configuration.ProjectivePlane.card_points P L
         | exact Configuration.ProjectivePlane.card_points ..)

lemma split (q r k : ℕ) (hq : IsPrimePow q) (h : q * (q + 1) = k * (r * (r + 1))) :
    q ∣ k * r ∨ q ∣ k * (r + 1) := by
  obtain ⟨p, a, hp, ha, hpa⟩ := (isPrimePow_nat_iff q).1 hq
  by_cases hpr : p ∣ r
  · left
    have hn : ¬ p ∣ r + 1 := by
      intro hd
      have h1 : p ∣ 1 := (Nat.dvd_add_right hpr).1 hd
      have h2 := Nat.le_of_dvd Nat.one_pos h1
      have h3 := hp.two_le
      omega
    have hc : Nat.Coprime q (r + 1) := by
      rw [← hpa]
      exact Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
    have hd : q ∣ (k * r) * (r + 1) := ⟨q + 1, by rw [h]; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right hc hd
  · right
    have hc : Nat.Coprime q r := by
      rw [← hpa]
      exact Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpr)
    have hd : q ∣ (k * (r + 1)) * r := ⟨q + 1, by rw [h]; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right hc hd

lemma caseA (q k u : ℤ) (hq : 1 ≤ q) (hk : 2 ≤ k) (hu : 0 ≤ u)
    (e : q * (k - u ^ 2) = k * (u - 1)) :
    ∃ w : ℤ, 0 ≤ w ∧ w ^ 2 ≤ k + 1 ∧ q ≤ k * (1 + w) := by
  have hd : 1 ≤ k - u ^ 2 := by
    by_contra hcon
    have h00 : k - u ^ 2 < 1 := not_le.1 hcon
    have h0 : 0 ≤ -(k - u ^ 2) := by linarith
    have h1 : 0 ≤ q * -(k - u ^ 2) := mul_nonneg (by linarith) h0
    have h2 : u ≤ 1 := by
      by_contra h
      have h' : 2 ≤ u := by omega
      have h3 : 0 < k * (u - 1) := mul_pos (by linarith) (by linarith)
      nlinarith
    have h3 : u ^ 2 ≤ 1 := by nlinarith
    linarith
  have hm : 0 ≤ q * (k - u ^ 2 - 1) := mul_nonneg (by linarith) (by linarith)
  have hle : q ≤ k * (u - 1) := by nlinarith
  exact ⟨u, hu, by linarith, by nlinarith⟩

lemma caseB (q k u : ℤ) (hq : 1 ≤ q) (hk : 2 ≤ k) (hu : 0 ≤ u)
    (e : q * (u ^ 2 - k) = k * (u + 1)) :
    ∃ w : ℤ, 0 ≤ w ∧ w ^ 2 ≤ k + 1 ∧ q ≤ k * (1 + w) := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = u ^ 2 - k := ⟨_, rfl⟩
  rw [← ht] at e
  have hpos : 0 < k * (u + 1) := mul_pos (by linarith) (by linarith)
  have hd : 1 ≤ t := by
    by_contra hcon
    have h0 : 0 ≤ -t := by omega
    have h1 : 0 ≤ q * -t := mul_nonneg (by linarith) h0
    nlinarith
  rcases lt_or_ge u t with h | h
  · refine ⟨0, le_refl _, by norm_num; linarith, ?_⟩
    by_contra hcon
    have hcon' : k < q := by
      have := not_le.1 hcon
      linarith
    have h1 : 0 < (q - k) * (u + 1) := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ q * (t - (u + 1)) := mul_nonneg (by linarith) (by omega)
    nlinarith
  · by_cases h1 : t = 1
    · rw [h1] at e ht
      refine ⟨u, hu, by linarith, ?_⟩
      nlinarith
    · have h2 : 2 ≤ t := by omega
      have hu2 : 2 ≤ u := le_trans h2 h
      refine ⟨u - 1, by linarith, by nlinarith, ?_⟩
      have h3 : 0 ≤ q * (t - 2) := mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ k * (u - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith

lemma arith (q r k : ℕ) (hk : 2 ≤ k) (hq : IsPrimePow q)
    (h : q * (q + 1) = k * (r * (r + 1))) :
    ∃ w : ℤ, 0 ≤ w ∧ w ^ 2 ≤ (k : ℤ) + 1 ∧ (q : ℤ) ≤ (k : ℤ) * (1 + w) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hqpos
  have hk2 : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  rcases split q r k hq h with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hE : q * (q + 1) = q * (u * (r + 1)) := by
      calc q * (q + 1) = k * (r * (r + 1)) := h
        _ = (k * r) * (r + 1) := by ring
        _ = (q * u) * (r + 1) := by rw [hu]
        _ = q * (u * (r + 1)) := by ring
    have hF : q + 1 = u * (r + 1) := Nat.eq_of_mul_eq_mul_left hqpos hE
    have E1 : (q : ℤ) + 1 = (u : ℤ) * ((r : ℤ) + 1) := by exact_mod_cast hF
    have E2 : (k : ℤ) * (r : ℤ) = (q : ℤ) * (u : ℤ) := by exact_mod_cast hu
    exact caseA (q : ℤ) (k : ℤ) (u : ℤ) hq1 hk2 (Int.natCast_nonneg u)
      (by linear_combination (k : ℤ) * E1 + (u : ℤ) * E2)
  · have hE : q * (q + 1) = q * (u * r) := by
      calc q * (q + 1) = k * (r * (r + 1)) := h
        _ = (k * (r + 1)) * r := by ring
        _ = (q * u) * r := by rw [hu]
        _ = q * (u * r) := by ring
    have hF : q + 1 = u * r := Nat.eq_of_mul_eq_mul_left hqpos hE
    have E1 : (q : ℤ) + 1 = (u : ℤ) * (r : ℤ) := by exact_mod_cast hF
    have E2 : (k : ℤ) * ((r : ℤ) + 1) = (q : ℤ) * (u : ℤ) := by exact_mod_cast hu
    exact caseB (q : ℤ) (k : ℤ) (u : ℤ) hq1 hk2 (Int.natCast_nonneg u)
      (by linear_combination (-(k : ℤ)) * E1 - (u : ℤ) * E2)

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro k hk P L Q M _ _ _ _ _ _ _ _ hc
  have hpp : IsPrimePow (Configuration.ProjectivePlane.order Q M) := hyp Q M
  rw [cardPts P L, cardPts Q M] at hc
  simp only [Nat.add_sub_cancel] at hc
  generalize Configuration.ProjectivePlane.order Q M = n at hc hpp ⊢
  generalize Configuration.ProjectivePlane.order P L = m at hc
  have h : n * (n + 1) = k * (m * (m + 1)) := by
    calc n * (n + 1) = n ^ 2 + n := by ring
      _ = k * (m ^ 2 + m) := hc
      _ = k * (m * (m + 1)) := by ring
  obtain ⟨w, hw0, hw, hn⟩ := arith n m k hk hpp h
  have hwR : (w : ℝ) ^ 2 ≤ (k : ℝ) + 1 := by exact_mod_cast hw
  have hnR : (n : ℝ) ≤ (k : ℝ) * (1 + (w : ℝ)) := by exact_mod_cast hn
  have hs : (w : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hwR)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfin : (k : ℝ) * (1 + (w : ℝ)) ≤ (k : ℝ) * (1 + Real.sqrt ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk0
  exact le_trans hnR hfin
