-- @@ Hyp
/-- The Erdős–Ulam problem: there is a dense subset of the Euclidean plane
all of whose pairwise Euclidean distances are rational numbers. -/
def Hypothesis : Prop :=
  ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
    Dense S ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q : ℝ)

-- @@ Stmt
/-- For every prime `p`, radius `R` and `ε > 0` there is a plane set, dense in the disc of
radius `R`, all of whose distances are rational numbers of `p`-adic absolute value
less than `ε`. -/
def Result : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : ℝ) (ε : ℚ), 0 < ε →
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Metric.ball 0 R ⊆ closure S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q : ℝ) ∧ padicNorm p q < ε

-- @@ Proof
abbrev Pl := EuclideanSpace ℝ (Fin 2)

theorem dsq (x y : Pl) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  have h : dist x y = Real.sqrt (∑ i : Fin 2, dist (x i) (y i) ^ 2) :=
    EuclideanSpace.dist_eq x y
  have h0 : 0 ≤ ∑ i : Fin 2, dist (x i) (y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (dist (x i) (y i)))
  rw [h, Real.sq_sqrt h0, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem near (S : Set Pl) (hS : Dense S) (s t : ℝ) :
    ∃ x ∈ S, s - 1/10 < x 0 ∧ x 0 < s + 1/10 ∧ t - 1/10 < x 1 ∧ x 1 < t + 1/10 := by
  obtain ⟨x, hx, hd⟩ := hS.exists_dist_lt (!₂[s, t] : Pl) (show (0:ℝ) < 1/10 by norm_num)
  have h := dsq (!₂[s, t] : Pl) x
  have e0 : (!₂[s, t] : Pl) 0 = s := by simp
  have e1 : (!₂[s, t] : Pl) 1 = t := by simp
  rw [e0, e1] at h
  have hnn : 0 ≤ dist (!₂[s, t] : Pl) x := dist_nonneg
  have h2 : dist (!₂[s, t] : Pl) x ^ 2 < 1/100 := by nlinarith
  rw [h] at h2
  refine ⟨x, hx, ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (s - x 0 - 1/10), sq_nonneg (t - x 1)]
  · nlinarith [sq_nonneg (s - x 0 + 1/10), sq_nonneg (t - x 1)]
  · nlinarith [sq_nonneg (t - x 1 - 1/10), sq_nonneg (s - x 0)]
  · nlinarith [sq_nonneg (t - x 1 + 1/10), sq_nonneg (s - x 0)]

theorem gram (a0 a1 b0 b1 A B C : ℝ) (hA : A = a0^2 + a1^2) (hB : B = b0^2 + b1^2)
    (hC : C = (a0 - b0)^2 + (a1 - b1)^2) :
    A * B - ((A + B - C)/2)^2 = (a0 * b1 - a1 * b0)^2 := by
  rw [hA, hB, hC]; ring

theorem dsq' (o x y : Pl) : dist x y ^ 2 =
    ((x 0 - o 0) - (y 0 - o 0)) ^ 2 + ((x 1 - o 1) - (y 1 - o 1)) ^ 2 := by
  rw [dsq x y]; ring

theorem triple (S : Set Pl) (hS : Dense S) :
    ∃ o ∈ S, ∃ a ∈ S, ∃ b ∈ S,
      dist a o ^ 2 * dist b o ^ 2
        - ((dist a o ^ 2 + dist b o ^ 2 - dist a b ^ 2)/2)^2 ≠ 0 := by
  obtain ⟨o, ho, o1, o2, o3, o4⟩ := near S hS 0 0
  obtain ⟨a, ha, a1, a2, a3, a4⟩ := near S hS 1 0
  obtain ⟨b, hb, b1, b2, b3, b4⟩ := near S hS 0 1
  refine ⟨o, ho, a, ha, b, hb, ?_⟩
  rw [gram (a 0 - o 0) (a 1 - o 1) (b 0 - o 0) (b 1 - o 1) _ _ _
    (dsq a o) (dsq b o) (dsq' o a b)]
  apply pow_ne_zero
  have p1 : 4/5 < a 0 - o 0 := by linarith
  have p2 : 4/5 < b 1 - o 1 := by linarith
  have r1 : a 1 - o 1 < 1/5 := by linarith
  have r2 : -(1/5) < a 1 - o 1 := by linarith
  have s1 : b 0 - o 0 < 1/5 := by linarith
  have s2 : -(1/5) < b 0 - o 0 := by linarith
  generalize a 0 - o 0 = P at *
  generalize b 1 - o 1 = Q at *
  generalize a 1 - o 1 = r at *
  generalize b 0 - o 0 = s at *
  have k1 : 0 < (P - 4/5) * (Q - 4/5) := mul_pos (by linarith) (by linarith)
  have k2 : 0 < (1/5 - r) * (1/5 + s) := mul_pos (by linarith) (by linarith)
  have k3 : 0 < (1/5 + r) * (1/5 - s) := mul_pos (by linarith) (by linarith)
  apply ne_of_gt
  nlinarith

theorem alg (a0 a1 b0 b1 x0 x1 y0 y1 A B C r r' s s' t t' D : ℝ)
    (hA : A = a0^2 + a1^2) (hB : B = b0^2 + b1^2)
    (hC : C = (a0 - b0)^2 + (a1 - b1)^2)
    (hr : r = x0^2 + x1^2) (hr' : r' = y0^2 + y1^2)
    (hs : s = (x0 - a0)^2 + (x1 - a1)^2) (hs' : s' = (y0 - a0)^2 + (y1 - a1)^2)
    (ht : t = (x0 - b0)^2 + (x1 - b1)^2) (ht' : t' = (y0 - b0)^2 + (y1 - b1)^2)
    (hD : D = (x0 - y0)^2 + (x1 - y1)^2) :
    2 * (A * B - ((A + B - C)/2)^2) * D =
      2 * (A * B - ((A + B - C)/2)^2) * (r + r')
        - (B * ((r + A - s) * (r' + A - s'))
          - (A + B - C)/2 * ((r + A - s) * (r' + B - t') + (r + B - t) * (r' + A - s'))
          + A * ((r + B - t) * (r' + B - t'))) := by
  have e1 : (A + B - C)/2 = a0 * b0 + a1 * b1 := by rw [hA, hB, hC]; ring
  have e2 : r + A - s = 2 * (x0 * a0 + x1 * a1) := by rw [hr, hA, hs]; ring
  have e3 : r' + A - s' = 2 * (y0 * a0 + y1 * a1) := by rw [hr', hA, hs']; ring
  have e4 : r + B - t = 2 * (x0 * b0 + x1 * b1) := by rw [hr, hB, ht]; ring
  have e5 : r' + B - t' = 2 * (y0 * b0 + y1 * b1) := by rw [hr', hB, ht']; ring
  rw [e1, e2, e3, e4, e5, hA, hB, hr, hr', hD]
  ring

theorem solveD (Δ G A B r r' P1 P2 P3 D i : ℚ) (hi : i * (2 * Δ) = 1)
    (h : 2 * Δ * D = 2 * Δ * (r + r') - (B * P1 - G * P2 + A * P3)) :
    D = r + r' + (-B * i) * P1 + (G * i) * P2 + (-A * i) * P3 := by
  linear_combination i * h - (D - r - r') * hi

theorem lin (ν : AbsoluteValue ℚ ℚ) (A r s X : ℚ) (hX : 1 ≤ X)
    (hr : ν r ≤ X) (hs : ν s ≤ X) : ν (r + A - s) ≤ (2 + ν A) * X := by
  have h1 := ν.add_le (r + A) (-s)
  have h2 := ν.add_le r A
  have h3 : ν (-s) = ν s := ν.map_neg s
  have h4 := mul_nonneg (ν.nonneg A) (sub_nonneg.2 hX)
  rw [← sub_eq_add_neg] at h1
  nlinarith

theorem mulb (ν : AbsoluteValue ℚ ℚ) (x y c d X X' : ℚ) (hx : ν x ≤ c * X)
    (hy : ν y ≤ d * X') : ν (x * y) ≤ c * d * (X * X') := by
  have h0 : 0 ≤ c * X := le_trans (ν.nonneg x) hx
  rw [ν.map_mul]
  calc ν x * ν y ≤ (c * X) * (d * X') := mul_le_mul hx hy (ν.nonneg _) h0
    _ = c * d * (X * X') := by ring

theorem bnd (ν : AbsoluteValue ℚ ℚ) (u v w A B : ℚ) :
    ∃ K : ℚ, ∀ r r' s s' t t' X X' : ℚ, 1 ≤ X → 1 ≤ X' →
      ν r ≤ X → ν s ≤ X → ν t ≤ X → ν r' ≤ X' → ν s' ≤ X' → ν t' ≤ X' →
      ν (r + r' + u * ((r + A - s) * (r' + A - s'))
        + v * ((r + A - s) * (r' + B - t') + (r + B - t) * (r' + A - s'))
        + w * ((r + B - t) * (r' + B - t'))) ≤ K * (X * X') := by
  refine ⟨2 + ν u * ((2 + ν A) * (2 + ν A))
    + ν v * ((2 + ν A) * (2 + ν B) + (2 + ν B) * (2 + ν A))
    + ν w * ((2 + ν B) * (2 + ν B)), ?_⟩
  intro r r' s s' t t' X X' hX hX' hr hs ht hr' hs' ht'
  have a1 := lin ν A r s X hX hr hs
  have a2 := lin ν A r' s' X' hX' hr' hs'
  have b1 := lin ν B r t X hX hr ht
  have b2 := lin ν B r' t' X' hX' hr' ht'
  have m1 := mulb ν _ _ _ _ _ _ a1 a2
  have m2 := mulb ν _ _ _ _ _ _ a1 b2
  have m3 := mulb ν _ _ _ _ _ _ b1 a2
  have m4 := mulb ν _ _ _ _ _ _ b1 b2
  generalize (r + A - s) * (r' + A - s') = P1 at *
  generalize (r + A - s) * (r' + B - t') = P2 at *
  generalize (r + B - t) * (r' + A - s') = P3 at *
  generalize (r + B - t) * (r' + B - t') = P4 at *
  have k1 : ν (r + r') ≤ 2 * (X * X') := by
    have := ν.add_le r r'
    have l1 : 0 ≤ X * (X' - 1) := mul_nonneg (by linarith) (by linarith)
    have l2 : 0 ≤ X' * (X - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have k2 : ν (u * P1) ≤ ν u * ((2 + ν A) * (2 + ν A) * (X * X')) := by
    rw [ν.map_mul]
    exact mul_le_mul_of_nonneg_left m1 (ν.nonneg u)
  have k3 : ν (v * (P2 + P3)) ≤ ν v * ((2 + ν A) * (2 + ν B) * (X * X')
      + (2 + ν B) * (2 + ν A) * (X * X')) := by
    rw [ν.map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_trans (ν.add_le P2 P3) (add_le_add m2 m3)) (ν.nonneg v)
  have k4 : ν (w * P4) ≤ ν w * ((2 + ν B) * (2 + ν B) * (X * X')) := by
    rw [ν.map_mul]
    exact mul_le_mul_of_nonneg_left m4 (ν.nonneg w)
  have t1 := ν.add_le (r + r' + u * P1 + v * (P2 + P3)) (w * P4)
  have t2 := ν.add_le (r + r' + u * P1) (v * (P2 + P3))
  have t3 := ν.add_le (r + r') (u * P1)
  calc ν (r + r' + u * P1 + v * (P2 + P3) + w * P4)
      ≤ ν (r + r') + ν (u * P1) + ν (v * (P2 + P3)) + ν (w * P4) := by linarith
    _ ≤ 2 * (X * X') + ν u * ((2 + ν A) * (2 + ν A) * (X * X'))
        + ν v * ((2 + ν A) * (2 + ν B) * (X * X') + (2 + ν B) * (2 + ν A) * (X * X'))
        + ν w * ((2 + ν B) * (2 + ν B) * (X * X')) :=
        add_le_add (add_le_add (add_le_add k1 k2) k3) k4
    _ = _ := by ring

theorem sqb (ν : AbsoluteValue ℚ ℚ) (x m : ℚ) (h : ν x ≤ m) : ν (x ^ 2) ≤ m ^ 2 := by
  have h0 := ν.nonneg x
  rw [pow_two, ν.map_mul]
  nlinarith

theorem core (ν : AbsoluteValue ℚ ℚ) (S : Set Pl) (q : Pl → Pl → ℚ)
    (hq : ∀ x y, x ∈ S → y ∈ S → dist x y = (q x y : ℝ))
    (o a b : Pl) (ho : o ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hΔ : dist a o ^ 2 * dist b o ^ 2
        - ((dist a o ^ 2 + dist b o ^ 2 - dist a b ^ 2)/2)^2 ≠ 0) :
    ∃ K : ℚ, ∀ z ∈ S, ∀ w ∈ S, ∀ m m' : ℚ, 1 ≤ m → 1 ≤ m' →
      ν (q z o) ≤ m → ν (q z a) ≤ m → ν (q z b) ≤ m →
      ν (q w o) ≤ m' → ν (q w a) ≤ m' → ν (q w b) ≤ m' →
      ν (q z w) ^ 2 ≤ K * (m * m') ^ 2 := by
  rw [hq a o ha ho, hq b o hb ho, hq a b ha hb] at hΔ
  have hΔ' : q a o ^ 2 * q b o ^ 2
      - ((q a o ^ 2 + q b o ^ 2 - q a b ^ 2)/2)^2 ≠ 0 := by
    exact_mod_cast hΔ
  obtain ⟨i, hi⟩ : ∃ i : ℚ, i * (2 * (q a o ^ 2 * q b o ^ 2
      - ((q a o ^ 2 + q b o ^ 2 - q a b ^ 2)/2)^2)) = 1 :=
    ⟨_, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hΔ')⟩
  obtain ⟨K, hK⟩ := bnd ν (-(q b o ^ 2) * i) ((q a o ^ 2 + q b o ^ 2 - q a b ^ 2)/2 * i)
    (-(q a o ^ 2) * i) (q a o ^ 2) (q b o ^ 2)
  refine ⟨K, ?_⟩
  intro z hz w hw m m' hm hm' h1 h2 h3 h1' h2' h3'
  have Rr := alg (a 0 - o 0) (a 1 - o 1) (b 0 - o 0) (b 1 - o 1)
    (z 0 - o 0) (z 1 - o 1) (w 0 - o 0) (w 1 - o 1)
    _ _ _ _ _ _ _ _ _ _ (dsq a o) (dsq b o) (dsq' o a b) (dsq z o) (dsq w o)
    (dsq' o z a) (dsq' o w a) (dsq' o z b) (dsq' o w b) (dsq' o z w)
  rw [hq a o ha ho, hq b o hb ho, hq a b ha hb, hq z o hz ho, hq w o hw ho,
    hq z a hz ha, hq w a hw ha, hq z b hz hb, hq w b hw hb, hq z w hz hw] at Rr
  have Rq : 2 * (q a o ^ 2 * q b o ^ 2
        - ((q a o ^ 2 + q b o ^ 2 - q a b ^ 2)/2)^2) * q z w ^ 2 =
      2 * (q a o ^ 2 * q b o ^ 2
        - ((q a o ^ 2 + q b o ^ 2 - q a b ^ 2)/2)^2) * (q z o ^ 2 + q w o ^ 2)
        - (q b o ^ 2 * ((q z o ^ 2 + q a o ^ 2 - q z a ^ 2)
              * (q w o ^ 2 + q a o ^ 2 - q w a ^ 2))
          - (q a o ^ 2 + q b o ^ 2 - q a b ^ 2)/2
            * ((q z o ^ 2 + q a o ^ 2 - q z a ^ 2) * (q w o ^ 2 + q b o ^ 2 - q w b ^ 2)
              + (q z o ^ 2 + q b o ^ 2 - q z b ^ 2) * (q w o ^ 2 + q a o ^ 2 - q w a ^ 2))
          + q a o ^ 2 * ((q z o ^ 2 + q b o ^ 2 - q z b ^ 2)
              * (q w o ^ 2 + q b o ^ 2 - q w b ^ 2))) := by
    exact_mod_cast Rr
  have hD := solveD _ _ _ _ _ _ _ _ _ _ i hi Rq
  have hB := hK (q z o ^ 2) (q w o ^ 2) (q z a ^ 2) (q w a ^ 2) (q z b ^ 2) (q w b ^ 2)
    (m ^ 2) (m' ^ 2) (by nlinarith) (by nlinarith)
    (sqb ν _ _ h1) (sqb ν _ _ h2) (sqb ν _ _ h3)
    (sqb ν _ _ h1') (sqb ν _ _ h2') (sqb ν _ _ h3')
  rw [← hD] at hB
  have e : ν (q z w ^ 2) = ν (q z w) ^ 2 := by
    rw [pow_two, ν.map_mul, pow_two]
  rw [e] at hB
  calc ν (q z w) ^ 2 ≤ K * (m ^ 2 * m' ^ 2) := hB
    _ = K * (m * m') ^ 2 := by ring

/-- Inversion in the unit circle about `c`. -/
def ginv (c x : Pl) : Pl := c + (dist x c ^ 2)⁻¹ • (x - c)

theorem ginv_sub (c x : Pl) : ginv c x - c = (dist x c ^ 2)⁻¹ • (x - c) := by
  unfold ginv
  abel

theorem ginv_dist (c x : Pl) (h : x ≠ c) : dist (ginv c x) c = (dist x c)⁻¹ := by
  have hne : dist x c ≠ 0 := dist_ne_zero.2 h
  have h0 : 0 ≤ (dist x c ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  calc dist (ginv c x) c = ‖ginv c x - c‖ := dist_eq_norm _ _
    _ = ‖(dist x c ^ 2)⁻¹ • (x - c)‖ := by rw [ginv_sub]
    _ = (dist x c ^ 2)⁻¹ * ‖x - c‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
    _ = (dist x c ^ 2)⁻¹ * dist x c := by rw [dist_eq_norm x c]
    _ = (dist x c)⁻¹ := by
        rw [pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

theorem ginv_ne (c x : Pl) (h : x ≠ c) : ginv c x ≠ c := by
  apply dist_ne_zero.1
  rw [ginv_dist c x h]
  exact inv_ne_zero (dist_ne_zero.2 h)

theorem ginv_ginv (c x : Pl) (h : x ≠ c) : ginv c (ginv c x) = x := by
  have hne : dist x c ≠ 0 := dist_ne_zero.2 h
  have e : ((dist x c)⁻¹ ^ 2)⁻¹ * (dist x c ^ 2)⁻¹ = 1 := by
    rw [inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 hne)]
  show c + (dist (ginv c x) c ^ 2)⁻¹ • (ginv c x - c) = x
  rw [ginv_dist c x h, ginv_sub, smul_smul, e, one_smul]
  abel

theorem ginv_cont (c x : Pl) (h : x ≠ c) : ContinuousAt (ginv c) x := by
  have hne : dist x c ^ 2 ≠ 0 := pow_ne_zero 2 (dist_ne_zero.2 h)
  have h1 : ContinuousAt (fun y : Pl => dist y c ^ 2) x := by fun_prop
  have h2 : ContinuousAt (fun y : Pl => y - c) x := by fun_prop
  have h3 : ContinuousAt (fun y : Pl => (dist y c ^ 2)⁻¹) x := h1.inv₀ hne
  have h4 : ContinuousAt (fun y : Pl => c + (dist y c ^ 2)⁻¹ • (y - c)) x :=
    continuousAt_const.add (h3.smul h2)
  exact h4

theorem algI (x0 x1 y0 y1 s t : ℝ) (hs : s * (x0^2 + x1^2) = 1)
    (ht : t * (y0^2 + y1^2) = 1) :
    (s * x0 - t * y0)^2 + (s * x1 - t * y1)^2
      = ((x0 - y0)^2 + (x1 - y1)^2) * (s * t) := by
  linear_combination (s - t) * hs + (t - s) * ht

theorem ginv_apply (c x : Pl) (i : Fin 2) :
    (ginv c x) i = c i + (dist x c ^ 2)⁻¹ * (x i - c i) := by
  simp [ginv]

theorem ginv_dist_dist (c z w : Pl) (hz : z ≠ c) (hw : w ≠ c) :
    dist (ginv c z) (ginv c w) = dist z w / (dist z c * dist w c) := by
  have nz : dist z c ≠ 0 := dist_ne_zero.2 hz
  have nw : dist w c ≠ 0 := dist_ne_zero.2 hw
  have hs : (dist z c ^ 2)⁻¹ * ((z 0 - c 0)^2 + (z 1 - c 1)^2) = 1 := by
    rw [← dsq z c]
    exact inv_mul_cancel₀ (pow_ne_zero 2 nz)
  have ht : (dist w c ^ 2)⁻¹ * ((w 0 - c 0)^2 + (w 1 - c 1)^2) = 1 := by
    rw [← dsq w c]
    exact inv_mul_cancel₀ (pow_ne_zero 2 nw)
  have key := algI _ _ _ _ _ _ hs ht
  have hsq : dist (ginv c z) (ginv c w) ^ 2
      = (dist z w / (dist z c * dist w c)) ^ 2 := by
    have e1 : dist (ginv c z) (ginv c w) ^ 2
        = dist z w ^ 2 * ((dist z c ^ 2)⁻¹ * (dist w c ^ 2)⁻¹) := by
      rw [dsq' c z w, ← key, dsq' c (ginv c z) (ginv c w)]
      simp only [ginv_apply]
      ring
    rw [e1, div_pow, mul_pow, div_eq_mul_inv, mul_inv]
  have n1 : 0 ≤ dist (ginv c z) (ginv c w) := dist_nonneg
  have n2 : 0 ≤ dist z w / (dist z c * dist w c) :=
    div_nonneg dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)
  calc dist (ginv c z) (ginv c w)
      = Real.sqrt (dist (ginv c z) (ginv c w) ^ 2) := (Real.sqrt_sq n1).symm
    _ = Real.sqrt ((dist z w / (dist z c * dist w c)) ^ 2) := by rw [hsq]
    _ = _ := Real.sqrt_sq n2

theorem invStep (A : Set Pl) (c : Pl) (hA : ∀ z ∈ A, z ≠ c)
    (hne : (interior (closure A)).Nonempty) :
    (interior (closure (ginv c '' A))).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨z, hzU, hzA⟩ := mem_closure_iff.1 (interior_subset hu) _ isOpen_interior hu
  have hzc := hA z hzA
  have hco : ContinuousOn (ginv c) ({c}ᶜ : Set Pl) := by
    intro x hx
    exact (ginv_cont c x (by simpa using hx)).continuousWithinAt
  have hV : IsOpen (({c}ᶜ : Set Pl) ∩ ginv c ⁻¹' interior (closure A)) :=
    hco.isOpen_inter_preimage isOpen_compl_singleton isOpen_interior
  have hsub : (({c}ᶜ : Set Pl) ∩ ginv c ⁻¹' interior (closure A))
      ⊆ closure (ginv c '' A) := by
    rintro x ⟨hxc, hxU⟩
    have hx : x ≠ c := by simpa using hxc
    have hcl : ginv c x ∈ closure A := interior_subset hxU
    have hm := (ginv_cont c (ginv c x)
      (ginv_ne c x hx)).continuousWithinAt.mem_closure_image hcl
    rw [ginv_ginv c x hx] at hm
    exact hm
  refine ⟨ginv c z, interior_maximal hsub hV ⟨?_, ?_⟩⟩
  · simpa using ginv_ne c z hzc
  · show ginv c (ginv c z) ∈ interior (closure A)
    rw [ginv_ginv c z hzc]
    exact hzU

/-- The four heights of a point. -/
def hh (q : Pl → Pl → ℚ) (o a b : Pl) (i : Fin 4) (z : Pl) : ℚ :=
  (![1, q z o, q z a, q z b] : Fin 4 → ℚ) i

/-- Points of `S` whose largest height is the `i`-th one. -/
def TT (ν : AbsoluteValue ℚ ℚ) (S : Set Pl) (q : Pl → Pl → ℚ) (o a b : Pl)
    (i : Fin 4) : Set Pl :=
  {z | z ∈ S ∧ ∀ j, ν (hh q o a b j z) ≤ ν (hh q o a b i z)}

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS, hrat⟩ p hp R ε hε
  haveI : Fact p.Prime := ⟨hp⟩
  have hex : ∀ x y : Pl, ∃ q : ℚ, x ∈ S → y ∈ S → dist x y = (q : ℝ) := by
    intro x y
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · obtain ⟨q, hq⟩ := hrat x hx y hy
        exact ⟨q, fun _ _ => hq⟩
      · exact ⟨0, fun _ h => absurd h hy⟩
    · exact ⟨0, fun h _ => absurd h hx⟩
  choose q hq using hex
  obtain ⟨o, ho, a, ha, b, hb, hΔ⟩ := triple S hS
  obtain ⟨ν, hν⟩ : ∃ ν : AbsoluteValue ℚ ℚ, ∀ x, ν x = padicNorm p x :=
    ⟨IsAbsoluteValue.toAbsoluteValue (padicNorm p), fun _ => rfl⟩
  obtain ⟨K, hK⟩ := core ν S q hq o a b ho ha hb hΔ
  have hT : (⋃ i, TT ν S q o a b i) = S := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hz
      obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin 4 => ν (hh q o a b j z))
      exact ⟨i, hz, hi⟩
  have hU : (⋃ i, closure (TT ν S q o a b i)) = Set.univ := by
    rw [← closure_iUnion_of_finite, hT]
    exact hS.closure_eq
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i => closure (TT ν S q o a b i)) (fun _ => isClosed_closure) hU
  have hone : ∀ i, ∀ z ∈ TT ν S q o a b i, 1 ≤ ν (hh q o a b i z) := by
    intro i z hz
    have h0 := hz.2 0
    have e : hh q o a b 0 z = 1 := rfl
    rw [e, ν.map_one] at h0
    exact h0
  have hc : ∀ c ∈ S, ∀ i, (∀ z, hh q o a b i z = q z c) →
      (interior (closure (TT ν S q o a b i))).Nonempty →
      ∃ g : Pl → Pl, (interior (closure (g '' TT ν S q o a b i))).Nonempty ∧
        ∀ z ∈ TT ν S q o a b i, ∀ w ∈ TT ν S q o a b i,
          dist (g z) (g w)
            = ((q z w / (hh q o a b i z * hh q o a b i w) : ℚ) : ℝ) := by
    intro c hcS i hic hne
    have hA : ∀ z ∈ TT ν S q o a b i, z ≠ c := by
      intro z hz hzc
      have h1 := hone i z hz
      have h2 := hq z c hz.1 hcS
      have h3 : dist z c = 0 := by rw [hzc, dist_self]
      rw [h3] at h2
      have h4 : q z c = 0 := by exact_mod_cast h2.symm
      rw [hic z, h4, ν.map_zero] at h1
      linarith
    refine ⟨ginv c, invStep _ c hA hne, ?_⟩
    intro z hz w hw
    rw [ginv_dist_dist c z w (hA z hz) (hA w hw), hq z w hz.1 hw.1,
      hq z c hz.1 hcS, hq w c hw.1 hcS, hic z, hic w, Rat.cast_div, Rat.cast_mul]
  have hg : ∃ g : Pl → Pl, (interior (closure (g '' TT ν S q o a b i))).Nonempty ∧
      ∀ z ∈ TT ν S q o a b i, ∀ w ∈ TT ν S q o a b i,
        dist (g z) (g w)
          = ((q z w / (hh q o a b i z * hh q o a b i w) : ℚ) : ℝ) := by
    have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with h | h | h | h
    · refine ⟨fun x => x, ?_, ?_⟩
      · rw [Set.image_id']
        exact hi
      · intro z hz w hw
        have e1 : hh q o a b i z = 1 := by rw [h]; rfl
        have e2 : hh q o a b i w = 1 := by rw [h]; rfl
        rw [e1, e2, mul_one, div_one]
        exact hq z w hz.1 hw.1
    · exact hc o ho i (fun z => by rw [h]; rfl) hi
    · exact hc a ha i (fun z => by rw [h]; rfl) hi
    · exact hc b hb i (fun z => by rw [h]; rfl) hi
  obtain ⟨g, ⟨e, he⟩, hd⟩ := hg
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior e he
  have hp1 : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp1q : (1:ℚ) < (p:ℚ) := by exact_mod_cast hp.one_lt
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (R / ρ) hp1
  obtain ⟨n2, hn2⟩ := pow_unbounded_of_one_lt ((K + 1) / ε) hp1q
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (p:ℝ) ^ (n1 + n2) := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLdef]
    exact pow_pos (by linarith) _
  have hLR : R < L * ρ := by
    have h1 : (p:ℝ) ^ n1 ≤ L := by
      rw [hLdef]
      exact pow_le_pow_right₀ hp1.le (Nat.le_add_right _ _)
    exact (div_lt_iff₀ hρ).1 (lt_of_lt_of_le hn1 h1)
  refine ⟨(fun x : Pl => L • (x - e)) '' (g '' TT ν S q o a b i), ?_, ?_⟩
  · intro x hx
    have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
    have hy : e + L⁻¹ • x ∈ Metric.ball e ρ := by
      have e1 : e + L⁻¹ • x - e = L⁻¹ • x := by abel
      have e2 : L⁻¹ * ‖x‖ < ρ := by
        have h5 : L⁻¹ * ‖x‖ < L⁻¹ * (L * ρ) :=
          mul_lt_mul_of_pos_left (lt_trans hxR hLR) (inv_pos.2 hL)
        rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h5
        exact h5
      rw [Metric.mem_ball, dist_eq_norm, e1, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
      exact e2
    have ex : L • ((e + L⁻¹ • x) - e) = x := by
      have e1 : e + L⁻¹ • x - e = L⁻¹ • x := by abel
      rw [e1, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have hcont : Continuous (fun x : Pl => L • (x - e)) := by fun_prop
    exact image_closure_subset_closure_image hcont
      ⟨e + L⁻¹ • x, interior_subset (hball hy), ex⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨(p:ℚ) ^ (n1 + n2) * (q z w / (hh q o a b i z * hh q o a b i w)), ?_, ?_⟩
    · show dist (L • (g z - e)) (L • (g w - e)) = _
      rw [dist_smul₀, dist_sub_right, hd z hz w hw, Real.norm_of_nonneg hL.le, hLdef,
        Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    · have hm := hone i z hz
      have hm' := hone i w hw
      have hb2 := hK z hz.1 w hw.1 _ _ hm hm' (hz.2 1) (hz.2 2) (hz.2 3)
        (hw.2 1) (hw.2 2) (hw.2 3)
      have hνt : ν (q z w / (hh q o a b i z * hh q o a b i w)) ≤ K + 1 := by
        have hpos : 0 < ν (hh q o a b i z) * ν (hh q o a b i w) :=
          mul_pos (by linarith) (by linarith)
        have e1 : ν (q z w / (hh q o a b i z * hh q o a b i w))
            = ν (q z w) / (ν (hh q o a b i z) * ν (hh q o a b i w)) := by
          rw [map_div₀, ν.map_mul]
        have e2 : (ν (q z w) / (ν (hh q o a b i z) * ν (hh q o a b i w))) ^ 2 ≤ K := by
          rw [div_pow, div_le_iff₀ (pow_pos hpos 2)]
          exact hb2
        rw [e1]
        generalize ν (q z w) / (ν (hh q o a b i z) * ν (hh q o a b i w)) = t at e2 ⊢
        nlinarith [sq_nonneg (t - 1), sq_nonneg t]
      have hνp : ν (p:ℚ) = (p:ℚ)⁻¹ := by
        rw [hν]
        exact padicNorm.padicNorm_p_of_prime
      have hP : (0:ℚ) < (p:ℚ) ^ (n1 + n2) := pow_pos (by linarith) _
      have h6 : K + 1 < (p:ℚ) ^ n2 * ε := (div_lt_iff₀ hε).1 hn2
      have h7 : (p:ℚ) ^ n2 ≤ (p:ℚ) ^ (n1 + n2) :=
        pow_le_pow_right₀ hp1q.le (Nat.le_add_left _ _)
      have h8 := mul_le_mul_of_nonneg_right h7 hε.le
      have h9 : ν (q z w / (hh q o a b i z * hh q o a b i w))
          < (p:ℚ) ^ (n1 + n2) * ε := by linarith
      rw [← hν, ν.map_mul, map_pow, hνp, inv_pow]
      have h10 := mul_lt_mul_of_pos_left h9 (inv_pos.2 hP)
      rw [← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul] at h10
      exact h10
