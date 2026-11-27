-- @@ Hyp
/-- Position on the circle of circumference one, at time `t`, of a runner with constant
speed `s` that starts at the origin at time zero. -/
def runnerPos (s t : ℝ) : UnitAddCircle := ((t * s : ℝ) : UnitAddCircle)

/-- Lonely runner conjecture: for any number `k` of runners with pairwise distinct constant
real speeds, starting together on the unit circle, each runner is at some time at (arc)
distance at least `1 / k` from all the others. -/
def Hypothesis : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℝ), Function.Injective v →
    ∀ i : Fin k, ∃ t : ℝ, 0 ≤ t ∧
      ∀ j : Fin k, j ≠ i →
        (1 : ℝ) / (k : ℝ) ≤ dist (runnerPos (v i) t) (runnerPos (v j) t)

-- @@ Stmt
/-- If an integer linear system has a solution by nonzero integer vectors taking at most
`k` values up to sign, then for some `M > 0` it has a solution modulo `(k+1) * M`
with every entry in the middle range `[M, k * M]`. -/
def Result : Prop :=
  ∀ (n k : ℕ) (E F : Type) [Fintype E] (C : F → E → ℤ)
    (x : E → Fin n → ℤ) (g : Fin k → Fin n → ℤ),
    (∀ e, x e ≠ 0) →
    (∀ e, ∃ j, x e = g j ∨ x e = -g j) →
    (∀ f i, ∑ e, C f e * x e i = 0) →
    ∃ (M : ℤ) (y : E → ℤ), 0 < M ∧
      (∀ e, M ≤ y e ∧ y e ≤ (k : ℤ) * M) ∧
      ∀ f, (((k : ℤ) + 1) * M) ∣ ∑ e, C f e * y e

-- @@ Proof
lemma exists_weight {E : Type} [Fintype E] (n : ℕ) (x : E → Fin n → ℤ)
    (hx : ∀ e, x e ≠ 0) : ∃ w : Fin n → ℤ, ∀ e, ∑ i, w i * x e i ≠ 0 := by
  classical
  have key : ∀ s : Finset E, ∃ w : Fin n → ℤ, ∀ e ∈ s, ∑ i, w i * x e i ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun e he => absurd he (Finset.notMem_empty e)⟩
    | @insert a s ha ih =>
      obtain ⟨w, hw⟩ := ih
      by_cases h : ∑ i, w i * x a i = 0
      · obtain ⟨i0, hi0⟩ := Function.ne_iff.mp (hx a)
        have hi0' : x a i0 ≠ 0 := hi0
        obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ e, |x e i0| < B := by
          refine ⟨1 + ∑ e, |x e i0|, ?_⟩
          intro e
          have h1 : |x e i0| ≤ ∑ e, |x e i0| :=
            Finset.single_le_sum (f := fun e => |x e i0|) (s := Finset.univ)
              (fun e _ => abs_nonneg _) (Finset.mem_univ e)
          linarith
        have hs : ∀ e, ∑ i, (B * w i + if i = i0 then 1 else 0) * x e i
            = B * ∑ i, w i * x e i + x e i0 := by
          intro e
          simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        refine ⟨fun i => B * w i + if i = i0 then 1 else 0, ?_⟩
        intro e he h0
        have h1 : B * ∑ i, w i * x e i + x e i0 = 0 := (hs e).symm.trans h0
        rcases Finset.mem_insert.mp he with hea | hes
        · rw [hea, h] at h1
          apply hi0'
          linarith
        · have h2 := hw e hes
          have h3 := hB e
          have h4 := Int.one_le_abs h2
          have h6 : x e i0 = -(B * ∑ i, w i * x e i) := by linarith
          rw [h6, abs_neg, abs_mul] at h3
          have h5 : B ≤ |B| := le_abs_self B
          have h7 := mul_le_mul_of_nonneg_left h4 (abs_nonneg B)
          linarith
      · refine ⟨w, ?_⟩
        intro e he
        rcases Finset.mem_insert.mp he with hea | hes
        · rw [hea]
          exact h
        · exact hw e hes
  obtain ⟨w, hw⟩ := key Finset.univ
  exact ⟨w, fun e => hw e (Finset.mem_univ e)⟩

lemma lonely_time (H : Hypothesis) (k : ℕ) (D : Finset ℕ) (hpos : ∀ d ∈ D, 0 < d)
    (hk : D.card ≤ k) :
    ∃ t : ℝ, ∀ d ∈ D, ∃ F : ℤ, (F : ℝ) + 1 / ((k : ℝ) + 1) ≤ t * (d : ℝ) ∧
      t * (d : ℝ) ≤ (F : ℝ) + 1 - 1 / ((k : ℝ) + 1) := by
  obtain ⟨v, hv0, hvs, hinj⟩ : ∃ v : Fin (D.card + 1) → ℝ, v 0 = 0 ∧
      (∀ d ∈ D, ∃ j, j ≠ 0 ∧ v j = (d : ℝ)) ∧ Function.Injective v := by
    refine ⟨Fin.cons (α := fun _ => ℝ) (0 : ℝ)
      (fun j : Fin D.card => (((D.equivFin.symm j : D) : ℕ) : ℝ)), rfl, ?_, ?_⟩
    · intro d hd
      refine ⟨(D.equivFin ⟨d, hd⟩).succ, Fin.succ_ne_zero _, ?_⟩
      rw [Fin.cons_succ]
      show (((D.equivFin.symm (D.equivFin ⟨d, hd⟩) : D) : ℕ) : ℝ) = (d : ℝ)
      rw [Equiv.symm_apply_apply]
    · refine Fin.cons_injective_iff.mpr ⟨?_, ?_⟩
      · rintro ⟨j, hj⟩
        have h1 : (((D.equivFin.symm j : D) : ℕ) : ℝ) = 0 := hj
        have h2 := hpos _ (D.equivFin.symm j).2
        have h3 : ((D.equivFin.symm j : D) : ℕ) = 0 := by exact_mod_cast h1
        omega
      · intro a b hab
        have h1 : (((D.equivFin.symm a : D) : ℕ) : ℝ)
            = (((D.equivFin.symm b : D) : ℕ) : ℝ) := hab
        exact D.equivFin.symm.injective (Subtype.ext (Nat.cast_injective h1))
  obtain ⟨t, -, ht⟩ := H (D.card + 1) v hinj 0
  refine ⟨t, ?_⟩
  intro d hd
  obtain ⟨j, hj, hvj⟩ := hvs d hd
  have h2 : (1 : ℝ) / ((D.card + 1 : ℕ) : ℝ)
      ≤ ‖((t * 0 - t * (d : ℝ) : ℝ) : UnitAddCircle)‖ := by
    have h := ht j hj
    rw [hv0, hvj, dist_eq_norm] at h
    exact h
  rw [UnitAddCircle.norm_eq] at h2
  have hc : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((D.card + 1 : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le
    · positivity
    · have : (D.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      linarith
  have h3 : ∀ z : ℤ, (1 : ℝ) / ((k : ℝ) + 1) ≤ |t * 0 - t * (d : ℝ) - (z : ℝ)| :=
    fun z => hc.trans (h2.trans (round_le _ z))
  have hf1 := Int.floor_le (t * (d : ℝ))
  have hf2 := Int.lt_floor_add_one (t * (d : ℝ))
  refine ⟨⌊t * (d : ℝ)⌋, ?_, ?_⟩
  · have h4 := h3 (-⌊t * (d : ℝ)⌋)
    rw [Int.cast_neg] at h4
    rcases le_abs.mp h4 with h5 | h5 <;> linarith
  · have h4 := h3 (-(⌊t * (d : ℝ)⌋ + 1))
    rw [Int.cast_neg, Int.cast_add, Int.cast_one] at h4
    rcases le_abs.mp h4 with h5 | h5 <;> linarith

lemma core (H : Hypothesis) (k : ℕ) (D : Finset ℕ) (hpos : ∀ d ∈ D, 0 < d)
    (hk : D.card ≤ k) :
    ∃ M a : ℤ, 0 < M ∧ ∀ d ∈ D, ∃ q : ℤ,
      M ≤ a * (d : ℤ) - ((k : ℤ) + 1) * M * q ∧
      a * (d : ℤ) - ((k : ℤ) + 1) * M * q ≤ (k : ℤ) * M := by
  rcases D.eq_empty_or_nonempty with hD | hD
  · refine ⟨1, 0, one_pos, ?_⟩
    intro d hd
    rw [hD] at hd
    exact absurd hd (Finset.notMem_empty d)
  obtain ⟨t, ht⟩ := lonely_time H k D hpos hk
  choose! F hF using ht
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hcdef] at hF
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc : c * ((k : ℝ) + 1) = 1 := by
    rw [hcdef]
    exact one_div_mul_cancel hk0.ne'
  obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image D
    (fun d : ℕ => ((F d : ℝ) + c) / (d : ℝ)) hD
  have hd0p : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hpos d0 hd0
  refine ⟨(d0 : ℤ), ((k : ℤ) + 1) * F d0 + 1, by exact_mod_cast hpos d0 hd0, ?_⟩
  intro d hd
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hpos d hd
  have hm0 : ((F d : ℝ) + c) / (d : ℝ) ≤ ((F d0 : ℝ) + c) / (d0 : ℝ) := hmax d hd
  have hm : ((F d : ℝ) + c) * (d0 : ℝ) ≤ ((F d0 : ℝ) + c) * (d : ℝ) :=
    (div_le_div_iff₀ hdp hd0p).mp hm0
  have h1 := mul_le_mul_of_nonneg_right (hF d0 hd0).1 hdp.le
  have h2 := mul_le_mul_of_nonneg_right (hF d hd).2 hd0p.le
  have hcomm : t * (d0 : ℝ) * (d : ℝ) = t * (d : ℝ) * (d0 : ℝ) := by ring
  have hn : ((F d0 : ℝ) + c) * (d : ℝ) ≤ ((F d : ℝ) + 1 - c) * (d0 : ℝ) := by
    rw [hcomm] at h1
    exact h1.trans h2
  have e1 : ((k : ℝ) + 1) * (((F d : ℝ) + c) * (d0 : ℝ))
      = ((k : ℝ) + 1) * (d0 : ℝ) * (F d : ℝ) + (d0 : ℝ) := by
    linear_combination (d0 : ℝ) * hc
  have e2 : ((k : ℝ) + 1) * (((F d0 : ℝ) + c) * (d : ℝ))
      = (((k : ℝ) + 1) * (F d0 : ℝ) + 1) * (d : ℝ) := by
    linear_combination (d : ℝ) * hc
  have e3 : ((k : ℝ) + 1) * (((F d : ℝ) + 1 - c) * (d0 : ℝ))
      = ((k : ℝ) + 1) * (d0 : ℝ) * (F d : ℝ) + (k : ℝ) * (d0 : ℝ) := by
    linear_combination (-(d0 : ℝ)) * hc
  have m1 := mul_le_mul_of_nonneg_left hm hk0.le
  have m2 := mul_le_mul_of_nonneg_left hn hk0.le
  rw [e1, e2] at m1
  rw [e2, e3] at m2
  refine ⟨F d, ?_, ?_⟩
  · rw [← @Int.cast_le ℝ]
    push_cast
    linarith
  · rw [← @Int.cast_le ℝ]
    push_cast
    linarith

lemma sign_fix (k M a z : ℤ) (d : ℕ) (hz : z = (d : ℤ) ∨ z = -(d : ℤ))
    (h : ∃ q : ℤ, M ≤ a * (d : ℤ) - (k + 1) * M * q ∧
      a * (d : ℤ) - (k + 1) * M * q ≤ k * M) :
    ∃ q : ℤ, M ≤ a * z - (k + 1) * M * q ∧ a * z - (k + 1) * M * q ≤ k * M := by
  obtain ⟨q, h1, h2⟩ := h
  rcases hz with hz | hz
  · rw [hz]
    exact ⟨q, h1, h2⟩
  · rw [hz]
    have e : a * (-(d : ℤ)) - (k + 1) * M * (-q - 1)
        = k * M + M - (a * (d : ℤ) - (k + 1) * M * q) := by ring
    refine ⟨-q - 1, ?_, ?_⟩
    · rw [e]
      linarith
    · rw [e]
      linarith

theorem main : Hypothesis → Result := by
  intro H n k E F _ C x g hx hg hC
  classical
  obtain ⟨w, hw⟩ := exists_weight n x hx
  have hcard : (Finset.univ.image (fun e : E => (∑ i, w i * x e i).natAbs)).card ≤ k := by
    have hsub : Finset.univ.image (fun e : E => (∑ i, w i * x e i).natAbs)
        ⊆ Finset.univ.image (fun j : Fin k => (∑ i, w i * g j i).natAbs) := by
      intro d hd
      obtain ⟨e, -, he⟩ := Finset.mem_image.mp hd
      obtain ⟨j, hj⟩ := hg e
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      rw [← he]
      rcases hj with hj | hj
      · rw [hj]
      · have h1 : ∑ i, w i * x e i = -∑ i, w i * g j i := by
          rw [hj, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Pi.neg_apply]
          ring
        show (∑ i, w i * g j i).natAbs = (∑ i, w i * x e i).natAbs
        rw [h1, Int.natAbs_neg]
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hpos : ∀ d ∈ Finset.univ.image (fun e : E => (∑ i, w i * x e i).natAbs), 0 < d := by
    intro d hd
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp hd
    rw [← he]
    exact Int.natAbs_pos.mpr (hw e)
  obtain ⟨M, a, hM, hMa⟩ := core H k _ hpos hcard
  have hq : ∀ e : E, ∃ q : ℤ,
      M ≤ a * (∑ i, w i * x e i) - ((k : ℤ) + 1) * M * q ∧
      a * (∑ i, w i * x e i) - ((k : ℤ) + 1) * M * q ≤ (k : ℤ) * M := by
    intro e
    exact sign_fix (k : ℤ) M a _ _ (Int.natAbs_eq (∑ i, w i * x e i))
      (hMa _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩))
  choose q hq using hq
  have hCL : ∀ f, ∑ e, C f e * (∑ i, w i * x e i) = 0 := by
    intro f
    have h1 : ∑ e, C f e * (∑ i, w i * x e i) = ∑ e, ∑ i, C f e * (w i * x e i) :=
      Finset.sum_congr rfl (fun e _ => Finset.mul_sum _ _ _)
    rw [h1, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have h2 : ∑ e, C f e * (w i * x e i) = w i * ∑ e, C f e * x e i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    rw [h2, hC f i, mul_zero]
  refine ⟨M, fun e => a * (∑ i, w i * x e i) - ((k : ℤ) + 1) * M * q e, hM, hq, ?_⟩
  intro f
  refine ⟨-(∑ e, C f e * q e), ?_⟩
  have h1 : ∑ e, C f e * (a * (∑ i, w i * x e i) - ((k : ℤ) + 1) * M * q e)
      = a * (∑ e, C f e * (∑ i, w i * x e i))
        - ((k : ℤ) + 1) * M * ∑ e, C f e * q e := by
    rw [Finset.mul_sum (f := fun e => C f e * (∑ i, w i * x e i)),
      Finset.mul_sum (f := fun e => C f e * q e), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  refine h1.trans ?_
  rw [hCL f]
  ring
