-- @@ Hyp
/-!
Swampland de Sitter conjecture (Obied–Ooguri–Spodyneiko–Vafa 2018), qualitative form.

A `World` is the low-energy effective field theory (EFT) of a theory of quantum gravity:
`n` real scalar fields with a flat field-space metric, a scalar potential `V` (in Planck
units with reduced Planck mass `Mpl`), minimally coupled to Einstein gravity in a flat
FRW universe. The fields also record one cosmological background solution `φ(t), H(t)`.
These fields satisfy the Klein–Gordon equations and the Friedmann constraint.
They are modelling assumptions only. They say nothing about de Sitter vacua.

The hypothesis says there is no metastable de Sitter vacuum: no point of field space is a
local minimum of `V` with strictly positive vacuum energy. Any positive potential energy
must therefore roll.
-/

/-- Low-energy EFT of a quantum-gravity theory: scalar fields plus gravity, together with
one FRW background solution. -/
structure World : Type where
  /-- number of real scalar fields (moduli) -/
  n : ℕ
  /-- scalar potential on field space `ℝⁿ` (flat metric) -/
  V : (Fin n → ℝ) → ℝ
  V_smooth : ContDiff ℝ 2 V
  /-- reduced Planck mass -/
  Mpl : ℝ
  Mpl_pos : 0 < Mpl
  /-- a homogeneous cosmological field trajectory -/
  φ : ℝ → Fin n → ℝ
  /-- Hubble rate along that trajectory -/
  H : ℝ → ℝ
  φ_smooth : ContDiff ℝ 2 φ
  /-- Klein–Gordon equations in FRW: `φᵢ'' + 3 H φᵢ' + ∂ᵢV(φ) = 0` -/
  KG : ∀ t (i : Fin n),
    deriv (deriv (fun s => φ s i)) t + 3 * H t * deriv (fun s => φ s i) t
      + fderiv ℝ V (φ t) (Pi.single i 1) = 0
  /-- Friedmann constraint: `3 Mpl² H² = ½ |φ'|² + V(φ)` -/
  friedmann : ∀ t,
    3 * Mpl ^ 2 * H t ^ 2 = (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2 + V (φ t)

/-- No metastable de Sitter vacuum: no local minimum of the potential has positive
vacuum energy. -/
def Hypothesis (w : World) : Prop :=
  ¬ ∃ p : Fin w.n → ℝ, IsLocalMin w.V p ∧ 0 < w.V p

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 0, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 0,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  rintro ⟨p, _, hp⟩
  simp at hp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  simp only [Hypothesis, not_not]
  exact ⟨0, isLocalMin_const, by norm_num⟩

-- @@ Stmt
/-- For a potential lying above its tangent planes (convex), any cosmological background
whose fields are frozen at a single point must be static Minkowski space: zero Hubble rate
and zero vacuum energy at all times. -/
def Result (w : World) : Prop :=
  (∀ x y : Fin w.n → ℝ, w.V y + fderiv ℝ w.V y (x - y) ≤ w.V x) →
  (∃ p : Fin w.n → ℝ, ∀ t, w.φ t = p) →
  ∀ t, w.H t = 0 ∧ w.V (w.φ t) = 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp hconv hstat
  obtain ⟨p, hp⟩ := hstat
  have hφ : ∀ i, (fun s => w.φ s i) = fun _ => p i := by
    intro i
    funext s
    rw [hp s]
  have hd : ∀ i t, deriv (fun s => w.φ s i) t = 0 := by
    intro i t
    rw [hφ i]
    simp
  have hdd : ∀ i t, deriv (deriv (fun s => w.φ s i)) t = 0 := by
    intro i t
    rw [hφ i]
    simp [deriv_const']
  have hgrad : ∀ i, fderiv ℝ w.V p (Pi.single i 1) = 0 := by
    intro i
    have h := w.KG 0 i
    rw [hdd i 0, hd i 0, hp 0] at h
    simpa using h
  have key : ∀ v : Fin w.n → ℝ, fderiv ℝ w.V p v = 0 := by
    intro v
    have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : Fin w.n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, hgrad i, smul_zero]
  have hmin : ∀ x, w.V p ≤ w.V x := by
    intro x
    linarith [hconv x p, key (x - p)]
  have hloc : IsLocalMin w.V p :=
    show ∀ᶠ x in nhds p, w.V p ≤ w.V x from Filter.Eventually.of_forall hmin
  have hVle : w.V p ≤ 0 := not_lt.mp (fun h => hyp ⟨p, hloc, h⟩)
  intro t
  have hf := w.friedmann t
  have hs : (∑ i, (deriv (fun s => w.φ s i) t) ^ 2) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [hd i t]; ring)
  rw [hs, hp t] at hf
  have hM : 0 < w.Mpl ^ 2 := pow_pos w.Mpl_pos 2
  have hH2 : 0 ≤ w.H t ^ 2 := sq_nonneg _
  have hpos : 0 ≤ w.Mpl ^ 2 * w.H t ^ 2 := mul_nonneg hM.le hH2
  have hprod : w.Mpl ^ 2 * w.H t ^ 2 = 0 := by nlinarith
  have hH : w.H t ^ 2 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd h hM.ne'
    · exact h
  refine ⟨by simpa using hH, ?_⟩
  rw [hp t]
  nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  have h1 := (h (fun x y => by simp) ⟨0, fun _ => rfl⟩ 0).1
  norm_num at h1
