-- @@ Hyp
open MeasureTheory

/-- `(sgn x)` is the numerical value `±1` of an outcome. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

/-- Spectral projection `(1 + x O)/2` of a `±1`-valued observable `O`. -/
def proj {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (x : Bool) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k l => ((if k = l then 1 else 0) + (sgn x : ℂ) * O k l) / 2

/-- `⟨ψ, (P ⊗ Q) ψ⟩`. -/
def bornNum {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ k, ∑ l, ∑ k', ∑ l', star (ψ k l) * P k k' * Q l l' * ψ k' l'

/-- Born probability `⟨ψ, (P ⊗ Q) ψ⟩ / ⟨ψ, ψ⟩`. -/
def born {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (bornNum ψ P Q).re / ∑ k, ∑ l, Complex.normSq (ψ k l)

/-- A bipartite Bell test taking place in an ensemble `(Ω, μ)` of histories: its quantum
description, the hidden variable of the measured system, the settings, and the outcomes.
The hidden variable is coded by a real number; every standard Borel space admits such a
code, so this is no restriction on its complexity. -/
structure BellTest (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) : Type where
  /-- numbers of available settings; each side has a genuine choice -/
  mA : ℕ
  mB : ℕ
  two_le_mA : 2 ≤ mA
  two_le_mB : 2 ≤ mB
  /-- quantum description: state vector (up to scale) and `±1`-valued observables -/
  dA : ℕ
  dB : ℕ
  ψ : Fin dA → Fin dB → ℂ
  ψ_ne : ψ ≠ 0
  OA : Fin mA → Matrix (Fin dA) (Fin dA) ℂ
  OB : Fin mB → Matrix (Fin dB) (Fin dB) ℂ
  OA_herm : ∀ i, (OA i).IsHermitian
  OB_herm : ∀ j, (OB j).IsHermitian
  OA_sq : ∀ i, OA i * OA i = 1
  OB_sq : ∀ j, OB j * OB j = 1
  /-- hidden variable of the measured system -/
  lam : Ω → ℝ
  lam_meas : Measurable lam
  /-- settings actually chosen -/
  a : Ω → Fin mA
  b : Ω → Fin mB
  a_meas : Measurable a
  b_meas : Measurable b
  /-- outcomes actually obtained -/
  A : Ω → Bool
  B : Ω → Bool
  A_meas : Measurable A
  B_meas : Measurable B
  /-- every pair of settings does occur -/
  settings_pos : ∀ i j, μ {ω | a ω = i ∧ b ω = j} ≠ 0

/-- An ensemble of histories with initial data, and the Bell tests taking place in it.
Histories and initial data are coded by real numbers (as any standard Borel space can be),
and the tests are indexed by a set of natural numbers.
Nothing about determinism, locality, quantum statistics or setting dependence is assumed. -/
structure World : Type where
  /-- the ensemble of histories -/
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  /-- initial data of the universe, in the past of all the tests -/
  init : ℝ → ℝ
  init_meas : Measurable init
  /-- the Bell tests that take place -/
  Exp : Set ℕ
  test : Exp → BellTest ℝ μ

section Defs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Actual statistics `P(x, y | i, j)`. -/
def obs (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) : ℝ :=
  μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} /
    μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Actual correlation `E(i, j)`. -/
def corr (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * obs T i j x y

/-- Each outcome is a function of the local setting and the hidden variable only. -/
def LocalDeterministic (T : BellTest Ω μ) : Prop :=
  (∃ F : Fin T.mA × ℝ → Bool, Measurable F ∧ ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) ∧
  (∃ G : Fin T.mB × ℝ → Bool, Measurable G ∧ ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))

/-- The settings and the hidden variable are fixed by given initial data. -/
def FixedByInitialData {I : Type} [MeasurableSpace I] (init : Ω → I)
    (T : BellTest Ω μ) : Prop :=
  (∃ s : I → Fin T.mA × Fin T.mB, Measurable s ∧ ∀ᵐ ω ∂μ, (T.a ω, T.b ω) = s (init ω)) ∧
  (∃ h : I → ℝ, Measurable h ∧ ∀ᵐ ω ∂μ, T.lam ω = h (init ω))

/-- The actual statistics are those of quantum mechanics. -/
def QuantumStatistics (T : BellTest Ω μ) : Prop :=
  ∀ i j x y, obs T i j x y = born T.ψ (proj (T.OA i) x) (proj (T.OB j) y)

/-- Statistical (measurement) independence of the hidden variable and the settings. -/
def SettingIndependent (T : BellTest Ω μ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s → ∀ (i : Fin T.mA) (j : Fin T.mB),
    μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | T.lam ω ∈ s} * μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Violation of the CHSH inequality by the actual statistics. -/
def BellViolation (T : BellTest Ω μ) : Prop :=
  ∃ (i i' : Fin T.mA) (j j' : Fin T.mB),
    2 < |corr T i j + corr T i j' + corr T i' j - corr T i' j'|

end Defs

/-- Superdeterminism: in every Bell test the outcomes come from local deterministic hidden
variables, initial data fix settings and hidden variables, quantum statistics are reproduced,
and the settings are never independent of the hidden variables; and Bell violations occur. -/
def Hypothesis (w : World) : Prop :=
  (∀ e : w.Exp, LocalDeterministic (w.test e) ∧ FixedByInitialData w.init (w.test e) ∧
    QuantumStatistics (w.test e) ∧ ¬ SettingIndependent (w.test e)) ∧
  ∃ e : w.Exp, BellViolation (w.test e)

/-! ### Models -/

abbrev Om : Type := Fin 2 × Fin 2 × Bool × Bool

def wtN : Om → ℕ
  | (i, j, x, y) =>
    if i = 0 then (if x = y then 8 else 2)
    else if j = 0 then (if x = y then 9 else 1)
    else (if x = y then 1 else 9)

def N (p : Om → Prop) [DecidablePred p] : ℕ := ∑ ω : Om, if p ω then wtN ω else 0

def mu : Measure Om := (80 : ENNReal)⁻¹ • ∑ ω : Om, (wtN ω : ENNReal) • Measure.dirac ω

theorem mu_apply (p : Om → Prop) [DecidablePred p] :
    mu {ω | p ω} = (80 : ENNReal)⁻¹ * ((N p : ℕ) : ENNReal) := by
  unfold mu N
  rw [Measure.smul_apply, smul_eq_mul, Nat.cast_sum]
  congr 1
  first
    | rw [Measure.finset_sum_apply]
    | rw [Measure.finsetSum_apply]
    | simp only [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet {ω : Om | p ω})]
  by_cases h : p ω <;> simp [h, Set.indicator]

theorem muR (p : Om → Prop) [DecidablePred p] :
    mu.real {ω | p ω} = ((N p : ℕ) : ℝ) / 80 := by
  show (mu {ω | p ω}).toReal = ((N p : ℕ) : ℝ) / 80
  have h80 : (80 : ENNReal).toReal = 80 := by simp
  rw [mu_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, h80,
    div_eq_inv_mul]

theorem countU : N (fun _ => True) = 80 := by decide +kernel

theorem countJ : ∀ (i j : Fin 2) (x y : Bool),
    N (fun ω => ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j) = wtN (i, j, x, y) := by
  decide +kernel

theorem countM : ∀ (i j : Fin 2), N (fun ω => ω.1 = i ∧ ω.2.1 = j) = 20 := by
  decide +kernel

theorem countT : N (fun ω => ω.2.2.1 = true ∧ ω.2.2.2 = true) = 26 := by
  decide +kernel

theorem mu_prob : IsProbabilityMeasure mu := by
  constructor
  show mu {ω : Om | True} = 1
  refine (mu_apply (fun _ => True)).trans ?_
  rw [countU, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem mu_univ_real : mu.real (Set.univ : Set Om) = 1 := by
  show (mu (Set.univ : Set Om)).toReal = 1
  rw [mu_prob.measure_univ]
  simp

theorem joint (i j : Fin 2) (x y : Bool) :
    mu.real {ω : Om | ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j} =
      (wtN (i, j, x, y) : ℝ) / 80 := by
  refine (muR (fun ω => ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j)).trans ?_
  rw [countJ]

theorem marg (i j : Fin 2) :
    mu.real {ω : Om | ω.1 = i ∧ ω.2.1 = j} = 20 / 80 := by
  refine (muR (fun ω => ω.1 = i ∧ ω.2.1 = j)).trans ?_
  rw [countM]
  norm_num

theorem margT :
    mu.real {ω : Om | ω.2.2.1 = true ∧ ω.2.2.2 = true} = 26 / 80 := by
  refine (muR (fun ω => ω.2.2.1 = true ∧ ω.2.2.2 = true)).trans ?_
  rw [countT]
  norm_num

theorem marg_ne (i j : Fin 2) : mu {ω : Om | ω.1 = i ∧ ω.2.1 = j} ≠ 0 := by
  intro h
  have h1 : (mu {ω : Om | ω.1 = i ∧ ω.2.1 = j}).toReal = 20 / 80 := marg i j
  rw [h] at h1
  norm_num at h1

/-! Transfer of the finite model to `ℝ`. -/

def encR (ω : Om) : ℝ := ((Encodable.encode ω : ℕ) : ℝ)

def decN (n : ℕ) : Om := (Encodable.decode (α := Om) n).getD (0, 0, true, true)

def decR (r : ℝ) : Om := decN ⌊r⌋₊

theorem dec_enc (ω : Om) : decR (encR ω) = ω := by
  unfold decR encR decN
  rw [Nat.floor_natCast, Encodable.encodek]
  rfl

theorem enc_meas : Measurable encR := Measurable.of_discrete

theorem dec_meas : Measurable decR :=
  (Measurable.of_discrete : Measurable decN).comp Nat.measurable_floor

def nu : Measure ℝ := mu.map encR

theorem nu_set (p : Om → Prop) : nu {r : ℝ | p (decR r)} = mu {ω | p ω} := by
  have hm : MeasurableSet {r : ℝ | p (decR r)} :=
    dec_meas (MeasurableSet.of_discrete : MeasurableSet {ω : Om | p ω})
  have h : encR ⁻¹' {r : ℝ | p (decR r)} = {ω | p ω} := by
    ext ω
    show p (decR (encR ω)) ↔ p ω
    rw [dec_enc]
  unfold nu
  rw [Measure.map_apply enc_meas hm, h]

theorem nuR (p : Om → Prop) : nu.real {r : ℝ | p (decR r)} = mu.real {ω | p ω} := by
  show (nu {r : ℝ | p (decR r)}).toReal = (mu {ω | p ω}).toReal
  rw [nu_set]

theorem nu_prob : IsProbabilityMeasure nu := by
  constructor
  show nu {r : ℝ | True} = 1
  exact (nu_set (fun _ => True)).trans mu_prob.measure_univ

theorem nu_univ_real : nu.real (Set.univ : Set ℝ) = 1 := by
  show (nu (Set.univ : Set ℝ)).toReal = 1
  rw [nu_prob.measure_univ]
  simp

theorem nuJoint (i j : Fin 2) (x y : Bool) :
    nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} = (wtN (i, j, x, y) : ℝ) / 80 :=
  (nuR (fun ω => ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j)).trans (joint i j x y)

theorem nuMarg (i j : Fin 2) :
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = 20 / 80 :=
  (nuR (fun ω => ω.1 = i ∧ ω.2.1 = j)).trans (marg i j)

theorem nuT :
    nu.real {r : ℝ | (decR r).2.2.1 = true ∧ (decR r).2.2.2 = true} = 26 / 80 :=
  (nuR (fun ω => ω.2.2.1 = true ∧ ω.2.2.2 = true)).trans margT

theorem nu_ne (i j : Fin 2) : nu {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} ≠ 0 := by
  intro h
  exact marg_ne i j ((nu_set (fun ω => ω.1 = i ∧ ω.2.1 = j)).symm.trans h)

def tag (ω : Om) : ℝ := encR (0, 0, ω.2.2)

theorem tag_x (ω : Om) : (decR (tag ω)).2.2 = ω.2.2 := by
  unfold tag
  rw [dec_enc]

theorem tag_fst (r : ℝ) : (decR (tag (decR r))).2.2.1 = (decR r).2.2.1 := by
  rw [tag_x]

theorem tag_snd (r : ℝ) : (decR (tag (decR r))).2.2.2 = (decR r).2.2.2 := by
  rw [tag_x]

def psi : Fin 2 → Fin 2 → ℂ := fun k l => if k = l then 1 else 0

def oA (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]

def oB (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if j = 0 then !![3/5, 4/5; 4/5, -(3/5)] else !![3/5, -(4/5); -(4/5), -(3/5)]

theorem two_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem psi_ne : psi ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp [psi] at h1

theorem oA_herm (i : Fin 2) : (oA i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun k l => ?_
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oA]

theorem oB_herm (i : Fin 2) : (oB i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun k l => ?_
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oB]

theorem oA_sq (i : Fin 2) : oA i * oA i = 1 := by
  ext k l
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oA]

theorem oB_sq (i : Fin 2) : oB i * oB i = 1 := by
  ext k l
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oB]

set_option maxHeartbeats 2000000 in
theorem bornNum_eq (i j : Fin 2) (x y : Bool) :
    bornNum psi (proj (oA i) x) (proj (oB j) y) =
      (((wtN (i, j, x, y) : ℝ) / 10 : ℝ) : ℂ) := by
  rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
    cases x <;> cases y <;>
    norm_num [bornNum, proj, psi, oA, oB, sgn, wtN, Fin.sum_univ_two]

theorem born_eq (i j : Fin 2) (x y : Bool) :
    born psi (proj (oA i) x) (proj (oB j) y) = (wtN (i, j, x, y) : ℝ) / 20 := by
  have h2 : (∑ k, ∑ l, Complex.normSq (psi k l)) = 2 := by
    norm_num [psi, Fin.sum_univ_two]
  unfold born
  rw [bornNum_eq, Complex.ofReal_re, h2]
  ring

def mkTest (t : Om → ℝ) : BellTest ℝ nu where
  mA := 2
  mB := 2
  two_le_mA := le_refl 2
  two_le_mB := le_refl 2
  dA := 2
  dB := 2
  ψ := psi
  ψ_ne := psi_ne
  OA := oA
  OB := oB
  OA_herm := oA_herm
  OB_herm := oB_herm
  OA_sq := oA_sq
  OB_sq := oB_sq
  lam := fun r => t (decR r)
  lam_meas := (Measurable.of_discrete : Measurable t).comp dec_meas
  a := fun r => (decR r).1
  b := fun r => (decR r).2.1
  a_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.1)).comp dec_meas
  b_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.1)).comp dec_meas
  A := fun r => (decR r).2.2.1
  B := fun r => (decR r).2.2.2
  A_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.1)).comp dec_meas
  B_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.2)).comp dec_meas
  settings_pos := nu_ne

def mkWorld (t : Om → ℝ) : World where
  μ := nu
  prob := nu_prob
  init := fun r => r
  init_meas := measurable_id
  Exp := Set.univ
  test := fun _ => mkTest t

def e0 : (Set.univ : Set ℕ) := ⟨0, Set.mem_univ 0⟩

abbrev test1 : BellTest ℝ nu := mkTest tag

theorem obs_eq (i j : Fin 2) (x y : Bool) :
    obs test1 i j x y = (wtN (i, j, x, y) : ℝ) / 20 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [nuJoint, nuMarg]
  ring

theorem corr_eq (i j : Fin 2) :
    corr test1 i j = ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * ((wtN (i, j, x, y) : ℝ) / 20) := by
  unfold corr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun t => sgn x * sgn y * t) (obs_eq i j x y)

theorem measF : Measurable (fun p : Fin 2 × ℝ => (decR p.2).2.2.1) :=
  (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.1)).comp
    (dec_meas.comp measurable_snd)

theorem measG : Measurable (fun p : Fin 2 × ℝ => (decR p.2).2.2.2) :=
  (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.2)).comp
    (dec_meas.comp measurable_snd)

theorem measS : Measurable (fun r : ℝ => ((decR r).1, (decR r).2.1)) :=
  (Measurable.of_discrete : Measurable (fun ω : Om => (ω.1, ω.2.1))).comp dec_meas

theorem measL : Measurable (fun r : ℝ => tag (decR r)) :=
  (Measurable.of_discrete : Measurable tag).comp dec_meas

theorem test1_local : LocalDeterministic test1 :=
  ⟨⟨fun p => (decR p.2).2.2.1, measF,
      Filter.Eventually.of_forall fun r => (tag_fst r).symm⟩,
   ⟨fun p => (decR p.2).2.2.2, measG,
      Filter.Eventually.of_forall fun r => (tag_snd r).symm⟩⟩

theorem test1_init : FixedByInitialData (fun r : ℝ => r) test1 :=
  ⟨⟨fun r => ((decR r).1, (decR r).2.1), measS,
      Filter.Eventually.of_forall fun _ => rfl⟩,
   ⟨fun r => tag (decR r), measL,
      Filter.Eventually.of_forall fun _ => rfl⟩⟩

theorem test1_quantum : QuantumStatistics test1 := fun i j x y =>
  (obs_eq i j x y).trans (born_eq i j x y).symm

theorem test1_dep : ¬ SettingIndependent test1 := by
  intro h
  have ms : MeasurableSet {v : ℝ | (decR v).2.2.1 = true ∧ (decR v).2.2.2 = true} :=
    dec_meas (MeasurableSet.of_discrete :
      MeasurableSet {ω : Om | ω.2.2.1 = true ∧ ω.2.2.2 = true})
  have h1 : nu.real {r : ℝ | ((decR (tag (decR r))).2.2.1 = true ∧
        (decR (tag (decR r))).2.2.2 = true) ∧ (decR r).1 = 0 ∧ (decR r).2.1 = 0} =
      nu.real {r : ℝ | (decR (tag (decR r))).2.2.1 = true ∧
        (decR (tag (decR r))).2.2.2 = true} *
        nu.real {r : ℝ | (decR r).1 = 0 ∧ (decR r).2.1 = 0} :=
    h {v : ℝ | (decR v).2.2.1 = true ∧ (decR v).2.2.2 = true} ms (0 : Fin 2) (0 : Fin 2)
  simp only [tag_fst, tag_snd, and_assoc] at h1
  rw [nuJoint, nuT, nuMarg] at h1
  norm_num [wtN] at h1

theorem test1_bell : BellViolation test1 := by
  refine ⟨(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), ?_⟩
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have h00 := corr_eq 0 0
  have h01 := corr_eq 0 1
  have h10 := corr_eq 1 0
  have h11 := corr_eq 1 1
  have k : (2 : ℝ) < corr test1 (0 : Fin 2) (0 : Fin 2) + corr test1 (0 : Fin 2) (1 : Fin 2) +
      corr test1 (1 : Fin 2) (0 : Fin 2) - corr test1 (1 : Fin 2) (1 : Fin 2) := by
    rw [h00, h01, h10, h11]
    norm_num [Fintype.sum_bool, sgn, wtN]
  exact k

theorem sat : ∃ w, Hypothesis w :=
  ⟨mkWorld tag,
    fun _ => ⟨test1_local, test1_init, test1_quantum, test1_dep⟩, ⟨e0, test1_bell⟩⟩

theorem const_indep (s : Set ℝ) (i j : Fin 2) :
    nu.real {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
      nu.real {r : ℝ | (0 : ℝ) ∈ s} *
        nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} := by
  by_cases hs : (0 : ℝ) ∈ s
  · have e1 : {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
        {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} :=
      Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    have e2 : {r : ℝ | (0 : ℝ) ∈ s} = Set.univ :=
      Set.ext fun _ => ⟨fun _ => trivial, fun _ => hs⟩
    rw [e1, e2, nu_univ_real, one_mul]
  · have e1 : {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = i ∧ (decR r).2.1 = j} = ∅ :=
      Set.ext fun _ => ⟨fun h => (hs h.1).elim, fun h => h.elim⟩
    have e2 : {r : ℝ | (0 : ℝ) ∈ s} = ∅ :=
      Set.ext fun _ => ⟨fun h => (hs h).elim, fun h => h.elim⟩
    rw [e1, e2]
    simp

theorem notAlways : ∃ w, ¬ Hypothesis w :=
  ⟨mkWorld (fun _ => 0),
    fun h => (h.1 e0).2.2.2 (fun s _ i j => const_indep s i j)⟩

-- @@ Stmt
open MeasureTheory

section ResultDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Probability that the hidden variable lies in `S` and the settings are `(i, j)`. -/
def cell (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j}

/-- Frequency of `A = x` at settings `(i, j)`, among histories with hidden variable in `S`. -/
def freqA (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) (x : Bool) : ℝ :=
  μ.real {ω | T.A ω = x ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / cell T S i j

/-- Frequency of `B = y` at settings `(i, j)`, among histories with hidden variable in `S`. -/
def freqB (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) (y : Bool) : ℝ :=
  μ.real {ω | T.B ω = y ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / cell T S i j

/-- Every single outcome has positive Born probability. -/
def Uncertain (T : BellTest Ω μ) : Prop :=
  (∀ i x, 0 < born T.ψ (proj (T.OA i) x) 1) ∧ (∀ j y, 0 < born T.ψ 1 (proj (T.OB j) y))

/-- In the full ensemble, local frequencies do not depend on the distant setting. -/
def NoSignalOnAverage (T : BellTest Ω μ) : Prop :=
  (∀ i j j' x, ∑ y : Bool, obs T i j x y = ∑ y : Bool, obs T i j' x y) ∧
  (∀ i i' j y, ∑ x : Bool, obs T i j x y = ∑ x : Bool, obs T i' j x y)

/-- Among histories with hidden variable in `S`, the frequency of some local outcome differs
between two distant settings that both occur there. -/
def SignalsIn (T : BellTest Ω μ) (S : Set ℝ) : Prop :=
  (∃ i j j', cell T S i j ≠ 0 ∧ cell T S i j' ≠ 0 ∧
    freqA T S i j true ≠ freqA T S i j' true) ∨
  (∃ i i' j, cell T S i j ≠ 0 ∧ cell T S i' j ≠ 0 ∧
    freqB T S i j true ≠ freqB T S i' j true)

end ResultDefs

/-- Every Bell test with uncertain outcomes is free of signalling on average, but signals
within some class of hidden variables, which is a class of initial data. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, Uncertain (w.test e) →
    NoSignalOnAverage (w.test e) ∧
    ∃ S V : Set ℝ, MeasurableSet S ∧ MeasurableSet V ∧
      (∀ᵐ ω ∂w.μ, ((w.test e).lam ω ∈ S ↔ w.init ω ∈ V)) ∧
      SignalsIn (w.test e) S

-- @@ Proof
open MeasureTheory

theorem proj_add {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (k l : Fin d) :
    proj O true k l + proj O false k l = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  have ht : ((sgn true : ℝ) : ℂ) = 1 := by simp [sgn]
  have hf : ((sgn false : ℝ) : ℂ) = -1 := by simp [sgn]
  show (((if k = l then 1 else 0) + (sgn true : ℂ) * O k l) / 2 +
    ((if k = l then 1 else 0) + (sgn false : ℂ) * O k l) / 2 : ℂ) = _
  rw [ht, hf, Matrix.one_apply]
  split_ifs <;> ring

theorem bornNum_right {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (O : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ P (proj O true) + bornNum ψ P (proj O false) = bornNum ψ P 1 := by
  unfold bornNum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l' _ => ?_
  linear_combination (star (ψ k l) * P k k' * ψ k' l') * proj_add O l l'

theorem bornNum_left {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (O : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ (proj O true) Q + bornNum ψ (proj O false) Q = bornNum ψ 1 Q := by
  unfold bornNum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l' _ => ?_
  linear_combination (star (ψ k l) * Q l l' * ψ k' l') * proj_add O k k'

theorem born_right {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (O : Matrix (Fin n) (Fin n) ℂ) :
    born ψ P (proj O true) + born ψ P (proj O false) = born ψ P 1 := by
  unfold born
  rw [← add_div, ← Complex.add_re, bornNum_right]

theorem born_left {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (O : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    born ψ (proj O true) Q + born ψ (proj O false) Q = born ψ 1 Q := by
  unfold born
  rw [← add_div, ← Complex.add_re, bornNum_left]

/-- The algebraic heart: if conditioning on no class `S` reveals a difference in the
frequency of `X`, then `p` and `q` are proportional. -/
theorem core (p q : Set ℝ → ℝ) (X : Set ℝ) (hX : MeasurableSet X)
    (p0 : ∀ S, 0 ≤ p S) (q0 : ∀ S, 0 ≤ q S)
    (pa : ∀ S, p S = p (S ∩ X) + p (S ∩ Xᶜ))
    (qa : ∀ S, q S = q (S ∩ X) + q (S ∩ Xᶜ))
    (h : ∀ S, MeasurableSet S → p S ≠ 0 → q S ≠ 0 → p (S ∩ X) / p S = q (S ∩ X) / q S)
    (hf : p Xᶜ ≠ 0) (ht : q X ≠ 0) (S : Set ℝ) (hS : MeasurableSet S) :
    p S * q Set.univ = q S * p Set.univ := by
  have cross : ∀ R, MeasurableSet R →
      p (R ∩ X) * q (R ∩ Xᶜ) = q (R ∩ X) * p (R ∩ Xᶜ) := by
    intro R hR
    have a := pa R
    have b := qa R
    have a1 := p0 (R ∩ X)
    have a2 := p0 (R ∩ Xᶜ)
    have b1 := q0 (R ∩ X)
    have b2 := q0 (R ∩ Xᶜ)
    by_cases h1 : p R = 0
    · have z1 : p (R ∩ X) = 0 := by linarith
      have z2 : p (R ∩ Xᶜ) = 0 := by linarith
      rw [z1, z2]
      ring
    · by_cases h2 : q R = 0
      · have z1 : q (R ∩ X) = 0 := by linarith
        have z2 : q (R ∩ Xᶜ) = 0 := by linarith
        rw [z1, z2]
        ring
      · have e := h R hR h1 h2
        rw [div_eq_div_iff h1 h2] at e
        linear_combination e - p (R ∩ X) * b + q (R ∩ X) * a
  have s1 : (S ∩ X ∪ Xᶜ) ∩ X = S ∩ X := by
    ext l
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have s2 : (S ∩ X ∪ Xᶜ) ∩ Xᶜ = Xᶜ := by
    ext l
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have s3 : (X ∪ S ∩ Xᶜ) ∩ X = X := by
    ext l
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have s4 : (X ∪ S ∩ Xᶜ) ∩ Xᶜ = S ∩ Xᶜ := by
    ext l
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have c1 := cross (S ∩ X ∪ Xᶜ) ((hS.inter hX).union hX.compl)
  rw [s1, s2] at c1
  have c2 := cross (X ∪ S ∩ Xᶜ) (hX.union (hS.inter hX.compl))
  rw [s3, s4] at c2
  have c3 := cross Set.univ MeasurableSet.univ
  rw [Set.univ_inter, Set.univ_inter] at c3
  have pu := pa Set.univ
  rw [Set.univ_inter, Set.univ_inter] at pu
  have qu := qa Set.univ
  rw [Set.univ_inter, Set.univ_inter] at qu
  have d1 : p (S ∩ X) * q X = q (S ∩ X) * p X := by
    apply mul_right_cancel₀ hf
    linear_combination p X * c1 - p (S ∩ X) * c3
  have d2 : p (S ∩ Xᶜ) * q Xᶜ = q (S ∩ Xᶜ) * p Xᶜ := by
    apply mul_right_cancel₀ ht
    linear_combination q (S ∩ Xᶜ) * c3 - q Xᶜ * c2
  rw [pa S, qa S, pu, qu]
  linear_combination d1 + c1 - c2 + d2

theorem mX {n : ℕ} (F : Fin n × ℝ → Bool) (mF : Measurable F) (i : Fin n) (x : Bool) :
    MeasurableSet {l : ℝ | F (i, l) = x} := by
  have hg : Measurable (fun l : ℝ => F (i, l)) := by
    first
      | exact mF.comp (measurable_const.prodMk measurable_id)
      | exact mF.comp measurable_prodMk_left
      | fun_prop
  exact hg (measurableSet_singleton x)

theorem compl_true {n : ℕ} (F : Fin n × ℝ → Bool) (i : Fin n) :
    {l : ℝ | F (i, l) = true}ᶜ = {l : ℝ | F (i, l) = false} := by
  ext l
  simp

section Lemmas
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem margA (T : BellTest Ω μ) (hQ : QuantumStatistics T) (i : Fin T.mA) (j : Fin T.mB)
    (x : Bool) : ∑ y : Bool, obs T i j x y = born T.ψ (proj (T.OA i) x) 1 := by
  rw [Fintype.sum_bool, hQ i j x true, hQ i j x false]
  exact born_right _ _ _

theorem margB (T : BellTest Ω μ) (hQ : QuantumStatistics T) (i : Fin T.mA) (j : Fin T.mB)
    (y : Bool) : ∑ x : Bool, obs T i j x y = born T.ψ 1 (proj (T.OB j) y) := by
  rw [Fintype.sum_bool, hQ i j true y, hQ i j false y]
  exact born_left _ _ _

theorem cell_nonneg (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) :
    0 ≤ cell T S i j := by
  unfold cell
  exact measureReal_nonneg

theorem real_split [IsFiniteMeasure μ] (E Y : Set Ω) (hY : MeasurableSet Y) :
    μ.real E = μ.real (E ∩ Y) + μ.real (E \ Y) := by
  show (μ E).toReal = (μ (E ∩ Y)).toReal + (μ (E \ Y)).toReal
  rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    measure_inter_add_diff E hY]

theorem cell_split [IsFiniteMeasure μ] (T : BellTest Ω μ) (X : Set ℝ) (hX : MeasurableSet X)
    (i : Fin T.mA) (j : Fin T.mB) (S : Set ℝ) :
    cell T S i j = cell T (S ∩ X) i j + cell T (S ∩ Xᶜ) i j := by
  have hY : MeasurableSet (T.lam ⁻¹' X) := T.lam_meas hX
  have e1 : {ω | T.lam ω ∈ S ∩ X ∧ T.a ω = i ∧ T.b ω = j} =
      {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} ∩ T.lam ⁻¹' X := by
    ext ω
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3, h4⟩, h2⟩
    · rintro ⟨⟨h1, h3, h4⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  have e2 : {ω | T.lam ω ∈ S ∩ Xᶜ ∧ T.a ω = i ∧ T.b ω = j} =
      {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} \ T.lam ⁻¹' X := by
    ext ω
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3, h4⟩, h2⟩
    · rintro ⟨⟨h1, h3, h4⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  unfold cell
  rw [e1, e2]
  exact real_split _ _ hY

theorem cell_univ (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    cell T Set.univ i j = μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
  have e : {ω | T.lam ω ∈ (Set.univ : Set ℝ) ∧ T.a ω = i ∧ T.b ω = j} =
      {ω | T.a ω = i ∧ T.b ω = j} :=
    Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
  unfold cell
  rw [e]

theorem settings_ne [IsFiniteMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    μ.real {ω | T.a ω = i ∧ T.b ω = j} ≠ 0 := by
  intro h
  have h' : (μ {ω | T.a ω = i ∧ T.b ω = j}).toReal = 0 := h
  rcases (ENNReal.toReal_eq_zero_iff _).1 h' with h1 | h1
  · exact T.settings_pos i j h1
  · exact measure_ne_top μ _ h1

theorem freqA_num (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB)
    (x : Bool) :
    μ.real {ω | T.A ω = x ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} =
      cell T (S ∩ {l : ℝ | F (i, l) = x}) i j := by
  have h : {ω | T.A ω = x ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} =ᵐ[μ]
      {ω | T.lam ω ∈ S ∩ {l : ℝ | F (i, l) = x} ∧ T.a ω = i ∧ T.b ω = j} := by
    refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [hF] with ω hω
    constructor
    · rintro ⟨hA, hS, ha, hb⟩
      have hx : F (i, T.lam ω) = x := by
        rw [← hA, hω, ha]
      exact ⟨⟨hS, hx⟩, ha, hb⟩
    · rintro ⟨⟨hS, hx⟩, ha, hb⟩
      have hx' : F (i, T.lam ω) = x := hx
      have hA : T.A ω = x := by
        rw [hω, ha]
        exact hx'
      exact ⟨hA, hS, ha, hb⟩
  exact congrArg ENNReal.toReal (measure_congr h)

theorem freqB_num (T : BellTest Ω μ) (G : Fin T.mB × ℝ → Bool)
    (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω)) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB)
    (y : Bool) :
    μ.real {ω | T.B ω = y ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} =
      cell T (S ∩ {l : ℝ | G (j, l) = y}) i j := by
  have h : {ω | T.B ω = y ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} =ᵐ[μ]
      {ω | T.lam ω ∈ S ∩ {l : ℝ | G (j, l) = y} ∧ T.a ω = i ∧ T.b ω = j} := by
    refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [hG] with ω hω
    constructor
    · rintro ⟨hB, hS, ha, hb⟩
      have hx : G (j, T.lam ω) = y := by
        rw [← hB, hω, hb]
      exact ⟨⟨hS, hx⟩, ha, hb⟩
    · rintro ⟨⟨hS, hx⟩, ha, hb⟩
      have hx' : G (j, T.lam ω) = y := hx
      have hB : T.B ω = y := by
        rw [hω, hb]
        exact hx'
      exact ⟨hB, hS, ha, hb⟩
  exact congrArg ENNReal.toReal (measure_congr h)

theorem posA [IsFiniteMeasure μ] (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hQ : QuantumStatistics T)
    (hU : ∀ i x, 0 < born T.ψ (proj (T.OA i) x) 1)
    (i : Fin T.mA) (j : Fin T.mB) (x : Bool) :
    cell T {l : ℝ | F (i, l) = x} i j ≠ 0 := by
  intro h0
  have hn := freqA_num T F hF Set.univ i j x
  rw [Set.univ_inter, h0] at hn
  have hz : ∀ y, obs T i j x y = 0 := by
    intro y
    have hle : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} ≤
        μ.real {ω | T.A ω = x ∧ T.lam ω ∈ (Set.univ : Set ℝ) ∧ T.a ω = i ∧ T.b ω = j} :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun ω h => ⟨h.1, Set.mem_univ _, h.2.2⟩)
    have h1 : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} = 0 :=
      le_antisymm (hle.trans hn.le) measureReal_nonneg
    unfold obs
    rw [h1, zero_div]
  have hb := margA T hQ i j x
  rw [Fintype.sum_bool, hz true, hz false, add_zero] at hb
  exact (hU i x).ne hb

theorem posB [IsFiniteMeasure μ] (T : BellTest Ω μ) (G : Fin T.mB × ℝ → Bool)
    (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω)) (hQ : QuantumStatistics T)
    (hU : ∀ j y, 0 < born T.ψ 1 (proj (T.OB j) y))
    (i : Fin T.mA) (j : Fin T.mB) (y : Bool) :
    cell T {l : ℝ | G (j, l) = y} i j ≠ 0 := by
  intro h0
  have hn := freqB_num T G hG Set.univ i j y
  rw [Set.univ_inter, h0] at hn
  have hz : ∀ x, obs T i j x y = 0 := by
    intro x
    have hle : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} ≤
        μ.real {ω | T.B ω = y ∧ T.lam ω ∈ (Set.univ : Set ℝ) ∧ T.a ω = i ∧ T.b ω = j} :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun ω h => ⟨h.2.1, Set.mem_univ _, h.2.2⟩)
    have h1 : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} = 0 :=
      le_antisymm (hle.trans hn.le) measureReal_nonneg
    unfold obs
    rw [h1, zero_div]
  have hb := margB T hQ i j y
  rw [Fintype.sum_bool, hz true, hz false, add_zero] at hb
  exact (hU j y).ne hb

theorem sideA [IsFiniteMeasure μ] (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (mF : Measurable F) (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω))
    (hQ : QuantumStatistics T) (hU : ∀ i x, 0 < born T.ψ (proj (T.OA i) x) 1)
    (hs : ∀ S, MeasurableSet S → ∀ i j j', cell T S i j ≠ 0 → cell T S i j' ≠ 0 →
      freqA T S i j true = freqA T S i j' true)
    (S : Set ℝ) (hS : MeasurableSet S) (i : Fin T.mA) (j j' : Fin T.mB) :
    cell T S i j * cell T Set.univ i j' = cell T S i j' * cell T Set.univ i j := by
  have hf : cell T {l : ℝ | F (i, l) = true}ᶜ i j ≠ 0 := by
    rw [compl_true F i]
    exact posA T F hF hQ hU i j false
  have key : ∀ R, MeasurableSet R → cell T R i j ≠ 0 → cell T R i j' ≠ 0 →
      cell T (R ∩ {l : ℝ | F (i, l) = true}) i j / cell T R i j =
        cell T (R ∩ {l : ℝ | F (i, l) = true}) i j' / cell T R i j' := by
    intro R hR h1 h2
    have e := hs R hR i j j' h1 h2
    unfold freqA at e
    rw [freqA_num T F hF R i j true, freqA_num T F hF R i j' true] at e
    exact e
  exact core (fun S => cell T S i j) (fun S => cell T S i j') {l : ℝ | F (i, l) = true}
    (mX F mF i true) (fun S => cell_nonneg T S i j) (fun S => cell_nonneg T S i j')
    (cell_split T _ (mX F mF i true) i j) (cell_split T _ (mX F mF i true) i j')
    key hf (posA T F hF hQ hU i j' true) S hS

theorem sideB [IsFiniteMeasure μ] (T : BellTest Ω μ) (G : Fin T.mB × ℝ → Bool)
    (mG : Measurable G) (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (hQ : QuantumStatistics T) (hU : ∀ j y, 0 < born T.ψ 1 (proj (T.OB j) y))
    (hs : ∀ S, MeasurableSet S → ∀ i i' j, cell T S i j ≠ 0 → cell T S i' j ≠ 0 →
      freqB T S i j true = freqB T S i' j true)
    (S : Set ℝ) (hS : MeasurableSet S) (i i' : Fin T.mA) (j : Fin T.mB) :
    cell T S i j * cell T Set.univ i' j = cell T S i' j * cell T Set.univ i j := by
  have hf : cell T {l : ℝ | G (j, l) = true}ᶜ i j ≠ 0 := by
    rw [compl_true G j]
    exact posB T G hG hQ hU i j false
  have key : ∀ R, MeasurableSet R → cell T R i j ≠ 0 → cell T R i' j ≠ 0 →
      cell T (R ∩ {l : ℝ | G (j, l) = true}) i j / cell T R i j =
        cell T (R ∩ {l : ℝ | G (j, l) = true}) i' j / cell T R i' j := by
    intro R hR h1 h2
    have e := hs R hR i i' j h1 h2
    unfold freqB at e
    rw [freqB_num T G hG R i j true, freqB_num T G hG R i' j true] at e
    exact e
  exact core (fun S => cell T S i j) (fun S => cell T S i' j) {l : ℝ | G (j, l) = true}
    (mX G mG j true) (fun S => cell_nonneg T S i j) (fun S => cell_nonneg T S i' j)
    (cell_split T _ (mX G mG j true) i j) (cell_split T _ (mX G mG j true) i' j)
    key hf (posB T G hG hQ hU i' j true) S hS

theorem real_iUnion [IsFiniteMeasure μ] {ι : Type} [Fintype ι] (E : ι → Set Ω)
    (hd : ∀ p q, p ≠ q → Disjoint (E p) (E q)) (hm : ∀ p, MeasurableSet (E p)) :
    μ.real (⋃ p, E p) = ∑ p, μ.real (E p) := by
  have hd' : Pairwise (Function.onFun Disjoint E) := fun p q h => hd p q h
  have h : μ (⋃ p, E p) = ∑ p, μ (E p) := by
    rw [measure_iUnion hd' hm, tsum_fintype]
  show (μ (⋃ p, E p)).toReal = ∑ p, (μ (E p)).toReal
  rw [h, ENNReal.toReal_sum (fun p _ => measure_ne_top μ _)]

theorem total [IsFiniteMeasure μ] (T : BellTest Ω μ) (S : Set ℝ) (hS : MeasurableSet S) :
    μ.real {ω | T.lam ω ∈ S} = ∑ p : Fin T.mA × Fin T.mB, cell T S p.1 p.2 := by
  have hm : ∀ p : Fin T.mA × Fin T.mB,
      MeasurableSet {ω | T.lam ω ∈ S ∧ T.a ω = p.1 ∧ T.b ω = p.2} := fun p =>
    (T.lam_meas hS).inter ((T.a_meas (measurableSet_singleton p.1)).inter
      (T.b_meas (measurableSet_singleton p.2)))
  have hd : ∀ p q : Fin T.mA × Fin T.mB, p ≠ q →
      Disjoint {ω | T.lam ω ∈ S ∧ T.a ω = p.1 ∧ T.b ω = p.2}
        {ω | T.lam ω ∈ S ∧ T.a ω = q.1 ∧ T.b ω = q.2} := by
    intro p q hpq
    refine Set.disjoint_left.mpr ?_
    rintro ω ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
    exact hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have e : {ω | T.lam ω ∈ S} = ⋃ p : Fin T.mA × Fin T.mB,
      {ω | T.lam ω ∈ S ∧ T.a ω = p.1 ∧ T.b ω = p.2} := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨(T.a ω, T.b ω), h, rfl, rfl⟩
    · intro h
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
      exact hp.1
  rw [e]
  exact real_iUnion
    (fun p : Fin T.mA × Fin T.mB => {ω | T.lam ω ∈ S ∧ T.a ω = p.1 ∧ T.b ω = p.2}) hd hm

theorem indep [IsProbabilityMeasure μ] (T : BellTest Ω μ)
    (hA : ∀ S, MeasurableSet S → ∀ (i : Fin T.mA) (j j' : Fin T.mB),
      cell T S i j * cell T Set.univ i j' = cell T S i j' * cell T Set.univ i j)
    (hB : ∀ S, MeasurableSet S → ∀ (i i' : Fin T.mA) (j : Fin T.mB),
      cell T S i j * cell T Set.univ i' j = cell T S i' j * cell T Set.univ i j) :
    SettingIndependent T := by
  intro s hs i j
  show cell T s i j = μ.real {ω | T.lam ω ∈ s} * μ.real {ω | T.a ω = i ∧ T.b ω = j}
  rw [← cell_univ T i j]
  have hpos : ∀ k l, cell T Set.univ k l ≠ 0 := by
    intro k l
    rw [cell_univ]
    exact settings_ne T k l
  have hc : ∀ k l, cell T s k l * cell T Set.univ i j =
      cell T s i j * cell T Set.univ k l := by
    intro k l
    have h1 := hA s hs k l j
    have h2 := hB s hs k i j
    apply mul_right_cancel₀ (hpos k j)
    linear_combination cell T Set.univ i j * h1 + cell T Set.univ k l * h2
  have key : (∑ p : Fin T.mA × Fin T.mB, cell T s p.1 p.2) * cell T Set.univ i j =
      cell T s i j * ∑ p : Fin T.mA × Fin T.mB, cell T Set.univ p.1 p.2 := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => hc p.1 p.2
  have hone : μ.real {ω | T.lam ω ∈ (Set.univ : Set ℝ)} = 1 := by
    have e : {ω | T.lam ω ∈ (Set.univ : Set ℝ)} = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_univ (T.lam ω)
    rw [e]
    show (μ Set.univ).toReal = 1
    rw [measure_univ]
    simp
  rw [← total T s hs, ← total T Set.univ MeasurableSet.univ, hone, mul_one] at key
  exact key.symm

/-- A local deterministic test with independent settings signals in no class. -/
theorem silent_of_indep [IsFiniteMeasure μ] (T : BellTest Ω μ) (hL : LocalDeterministic T)
    (hI : SettingIndependent T) (S : Set ℝ) (hS : MeasurableSet S) : ¬ SignalsIn T S := by
  obtain ⟨⟨F, mF, hF⟩, ⟨G, mG, hG⟩⟩ := hL
  have hc : ∀ R, MeasurableSet R → ∀ i j, cell T R i j =
      μ.real {ω | T.lam ω ∈ R} * μ.real {ω | T.a ω = i ∧ T.b ω = j} :=
    fun R hR i j => hI R hR i j
  rintro (⟨i, j, j', h1, h2, h3⟩ | ⟨i, i', j, h1, h2, h3⟩)
  · apply h3
    unfold freqA
    rw [freqA_num T F hF S i j true, freqA_num T F hF S i j' true,
      hc _ (hS.inter (mX F mF i true)) i j, hc _ (hS.inter (mX F mF i true)) i j',
      hc S hS i j, hc S hS i j', mul_div_mul_right _ _ (settings_ne T i j),
      mul_div_mul_right _ _ (settings_ne T i j')]
  · apply h3
    unfold freqB
    rw [freqB_num T G hG S i j true, freqB_num T G hG S i' j true,
      hc _ (hS.inter (mX G mG j true)) i j, hc _ (hS.inter (mX G mG j true)) i' j,
      hc S hS i j, hc S hS i' j, mul_div_mul_right _ _ (settings_ne T i j),
      mul_div_mul_right _ _ (settings_ne T i' j)]

end Lemmas

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw e hU
  haveI := w.prob
  obtain ⟨⟨⟨F, mF, hF⟩, ⟨G, mG, hG⟩⟩, ⟨_, ⟨g, mg, hg⟩⟩, hQ, hD⟩ := hw.1 e
  refine ⟨⟨fun i j j' x => (margA _ hQ i j x).trans (margA _ hQ i j' x).symm,
    fun i i' j y => (margB _ hQ i j y).trans (margB _ hQ i' j y).symm⟩, ?_⟩
  by_contra hno
  have silent : ∀ S, MeasurableSet S → ¬ SignalsIn (w.test e) S := by
    intro S hS hs
    refine hno ⟨S, g ⁻¹' S, hS, mg hS, ?_, hs⟩
    filter_upwards [hg] with ω hω
    show (w.test e).lam ω ∈ S ↔ g (w.init ω) ∈ S
    rw [hω]
  refine hD (indep (w.test e)
    (sideA (w.test e) F mF hF hQ hU.1 ?_) (sideB (w.test e) G mG hG hQ hU.2 ?_))
  · intro S hS i j j' h1 h2
    by_contra hne
    exact silent S hS (Or.inl ⟨i, j, j', h1, h2, hne⟩)
  · intro S hS i i' j h1 h2
    by_contra hne
    exact silent S hS (Or.inr ⟨i, i', j, h1, h2, hne⟩)

/-! A world where the Result fails. -/

abbrev test0 : BellTest ℝ nu := mkTest (fun _ => 0)

theorem unA (i : Fin 2) (x : Bool) : 0 < born psi (proj (oA i) x) 1 := by
  rw [← born_right psi (proj (oA i) x) (oB 0), born_eq, born_eq]
  rcases two_cases i with rfl | rfl <;> cases x <;> norm_num [wtN]

theorem unB (j : Fin 2) (y : Bool) : 0 < born psi 1 (proj (oB j) y) := by
  rw [← born_left psi (oA 0) (proj (oB j) y), born_eq, born_eq]
  rcases two_cases j with rfl | rfl <;> cases y <;> norm_num [wtN]

theorem test0_unc : Uncertain test0 := ⟨fun i x => unA i x, fun j y => unB j y⟩

theorem countA : ∀ (i j : Fin 2),
    N (fun ω => ω.2.2.1 = true ∧ ω.1 = i ∧ ω.2.1 = j) = 10 := by
  decide +kernel

theorem countB : ∀ (i j : Fin 2),
    N (fun ω => ω.2.2.2 = true ∧ ω.1 = i ∧ ω.2.1 = j) = 10 := by
  decide +kernel

theorem nuA (i j : Fin 2) :
    nu.real {r : ℝ | (decR r).2.2.1 = true ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
      10 / 80 := by
  refine (nuR (fun ω => ω.2.2.1 = true ∧ ω.1 = i ∧ ω.2.1 = j)).trans ?_
  refine (muR (fun ω => ω.2.2.1 = true ∧ ω.1 = i ∧ ω.2.1 = j)).trans ?_
  rw [countA]
  norm_num

theorem nuB (i j : Fin 2) :
    nu.real {r : ℝ | (decR r).2.2.2 = true ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
      10 / 80 := by
  refine (nuR (fun ω => ω.2.2.2 = true ∧ ω.1 = i ∧ ω.2.1 = j)).trans ?_
  refine (muR (fun ω => ω.2.2.2 = true ∧ ω.1 = i ∧ ω.2.1 = j)).trans ?_
  rw [countB]
  norm_num

theorem f0A (S : Set ℝ) (h0 : (0 : ℝ) ∈ S) (i j : Fin 2) :
    freqA test0 S i j true = 1 / 2 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = true ∧ (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧ (decR r).2.1 = j} = 1 / 2
  have e1 : {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
      {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} :=
    Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
  have e2 : {r : ℝ | (decR r).2.2.1 = true ∧ (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} =
      {r : ℝ | (decR r).2.2.1 = true ∧ (decR r).1 = i ∧ (decR r).2.1 = j} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0, h.2⟩⟩
  rw [e1, e2, nuA, nuMarg]
  norm_num

theorem f0B (S : Set ℝ) (h0 : (0 : ℝ) ∈ S) (i j : Fin 2) :
    freqB test0 S i j true = 1 / 2 := by
  show nu.real {r : ℝ | (decR r).2.2.2 = true ∧ (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧ (decR r).2.1 = j} = 1 / 2
  have e1 : {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
      {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} :=
    Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
  have e2 : {r : ℝ | (decR r).2.2.2 = true ∧ (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} =
      {r : ℝ | (decR r).2.2.2 = true ∧ (decR r).1 = i ∧ (decR r).2.1 = j} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0, h.2⟩⟩
  rw [e1, e2, nuB, nuMarg]
  norm_num

theorem c0 (S : Set ℝ) (h0 : (0 : ℝ) ∉ S) (i j : Fin 2) : cell test0 S i j = 0 := by
  show nu.real {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧ (decR r).2.1 = j} = 0
  have e1 : {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = i ∧ (decR r).2.1 = j} = ∅ :=
    Set.ext fun _ => ⟨fun h => (h0 h.1).elim, fun h => h.elim⟩
  rw [e1]
  simp

theorem test0_silent (S : Set ℝ) : ¬ SignalsIn test0 S := by
  rintro (⟨i, j, j', h1, h2, h3⟩ | ⟨i, i', j, h1, h2, h3⟩)
  · by_cases h0 : (0 : ℝ) ∈ S
    · exact h3 ((f0A S h0 i j).trans (f0A S h0 i j').symm)
    · exact h1 (c0 S h0 i j)
  · by_cases h0 : (0 : ℝ) ∈ S
    · exact h3 ((f0B S h0 i j).trans (f0B S h0 i' j).symm)
    · exact h1 (c0 S h0 i j)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => 0), fun hR => ?_⟩
  obtain ⟨_, S, V, _, _, _, hS⟩ := hR e0 test0_unc
  exact test0_silent S hS
