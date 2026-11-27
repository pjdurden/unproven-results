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

/-- `F, G` give the actual outcomes from the local setting and the hidden variable. -/
def Account (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) : Prop :=
  Measurable F ∧ Measurable G ∧ (∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) ∧
    (∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))

/-- Histories in which the pair of settings `(i, j)` is actually measured. -/
def performed (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) : Set Ω :=
  {ω | T.a ω = i ∧ T.b ω = j}

/-- Frequency, within the class `C` of histories, of the results that the account assigns
to the measurement `(i, j)`, whether or not it is performed. -/
def cfObs (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) (C : Set Ω) (x y : Bool) : ℝ :=
  μ.real ({ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y} ∩ C) / μ.real C

/-- Correlation of the assigned results within the class `C`. -/
def cfCorr (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) (C : Set Ω) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * cfObs T F G i j C x y

/-- Born rule correlation. -/
def qCorr (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * born T.ψ (proj (T.OA i) x) (proj (T.OB j) y)

/-- Born rule CHSH value. -/
def qS (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  qCorr T i j + qCorr T i j' + qCorr T i' j - qCorr T i' j'

end ResultDefs

/-- A local account of the outcomes exists in some test violating CHSH; every such account is
exactly quantum on performed measurements, and for one pair wrong by at least a fixed amount
when unperformed, in a class of histories singled out by the initial data. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp,
    (∃ F G, Account (w.test e) F G) ∧
    ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
      2 < |qS (w.test e) i i' j j'| ∧
      ∀ F G, Account (w.test e) F G →
        (∀ k l, cfCorr (w.test e) F G k l (performed (w.test e) k l) = qCorr (w.test e) k l) ∧
        ∃ k l, (k = i ∨ k = i') ∧ (l = j ∨ l = j') ∧
          (∃ V : Set ℝ, MeasurableSet V ∧
            ∀ᵐ ω ∂w.μ, (w.init ω ∈ V ↔ ω ∈ (performed (w.test e) k l)ᶜ)) ∧
          (|qS (w.test e) i i' j j'| - 2) / 4 ≤
            w.μ.real (performed (w.test e) k l)ᶜ *
              |cfCorr (w.test e) F G k l (performed (w.test e) k l)ᶜ - qCorr (w.test e) k l|

-- @@ Proof
open MeasureTheory

theorem sgn_or : ∀ x : Bool, sgn x = 1 ∨ sgn x = -1
  | true => Or.inl rfl
  | false => Or.inr rfl

section Lemmas
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def pr (X Y : Ω → Bool) (ω : Ω) : ℝ := sgn (X ω) * sgn (Y ω)

def ind (X Y : Ω → Bool) (x y : Bool) (ω : Ω) : ℝ :=
  Set.indicator {ω | X ω = x ∧ Y ω = y} (fun _ => (1 : ℝ)) ω

theorem pair_meas {X Y : Ω → Bool} (hX : Measurable X) (hY : Measurable Y) (x y : Bool) :
    MeasurableSet {ω | X ω = x ∧ Y ω = y} :=
  (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y))

theorem ind_integrable [IsProbabilityMeasure μ] {X Y : Ω → Bool} (hX : Measurable X)
    (hY : Measurable Y) (x y : Bool) : Integrable (ind X Y x y) μ := by
  have h : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  exact h.indicator (pair_meas hX hY x y)

theorem ind_int [IsProbabilityMeasure μ] {X Y : Ω → Bool} (hX : Measurable X)
    (hY : Measurable Y) (x y : Bool) :
    ∫ ω, ind X Y x y ω ∂μ = μ.real {ω | X ω = x ∧ Y ω = y} := by
  have h := integral_indicator_const (μ := μ) (1 : ℝ) (pair_meas hX hY x y)
  rw [smul_eq_mul, mul_one] at h
  exact h

theorem pr_pt (X Y : Ω → Bool) (ω : Ω) :
    pr X Y ω = ind X Y true true ω + ind X Y false false ω - ind X Y true false ω
      - ind X Y false true ω := by
  unfold pr
  cases hx : X ω <;> cases hy : Y ω <;> norm_num [ind, Set.indicator, sgn, hx, hy]

theorem sum_int [IsProbabilityMeasure μ] {X Y : Ω → Bool} (hX : Measurable X)
    (hY : Measurable Y) :
    ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * μ.real {ω | X ω = x ∧ Y ω = y} =
      ∫ ω, pr X Y ω ∂μ := by
  have i1 := ind_integrable (μ := μ) hX hY true true
  have i2 := ind_integrable (μ := μ) hX hY false false
  have i3 := ind_integrable (μ := μ) hX hY true false
  have i4 := ind_integrable (μ := μ) hX hY false true
  have i12 : Integrable (fun ω => ind X Y true true ω + ind X Y false false ω) μ := i1.add i2
  have i123 : Integrable (fun ω => ind X Y true true ω + ind X Y false false ω
      - ind X Y true false ω) μ := i12.sub i3
  have k : ∫ ω, pr X Y ω ∂μ = ∫ ω, (ind X Y true true ω + ind X Y false false ω
      - ind X Y true false ω - ind X Y false true ω) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall (pr_pt X Y))
  rw [k, integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2,
    ind_int hX hY, ind_int hX hY, ind_int hX hY, ind_int hX hY]
  have st : sgn true = 1 := rfl
  have sf : sgn false = -1 := rfl
  simp only [Fintype.sum_bool, st, sf]
  ring

theorem pr_int [IsProbabilityMeasure μ] {X Y : Ω → Bool} (hX : Measurable X)
    (hY : Measurable Y) : Integrable (pr X Y) μ := by
  have ms : Measurable sgn := Measurable.of_discrete
  have hm : Measurable (pr X Y) := (ms.comp hX).mul (ms.comp hY)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine abs_le.2 ⟨?_, ?_⟩ <;> rcases sgn_or (X ω) with h | h <;>
    rcases sgn_or (Y ω) with h' | h' <;> simp only [pr, h, h'] <;> norm_num

theorem chsh [IsProbabilityMeasure μ] {X X' Y Y' : Ω → Bool} (hX : Measurable X)
    (hX' : Measurable X') (hY : Measurable Y) (hY' : Measurable Y') :
    |(∫ ω, pr X Y ω ∂μ) + (∫ ω, pr X Y' ω ∂μ) + (∫ ω, pr X' Y ω ∂μ)
      - (∫ ω, pr X' Y' ω ∂μ)| ≤ 2 := by
  have h1 := pr_int (μ := μ) hX hY
  have h2 := pr_int (μ := μ) hX hY'
  have h3 := pr_int (μ := μ) hX' hY
  have h4 := pr_int (μ := μ) hX' hY'
  have h12 : Integrable (fun ω => pr X Y ω + pr X Y' ω) μ := h1.add h2
  have h123 : Integrable (fun ω => pr X Y ω + pr X Y' ω + pr X' Y ω) μ := h12.add h3
  have k : ∫ ω, (pr X Y ω + pr X Y' ω + pr X' Y ω - pr X' Y' ω) ∂μ =
      (∫ ω, pr X Y ω ∂μ) + (∫ ω, pr X Y' ω ∂μ) + (∫ ω, pr X' Y ω ∂μ)
        - (∫ ω, pr X' Y' ω ∂μ) := by
    rw [integral_sub h123 h4, integral_add h12 h3, integral_add h1 h2]
  have pt : ∀ ω, ‖pr X Y ω + pr X Y' ω + pr X' Y ω - pr X' Y' ω‖ ≤ (2 : ℝ) := by
    intro ω
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩ <;> rcases sgn_or (X ω) with g1 | g1 <;>
      rcases sgn_or (X' ω) with g2 | g2 <;> rcases sgn_or (Y ω) with g3 | g3 <;>
      rcases sgn_or (Y' ω) with g4 | g4 <;> simp only [pr, g1, g2, g3, g4] <;> norm_num
  have hu : (μ Set.univ).toReal = 1 := by simp
  have b : ‖∫ ω, (pr X Y ω + pr X Y' ω + pr X' Y ω - pr X' Y' ω) ∂μ‖ ≤
      2 * (μ Set.univ).toReal :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall pt)
  rw [hu, mul_one, Real.norm_eq_abs, k] at b
  exact b

theorem perf_meas (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    MeasurableSet (performed T i j) :=
  (T.a_meas (measurableSet_singleton i)).inter (T.b_meas (measurableSet_singleton j))

theorem perf_ne [IsProbabilityMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    μ.real (performed T i j) ≠ 0 := by
  have h : 0 < (μ (performed T i j)).toReal :=
    ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top _ _)
  exact h.ne'

theorem unperf_ne [IsProbabilityMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    μ.real (performed T i j)ᶜ ≠ 0 := by
  haveI : Nontrivial (Fin T.mA) := Fin.nontrivial_iff_two_le.2 T.two_le_mA
  obtain ⟨k, hk⟩ := exists_ne i
  have h0 : μ (performed T i j)ᶜ ≠ 0 := by
    intro h
    refine T.settings_pos k j (measure_mono_null ?_ h)
    rintro ω ⟨h1, -⟩
    show ¬ (T.a ω = i ∧ T.b ω = j)
    intro hP
    exact hk (h1.symm.trans hP.1)
  have h : 0 < (μ (performed T i j)ᶜ).toReal :=
    ENNReal.toReal_pos h0 (measure_ne_top _ _)
  exact h.ne'

theorem mass [IsProbabilityMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    μ.real (performed T i j) + μ.real (performed T i j)ᶜ = 1 := by
  have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) (perf_meas T i j))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_univ] at h
  exact h.trans (by simp)

theorem split_real [IsProbabilityMeasure μ] (s C : Set Ω) (hC : MeasurableSet C) :
    μ.real s = μ.real (s ∩ C) + μ.real (s ∩ Cᶜ) := by
  have h := congrArg ENNReal.toReal (measure_inter_add_diff (μ := μ) s hC)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Set.diff_eq] at h
  exact h.symm

theorem resp_meas {n : ℕ} {F : Fin n × ℝ → Bool} (hF : Measurable F) {l : Ω → ℝ}
    (hl : Measurable l) (i : Fin n) : Measurable (fun ω => F (i, l ω)) := by
  have h : Measurable (fun ω => (i, l ω)) := Measurable.prodMk measurable_const hl
  exact hF.comp h

theorem mul_div_self' (m c : ℝ) (hc : c ≠ 0) : c * (m / c) = m := by
  field_simp

theorem total [IsProbabilityMeasure μ] (T : BellTest Ω μ) {F : Fin T.mA × ℝ → Bool}
    {G : Fin T.mB × ℝ → Bool} (hF : Measurable F) (hG : Measurable G)
    (i : Fin T.mA) (j : Fin T.mB) :
    ∫ ω, pr (fun ω => F (i, T.lam ω)) (fun ω => G (j, T.lam ω)) ω ∂μ =
      μ.real (performed T i j) * cfCorr T F G i j (performed T i j) +
      μ.real (performed T i j)ᶜ * cfCorr T F G i j (performed T i j)ᶜ := by
  have t : ∀ x y : Bool, μ.real {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y} =
      μ.real (performed T i j) * cfObs T F G i j (performed T i j) x y +
      μ.real (performed T i j)ᶜ * cfObs T F G i j (performed T i j)ᶜ x y := by
    intro x y
    unfold cfObs
    rw [mul_div_self' _ _ (perf_ne T i j), mul_div_self' _ _ (unperf_ne T i j)]
    exact split_real _ _ (perf_meas T i j)
  refine (sum_int (resp_meas hF T.lam_meas i) (resp_meas hG T.lam_meas j)).symm.trans ?_
  simp only [cfCorr, Fintype.sum_bool, t]
  ring

theorem performed_corr (T : BellTest Ω μ) (hQ : QuantumStatistics T)
    {F : Fin T.mA × ℝ → Bool} {G : Fin T.mB × ℝ → Bool} (h : Account T F G)
    (i : Fin T.mA) (j : Fin T.mB) :
    cfCorr T F G i j (performed T i j) = qCorr T i j := by
  obtain ⟨-, -, hA, hB⟩ := h
  have t : ∀ x y : Bool, cfObs T F G i j (performed T i j) x y =
      born T.ψ (proj (T.OA i) x) (proj (T.OB j) y) := by
    intro x y
    have hs : μ ({ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y} ∩ performed T i j) =
        μ {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [hA, hB] with ω h1 h2
      constructor
      · rintro ⟨⟨hx, hy⟩, ha, hb⟩
        exact ⟨h1.trans ((congrArg (fun k => F (k, T.lam ω)) ha).trans hx),
          h2.trans ((congrArg (fun k => G (k, T.lam ω)) hb).trans hy), ha, hb⟩
      · rintro ⟨hx, hy, ha, hb⟩
        exact ⟨⟨(congrArg (fun k => F (k, T.lam ω)) ha).symm.trans (h1.symm.trans hx),
          (congrArg (fun k => G (k, T.lam ω)) hb).symm.trans (h2.symm.trans hy)⟩, ha, hb⟩
    have hr : μ.real ({ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y} ∩ performed T i j) =
        μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} :=
      congrArg ENNReal.toReal hs
    refine Eq.trans ?_ (hQ i j x y)
    unfold cfObs obs
    exact congrArg (fun u => u / μ.real (performed T i j)) hr
  unfold cfCorr qCorr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun u => sgn x * sgn y * u) (t x y)

theorem corr_q (T : BellTest Ω μ) (hQ : QuantumStatistics T) (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = qCorr T i j := by
  unfold corr qCorr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun u => sgn x * sgn y * u) (hQ i j x y)

theorem dev [IsProbabilityMeasure μ] (T : BellTest Ω μ) (hQ : QuantumStatistics T)
    {F : Fin T.mA × ℝ → Bool} {G : Fin T.mB × ℝ → Bool} (h : Account T F G)
    (i : Fin T.mA) (j : Fin T.mB) :
    |(∫ ω, pr (fun ω => F (i, T.lam ω)) (fun ω => G (j, T.lam ω)) ω ∂μ) - qCorr T i j| =
      μ.real (performed T i j)ᶜ *
        |cfCorr T F G i j (performed T i j)ᶜ - qCorr T i j| := by
  have h1 := total T h.1 h.2.1 i j
  rw [performed_corr T hQ h i j] at h1
  have h2 := mass T i j
  have h3 : (∫ ω, pr (fun ω => F (i, T.lam ω)) (fun ω => G (j, T.lam ω)) ω ∂μ) - qCorr T i j =
      μ.real (performed T i j)ᶜ *
        (cfCorr T F G i j (performed T i j)ᶜ - qCorr T i j) := by
    linear_combination h1 + qCorr T i j * h2
  have h4 : 0 ≤ μ.real (performed T i j)ᶜ := ENNReal.toReal_nonneg
  rw [h3, abs_mul, abs_of_nonneg h4]

theorem init_event (T : BellTest Ω μ) {init : Ω → ℝ} {s : ℝ → Fin T.mA × Fin T.mB}
    (hs : Measurable s) (h : ∀ᵐ ω ∂μ, (T.a ω, T.b ω) = s (init ω))
    (k : Fin T.mA) (l : Fin T.mB) :
    ∃ V : Set ℝ, MeasurableSet V ∧
      ∀ᵐ ω ∂μ, (init ω ∈ V ↔ ω ∈ (performed T k l)ᶜ) := by
  have hV : MeasurableSet (s ⁻¹' {(k, l)}) := hs (measurableSet_singleton (k, l))
  refine ⟨(s ⁻¹' {(k, l)})ᶜ, hV.compl, ?_⟩
  filter_upwards [h] with ω hω
  show (¬ (s (init ω) = (k, l))) ↔ ¬ (T.a ω = k ∧ T.b ω = l)
  rw [← hω]
  refine not_congr ⟨fun e => ?_, fun e => Prod.ext e.1 e.2⟩
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact ⟨e1, e2⟩

end Lemmas

theorem arith (c1 c2 c3 c4 e1 e2 e3 e4 d : ℝ) (hc : |c1 + c2 + c3 - c4| ≤ 2)
    (hd : d = (|e1 + e2 + e3 - e4| - 2) / 4)
    (h1 : |c1 - e1| < d) (h2 : |c2 - e2| < d) (h3 : |c3 - e3| < d) (h4 : |c4 - e4| < d) :
    False := by
  obtain ⟨a1, b1⟩ := abs_lt.1 h1
  obtain ⟨a2, b2⟩ := abs_lt.1 h2
  obtain ⟨a3, b3⟩ := abs_lt.1 h3
  obtain ⟨a4, b4⟩ := abs_lt.1 h4
  obtain ⟨a5, b5⟩ := abs_le.1 hc
  rcases abs_cases (e1 + e2 + e3 - e4) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hd <;> linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨hall, e, hbell⟩
  haveI := w.prob
  obtain ⟨⟨⟨F0, hF0, hA0⟩, ⟨G0, hG0, hB0⟩⟩, ⟨⟨s, hs, hs'⟩, -⟩, hQ, -⟩ := hall e
  obtain ⟨i, i', j, j', hv⟩ := hbell
  rw [corr_q _ hQ, corr_q _ hQ, corr_q _ hQ, corr_q _ hQ] at hv
  refine ⟨e, ⟨F0, G0, hF0, hG0, hA0, hB0⟩, i, i', j, j', hv, ?_⟩
  intro F G hFG
  refine ⟨fun k l => performed_corr _ hQ hFG k l, ?_⟩
  have hI := fun (k : Fin (w.test e).mA) (l : Fin (w.test e).mB) =>
    init_event (w.test e) hs hs' k l
  have d1 := dev _ hQ hFG i j
  have d2 := dev _ hQ hFG i j'
  have d3 := dev _ hQ hFG i' j
  have d4 := dev _ hQ hFG i' j'
  have hc := chsh (μ := w.μ) (resp_meas hFG.1 (w.test e).lam_meas i)
    (resp_meas hFG.1 (w.test e).lam_meas i') (resp_meas hFG.2.1 (w.test e).lam_meas j)
    (resp_meas hFG.2.1 (w.test e).lam_meas j')
  rcases lt_or_ge (w.μ.real (performed (w.test e) i j)ᶜ *
      |cfCorr (w.test e) F G i j (performed (w.test e) i j)ᶜ - qCorr (w.test e) i j|)
      ((|qS (w.test e) i i' j j'| - 2) / 4) with h1 | h1
  · rcases lt_or_ge (w.μ.real (performed (w.test e) i j')ᶜ *
        |cfCorr (w.test e) F G i j' (performed (w.test e) i j')ᶜ - qCorr (w.test e) i j'|)
        ((|qS (w.test e) i i' j j'| - 2) / 4) with h2 | h2
    · rcases lt_or_ge (w.μ.real (performed (w.test e) i' j)ᶜ *
          |cfCorr (w.test e) F G i' j (performed (w.test e) i' j)ᶜ - qCorr (w.test e) i' j|)
          ((|qS (w.test e) i i' j j'| - 2) / 4) with h3 | h3
      · rcases lt_or_ge (w.μ.real (performed (w.test e) i' j')ᶜ *
            |cfCorr (w.test e) F G i' j' (performed (w.test e) i' j')ᶜ
              - qCorr (w.test e) i' j'|)
            ((|qS (w.test e) i i' j j'| - 2) / 4) with h4 | h4
        · have hd : (|qS (w.test e) i i' j j'| - 2) / 4 =
              (|qCorr (w.test e) i j + qCorr (w.test e) i j' + qCorr (w.test e) i' j
                - qCorr (w.test e) i' j'| - 2) / 4 := rfl
          exact (arith _ _ _ _ _ _ _ _ _ hc hd (lt_of_eq_of_lt d1 h1)
            (lt_of_eq_of_lt d2 h2) (lt_of_eq_of_lt d3 h3) (lt_of_eq_of_lt d4 h4)).elim
        · exact ⟨i', j', Or.inr rfl, Or.inr rfl, hI i' j', h4⟩
      · exact ⟨i', j, Or.inr rfl, Or.inl rfl, hI i' j, h3⟩
    · exact ⟨i, j', Or.inl rfl, Or.inr rfl, hI i j', h2⟩
  · exact ⟨i, j, Or.inl rfl, Or.inl rfl, hI i j, h1⟩

theorem no_account (F : Fin 2 × ℝ → Bool) :
    ¬ ∀ᵐ r ∂nu, (decR r).2.2.1 = F ((decR r).1, (0 : ℝ)) := by
  intro h
  have z := ae_iff.1 h
  have k : ∀ c : Bool, F ((0 : Fin 2), (0 : ℝ)) = c → False := by
    intro c hc
    have hz : nu {r : ℝ | (decR r).2.2.1 = (!c) ∧ (decR r).2.2.2 = (!c) ∧ (decR r).1 = 0 ∧
        (decR r).2.1 = 0} = 0 := by
      refine measure_mono_null ?_ z
      rintro r ⟨h1, -, h3, -⟩
      show ¬ ((decR r).2.2.1 = F ((decR r).1, (0 : ℝ)))
      rw [h1, h3, hc]
      cases c <;> simp
    have h8 : (nu {r : ℝ | (decR r).2.2.1 = (!c) ∧ (decR r).2.2.2 = (!c) ∧ (decR r).1 = 0 ∧
        (decR r).2.1 = 0}).toReal = ((wtN (0, 0, (!c), (!c)) : ℕ) : ℝ) / 80 :=
      nuJoint 0 0 (!c) (!c)
    rw [hz] at h8
    cases c <;> norm_num [wtN] at h8
  exact k _ rfl

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => 0), ?_⟩
  rintro ⟨e, ⟨F, G, -, -, hA, -⟩, -⟩
  exact no_account F hA
