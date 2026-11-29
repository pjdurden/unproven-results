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

/-- Probability that the hidden variable lies in `S`, given the setting pair `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (S : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- In every Bell test, any CHSH excess over 2 is at most six times the change, between two
setting pairs, of the conditional probability of some hidden-variable event. -/
def Result (w : World) : Prop :=
  ∀ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (k k' : Fin (w.test e).mA) (l l' : Fin (w.test e).mB),
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condLam (w.test e) S k l - condLam (w.test e) S k' l'|

-- @@ Proof
open MeasureTheory

theorem pairMeas {mA mB : ℕ} (F : Fin mA × ℝ → Bool) (G : Fin mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G) (k : Fin mA) (l : Fin mB) :
    Measurable (fun r : ℝ => (F (k, r), G (l, r))) := by
  first
  | exact (hF.comp (measurable_const.prodMk measurable_id)).prodMk
      (hG.comp (measurable_const.prodMk measurable_id))
  | exact (hF.comp (measurable_const.prod_mk measurable_id)).prod_mk
      (hG.comp (measurable_const.prod_mk measurable_id))
  | fun_prop
  | measurability

theorem divle {a b c : ℝ} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 hc.le)

theorem chshFinish {X d1 d2 d3 d4 c2 c3 c4 : ℝ}
    (hX : X = 2 * d1 - 1 + (2 * c2 - 1) + (2 * c3 - 1) - (2 * c4 - 1))
    (lo : d4 ≤ d1 + d2 + d3) (hi : d1 + d2 + d3 ≤ 2 + d4) :
    |X| - 2 ≤ 2 * (|c2 - d2| + |c3 - d3| + |c4 - d4|) := by
  have a2 := le_abs_self (c2 - d2)
  have b2 := neg_abs_le (c2 - d2)
  have a3 := le_abs_self (c3 - d3)
  have b3 := neg_abs_le (c3 - d3)
  have a4 := le_abs_self (c4 - d4)
  have b4 := neg_abs_le (c4 - d4)
  have h : |X| ≤ 2 + 2 * (|c2 - d2| + |c3 - d3| + |c4 - d4|) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

section Gen
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def pn (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j}

def mm (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.a ω = i ∧ T.b ω = j}

theorem condLam_eq (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) :
    condLam T S i j = pn T S i j / mm T i j := rfl

theorem mm_pos [IsFiniteMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    0 < mm T i j := by
  unfold mm
  exact ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top μ _)

theorem pn_univ (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    pn T Set.univ i j = mm T i j := by
  have e : {ω | T.lam ω ∈ (Set.univ : Set ℝ) ∧ T.a ω = i ∧ T.b ω = j} =
      {ω | T.a ω = i ∧ T.b ω = j} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, true_and]
  unfold pn mm
  rw [e]

theorem pn_add [IsFiniteMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB)
    {S U V : Set ℝ} (hU : MeasurableSet U) (h1 : ∀ r, r ∈ S ↔ (r ∈ U ∨ r ∈ V))
    (h2 : ∀ r, r ∈ U → r ∉ V) :
    pn T S i j = pn T U i j + pn T V i j := by
  have ht : MeasurableSet (T.lam ⁻¹' U) := T.lam_meas hU
  have key := measure_inter_add_diff (μ := μ) {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} ht
  have e1 : {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} ∩ T.lam ⁻¹' U =
      {ω | T.lam ω ∈ U ∧ T.a ω = i ∧ T.b ω = j} := by
    ext ω
    have a1 := h1 (T.lam ω)
    have a2 := h2 (T.lam ω)
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    tauto
  have e2 : {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} \ T.lam ⁻¹' U =
      {ω | T.lam ω ∈ V ∧ T.a ω = i ∧ T.b ω = j} := by
    ext ω
    have a1 := h1 (T.lam ω)
    have a2 := h2 (T.lam ω)
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_preimage]
    tauto
  rw [e1, e2] at key
  have k2 := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at k2
  exact k2.symm

theorem pn_compl [IsFiniteMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB)
    {S V : Set ℝ} (hS : MeasurableSet S) (h1 : ∀ r, r ∈ S ∨ r ∈ V)
    (h2 : ∀ r, r ∈ S → r ∉ V) :
    pn T S i j + pn T V i j = mm T i j := by
  rw [← pn_univ T i j]
  exact (pn_add T i j (S := Set.univ) (U := S) (V := V) hS
    (fun r => ⟨fun _ => h1 r, fun _ => Set.mem_univ r⟩) h2).symm

theorem pn_sub3 [IsFiniteMeasure μ] (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB)
    {S1 S2 S3 S4 : Set ℝ} (h : ∀ r, r ∈ S4 → r ∈ S1 ∨ r ∈ S2 ∨ r ∈ S3) :
    pn T S4 i j ≤ pn T S1 i j + pn T S2 i j + pn T S3 i j := by
  have hsub : {ω | T.lam ω ∈ S4 ∧ T.a ω = i ∧ T.b ω = j} ⊆
      ({ω | T.lam ω ∈ S1 ∧ T.a ω = i ∧ T.b ω = j} ∪
        {ω | T.lam ω ∈ S2 ∧ T.a ω = i ∧ T.b ω = j}) ∪
        {ω | T.lam ω ∈ S3 ∧ T.a ω = i ∧ T.b ω = j} := by
    intro ω hω
    obtain ⟨h4, hi, hj⟩ := hω
    rcases h _ h4 with h' | h' | h'
    · exact Or.inl (Or.inl ⟨h', hi, hj⟩)
    · exact Or.inl (Or.inr ⟨h', hi, hj⟩)
    · exact Or.inr ⟨h', hi, hj⟩
  have e := (measure_mono (μ := μ) hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, measure_ne_top μ _⟩, measure_ne_top μ _⟩) e
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
    (measure_ne_top μ _), ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h3
  exact h3

theorem obs_eq_pn (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (k : Fin T.mA) (l : Fin T.mB) (x y : Bool) :
    obs T k l x y = pn T {r | F (k, r) = x ∧ G (l, r) = y} k l / mm T k l := by
  have hm : μ {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = k ∧ T.b ω = l} =
      μ {ω | T.lam ω ∈ {r | F (k, r) = x ∧ G (l, r) = y} ∧ T.a ω = k ∧ T.b ω = l} := by
    apply measure_congr
    filter_upwards [hA, hB] with ω h1 h2
    first | refine propext ?_ | skip
    change (T.A ω = x ∧ T.B ω = y ∧ T.a ω = k ∧ T.b ω = l) ↔
      ((F (k, T.lam ω) = x ∧ G (l, T.lam ω) = y) ∧ T.a ω = k ∧ T.b ω = l)
    constructor
    · rintro ⟨hx, hy, hk, hl⟩
      rw [hk] at h1
      rw [hl] at h2
      exact ⟨⟨h1.symm.trans hx, h2.symm.trans hy⟩, hk, hl⟩
    · rintro ⟨⟨hx, hy⟩, hk, hl⟩
      rw [hk] at h1
      rw [hl] at h2
      exact ⟨h1.trans hx, h2.trans hy, hk, hl⟩
  have hr : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = k ∧ T.b ω = l} =
      μ.real {ω | T.lam ω ∈ {r | F (k, r) = x ∧ G (l, r) = y} ∧ T.a ω = k ∧ T.b ω = l} :=
    congrArg ENNReal.toReal hm
  unfold obs pn mm
  rw [hr]

theorem corr_formula [IsFiniteMeasure μ] (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (G : Fin T.mB × ℝ → Bool) (hF : Measurable F) (hG : Measurable G)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (k : Fin T.mA) (l : Fin T.mB) :
    corr T k l = 2 * (pn T {r | F (k, r) = G (l, r)} k l / mm T k l) - 1 := by
  have hpair := pairMeas F G hF hG k l
  have mE : ∀ x y : Bool, MeasurableSet {r : ℝ | F (k, r) = x ∧ G (l, r) = y} := fun x y =>
    hpair (MeasurableSet.of_discrete : MeasurableSet {p : Bool × Bool | p.1 = x ∧ p.2 = y})
  have mS : MeasurableSet {r : ℝ | F (k, r) = G (l, r)} :=
    hpair (MeasurableSet.of_discrete : MeasurableSet {p : Bool × Bool | p.1 = p.2})
  have o : ∀ x y, obs T k l x y = pn T {r | F (k, r) = x ∧ G (l, r) = y} k l / mm T k l :=
    fun x y => obs_eq_pn T F G hA hB k l x y
  have hp : pn T {r | F (k, r) = G (l, r)} k l =
      pn T {r | F (k, r) = true ∧ G (l, r) = true} k l +
      pn T {r | F (k, r) = false ∧ G (l, r) = false} k l := by
    refine pn_add T k l (mE true true) (fun r => ?_) (fun r => ?_)
    · simp only [Set.mem_setOf_eq]
      cases F (k, r) <;> cases G (l, r) <;> decide
    · simp only [Set.mem_setOf_eq]
      cases F (k, r) <;> cases G (l, r) <;> decide
  have hn : pn T {r | F (k, r) ≠ G (l, r)} k l =
      pn T {r | F (k, r) = true ∧ G (l, r) = false} k l +
      pn T {r | F (k, r) = false ∧ G (l, r) = true} k l := by
    refine pn_add T k l (mE true false) (fun r => ?_) (fun r => ?_)
    · simp only [Set.mem_setOf_eq]
      cases F (k, r) <;> cases G (l, r) <;> decide
    · simp only [Set.mem_setOf_eq]
      cases F (k, r) <;> cases G (l, r) <;> decide
  have hu : pn T Set.univ k l =
      pn T {r | F (k, r) = G (l, r)} k l + pn T {r | F (k, r) ≠ G (l, r)} k l := by
    refine pn_add T k l mS (fun r => ?_) (fun r => ?_)
    · simp only [Set.mem_setOf_eq, Set.mem_univ]
      cases F (k, r) <;> cases G (l, r) <;> decide
    · simp only [Set.mem_setOf_eq]
      cases F (k, r) <;> cases G (l, r) <;> decide
  rw [pn_univ] at hu
  have hm := mm_pos T k l
  have d1 : pn T {r | F (k, r) = G (l, r)} k l / mm T k l =
      pn T {r | F (k, r) = true ∧ G (l, r) = true} k l / mm T k l +
      pn T {r | F (k, r) = false ∧ G (l, r) = false} k l / mm T k l := by
    rw [hp, add_div]
  have d2 : pn T {r | F (k, r) ≠ G (l, r)} k l / mm T k l =
      pn T {r | F (k, r) = true ∧ G (l, r) = false} k l / mm T k l +
      pn T {r | F (k, r) = false ∧ G (l, r) = true} k l / mm T k l := by
    rw [hn, add_div]
  have d3 : pn T {r | F (k, r) = G (l, r)} k l / mm T k l +
      pn T {r | F (k, r) ≠ G (l, r)} k l / mm T k l = 1 := by
    rw [← add_div, ← hu]
    exact div_self hm.ne'
  unfold corr
  simp only [Fintype.sum_bool]
  rw [o, o, o, o, show sgn true = (1 : ℝ) from rfl, show sgn false = (-1 : ℝ) from rfl]
  linarith

theorem mdBound [IsFiniteMeasure μ] (T : BellTest Ω μ) (hT : LocalDeterministic T)
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (k k' : Fin T.mA) (l l' : Fin T.mB),
      |chsh T i i' j j'| - 2 ≤ 6 * |condLam T S k l - condLam T S k' l'| := by
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := hT
  have mS : ∀ (k : Fin T.mA) (l : Fin T.mB), MeasurableSet {r : ℝ | F (k, r) = G (l, r)} :=
    fun k l => pairMeas F G hF hG k l
      (MeasurableSet.of_discrete : MeasurableSet {p : Bool × Bool | p.1 = p.2})
  have comp : ∀ (k : Fin T.mA) (l : Fin T.mB),
      pn T {r | F (k, r) = G (l, r)} i j + pn T {r | F (k, r) ≠ G (l, r)} i j = mm T i j := by
    intro k l
    refine pn_compl T i j (mS k l) (fun r => ?_) (fun r => ?_)
    · simp only [Set.mem_setOf_eq]
      cases F (k, r) <;> cases G (l, r) <;> decide
    · simp only [Set.mem_setOf_eq]
      cases F (k, r) <;> cases G (l, r) <;> decide
  have sub1 : pn T {r | F (i', r) = G (j', r)} i j ≤
      pn T {r | F (i, r) = G (j, r)} i j + pn T {r | F (i, r) = G (j', r)} i j +
        pn T {r | F (i', r) = G (j, r)} i j := by
    refine pn_sub3 T i j (fun r => ?_)
    simp only [Set.mem_setOf_eq]
    cases F (i, r) <;> cases F (i', r) <;> cases G (j, r) <;> cases G (j', r) <;> decide
  have sub2 : pn T {r | F (i', r) ≠ G (j', r)} i j ≤
      pn T {r | F (i, r) ≠ G (j, r)} i j + pn T {r | F (i, r) ≠ G (j', r)} i j +
        pn T {r | F (i', r) ≠ G (j, r)} i j := by
    refine pn_sub3 T i j (fun r => ?_)
    simp only [Set.mem_setOf_eq]
    cases F (i, r) <;> cases F (i', r) <;> cases G (j, r) <;> cases G (j', r) <;> decide
  have e1 := comp i j
  have e2 := comp i j'
  have e3 := comp i' j
  have e4 := comp i' j'
  have m0 := mm_pos T i j
  have lo := divle m0 sub1
  rw [add_div, add_div] at lo
  have hi0 : pn T {r | F (i, r) = G (j, r)} i j + pn T {r | F (i, r) = G (j', r)} i j +
      pn T {r | F (i', r) = G (j, r)} i j ≤
        2 * mm T i j + pn T {r | F (i', r) = G (j', r)} i j := by
    linarith
  have hi := divle m0 hi0
  rw [add_div, add_div, add_div, mul_div_assoc, div_self m0.ne', mul_one] at hi
  have cor : ∀ (k : Fin T.mA) (l : Fin T.mB),
      corr T k l = 2 * (pn T {r | F (k, r) = G (l, r)} k l / mm T k l) - 1 :=
    fun k l => corr_formula T F G hF hG hA hB k l
  have hch : chsh T i i' j j' = corr T i j + corr T i j' + corr T i' j - corr T i' j' := rfl
  rw [cor i j, cor i j', cor i' j, cor i' j'] at hch
  have key := chshFinish hch lo hi
  by_contra hne
  push_neg at hne
  have g2 := hne {r | F (i, r) = G (j', r)} (mS i j') i i j' j
  have g3 := hne {r | F (i', r) = G (j, r)} (mS i' j) i' i j j
  have g4 := hne {r | F (i', r) = G (j', r)} (mS i' j') i' i j' j
  simp only [condLam_eq] at g2 g3 g4
  linarith

end Gen

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw e i i' j j'
  haveI := w.prob
  exact mdBound (w.test e) (hw.1 e).1 i i' j j'

theorem obs_mk (t : Om → ℝ) (i j : Fin 2) (x y : Bool) :
    obs (mkTest t) i j x y = (wtN (i, j, x, y) : ℝ) / 20 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [nuJoint, nuMarg]
  ring

theorem corr_mk (t : Om → ℝ) (i j : Fin 2) :
    corr (mkTest t) i j = ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * ((wtN (i, j, x, y) : ℝ) / 20) := by
  unfold corr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun u => sgn x * sgn y * u) (obs_mk t i j x y)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => 0), fun h => ?_⟩
  obtain ⟨S, -, k, k', l, l', hS⟩ := h e0 (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)
  have hc : ∀ (k : Fin 2) (l : Fin 2),
      condLam ((mkWorld fun _ => (0 : ℝ)).test e0) S k l = nu.real {r : ℝ | (0 : ℝ) ∈ S} := by
    intro k l
    have hm : nu.real {r : ℝ | (decR r).1 = k ∧ (decR r).2.1 = l} ≠ 0 := by
      rw [nuMarg]
      norm_num
    show nu.real {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = k ∧ (decR r).2.1 = l} /
      nu.real {r : ℝ | (decR r).1 = k ∧ (decR r).2.1 = l} = nu.real {r : ℝ | (0 : ℝ) ∈ S}
    rw [const_indep, mul_div_assoc, div_self hm, mul_one]
  have h1 := hc k l
  have h2 := hc k' l'
  have hv : chsh ((mkWorld fun _ => (0 : ℝ)).test e0) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
      (1 : Fin 2) = 14 / 5 := by
    show corr (mkTest fun _ => (0 : ℝ)) (0 : Fin 2) (0 : Fin 2) +
        corr (mkTest fun _ => (0 : ℝ)) (0 : Fin 2) (1 : Fin 2) +
        corr (mkTest fun _ => (0 : ℝ)) (1 : Fin 2) (0 : Fin 2) -
        corr (mkTest fun _ => (0 : ℝ)) (1 : Fin 2) (1 : Fin 2) = 14 / 5
    rw [corr_mk, corr_mk, corr_mk, corr_mk]
    norm_num [Fintype.sum_bool, sgn, wtN]
  rw [h1, h2, sub_self, abs_zero, mul_zero, hv] at hS
  norm_num at hS
