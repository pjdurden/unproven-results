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

section CondDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Conditional probability that the hidden variable lies in `s`, given settings `(i, j)`. -/
def condLam (T : BellTest Ω μ) (s : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

end CondDefs

/-- In every Bell test, any excess of the CHSH value over 2 forces some hidden-variable event
whose conditional probability differs between two setting pairs by at least a sixth of it. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ∀ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧
      ∃ (k k' : Fin (w.test e).mA) (l l' : Fin (w.test e).mB),
        |chsh (w.test e) i i' j j'| - 2 ≤
          6 * |condLam (w.test e) s k l - condLam (w.test e) s k' l'|

-- @@ Proof
open MeasureTheory

section Gen
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem realCongr (p q : Ω → Prop) (h : ∀ᵐ ω ∂μ, (p ω ↔ q ω)) :
    μ.real {ω | p ω} = μ.real {ω | q ω} := by
  have hst : ({ω | p ω} : Set Ω) =ᵐ[μ] {ω | q ω} := by
    first
    | exact h.mono fun ω hω => propext hω
    | exact Filter.eventuallyEq_set.mpr h
  show (μ {ω | p ω}).toReal = (μ {ω | q ω}).toReal
  rw [measure_congr hst]

theorem splitP [IsFiniteMeasure μ] (p q : Ω → Prop) (hq : MeasurableSet {ω | q ω}) :
    μ.real {ω | p ω} = μ.real {ω | p ω ∧ q ω} + μ.real {ω | p ω ∧ ¬ q ω} := by
  have h : μ {ω | p ω ∧ q ω} + μ {ω | p ω ∧ ¬ q ω} = μ {ω | p ω} := by
    first
    | exact measure_inter_add_diff {ω | p ω} hq
    | exact measure_inter_add_diff _ hq
    | exact measure_inter_add_diff₀ _ hq.nullMeasurableSet
  show (μ {ω | p ω}).toReal = (μ {ω | p ω ∧ q ω}).toReal + (μ {ω | p ω ∧ ¬ q ω}).toReal
  rw [← h, ENNReal.toReal_add (measure_ne_top μ {ω | p ω ∧ q ω})
    (measure_ne_top μ {ω | p ω ∧ ¬ q ω})]

theorem splitQ [IsFiniteMeasure μ] (p q : Ω → Prop) (hq : MeasurableSet {ω | q ω}) :
    μ.real {ω | p ω} = μ.real {ω | q ω ∧ p ω} + μ.real {ω | ¬ q ω ∧ p ω} := by
  have h1 := splitP (μ := μ) p q hq
  have h2 : μ.real {ω | p ω ∧ q ω} = μ.real {ω | q ω ∧ p ω} := by
    apply realCongr
    filter_upwards with ω
    exact and_comm
  have h3 : μ.real {ω | p ω ∧ ¬ q ω} = μ.real {ω | ¬ q ω ∧ p ω} := by
    apply realCongr
    filter_upwards with ω
    exact and_comm
  linarith

theorem union3 [IsFiniteMeasure μ] (p q r s : Ω → Prop) (h : ∀ ω, p ω → q ω ∨ r ω ∨ s ω) :
    μ.real {ω | p ω} ≤ μ.real {ω | q ω} + μ.real {ω | r ω} + μ.real {ω | s ω} := by
  have hsub : {ω | p ω} ⊆ {ω | q ω} ∪ {ω | r ω} ∪ {ω | s ω} := by
    intro ω hω
    rcases h ω hω with h' | h' | h'
    · first
      | exact Or.inl (Or.inl h')
      | (simp only [Set.mem_union, Set.mem_setOf_eq]; tauto)
    · first
      | exact Or.inl (Or.inr h')
      | (simp only [Set.mem_union, Set.mem_setOf_eq]; tauto)
    · first
      | exact Or.inr h'
      | (simp only [Set.mem_union, Set.mem_setOf_eq]; tauto)
  have hq := measure_ne_top μ {ω | q ω}
  have hr := measure_ne_top μ {ω | r ω}
  have hs := measure_ne_top μ {ω | s ω}
  have h1 : μ {ω | p ω} ≤ μ {ω | q ω} + μ {ω | r ω} + μ {ω | s ω} :=
    calc μ {ω | p ω} ≤ μ ({ω | q ω} ∪ {ω | r ω} ∪ {ω | s ω}) := measure_mono hsub
      _ ≤ μ ({ω | q ω} ∪ {ω | r ω}) + μ {ω | s ω} := measure_union_le _ _
      _ ≤ μ {ω | q ω} + μ {ω | r ω} + μ {ω | s ω} :=
          add_le_add (measure_union_le _ _) le_rfl
  calc μ.real {ω | p ω} = (μ {ω | p ω}).toReal := rfl
    _ ≤ (μ {ω | q ω} + μ {ω | r ω} + μ {ω | s ω}).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hq, hr⟩, hs⟩) h1
    _ = (μ {ω | q ω}).toReal + (μ {ω | r ω}).toReal + (μ {ω | s ω}).toReal := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hq, hr⟩) hs, ENNReal.toReal_add hq hr]
    _ = μ.real {ω | q ω} + μ.real {ω | r ω} + μ.real {ω | s ω} := rfl

theorem sumLemma [IsFiniteMeasure μ] (f g : Ω → Bool) (M : Ω → Prop)
    (hf : MeasurableSet {ω | f ω = true}) (hg : MeasurableSet {ω | g ω = true})
    (hM : μ.real {ω | M ω} ≠ 0) :
    ∑ x : Bool, ∑ y : Bool, sgn x * sgn y *
        (μ.real {ω | f ω = x ∧ g ω = y ∧ M ω} / μ.real {ω | M ω}) =
      2 * (μ.real {ω | f ω = g ω ∧ M ω} / μ.real {ω | M ω}) - 1 := by
  have s1 : μ.real {ω | M ω} =
      μ.real {ω | M ω ∧ f ω = true} + μ.real {ω | M ω ∧ ¬ f ω = true} :=
    splitP M (fun ω => f ω = true) hf
  have s2 : μ.real {ω | M ω ∧ f ω = true} =
      μ.real {ω | (M ω ∧ f ω = true) ∧ g ω = true} +
        μ.real {ω | (M ω ∧ f ω = true) ∧ ¬ g ω = true} :=
    splitP (fun ω => M ω ∧ f ω = true) (fun ω => g ω = true) hg
  have s3 : μ.real {ω | M ω ∧ ¬ f ω = true} =
      μ.real {ω | (M ω ∧ ¬ f ω = true) ∧ g ω = true} +
        μ.real {ω | (M ω ∧ ¬ f ω = true) ∧ ¬ g ω = true} :=
    splitP (fun ω => M ω ∧ ¬ f ω = true) (fun ω => g ω = true) hg
  have s4 : μ.real {ω | f ω = g ω ∧ M ω} =
      μ.real {ω | (f ω = g ω ∧ M ω) ∧ g ω = true} +
        μ.real {ω | (f ω = g ω ∧ M ω) ∧ ¬ g ω = true} :=
    splitP (fun ω => f ω = g ω ∧ M ω) (fun ω => g ω = true) hg
  have e1 : μ.real {ω | f ω = true ∧ g ω = true ∧ M ω} =
      μ.real {ω | (M ω ∧ f ω = true) ∧ g ω = true} := by
    apply realCongr
    filter_upwards with ω
    cases f ω <;> cases g ω <;> simp
  have e2 : μ.real {ω | f ω = true ∧ g ω = false ∧ M ω} =
      μ.real {ω | (M ω ∧ f ω = true) ∧ ¬ g ω = true} := by
    apply realCongr
    filter_upwards with ω
    cases f ω <;> cases g ω <;> simp
  have e3 : μ.real {ω | f ω = false ∧ g ω = true ∧ M ω} =
      μ.real {ω | (M ω ∧ ¬ f ω = true) ∧ g ω = true} := by
    apply realCongr
    filter_upwards with ω
    cases f ω <;> cases g ω <;> simp
  have e4 : μ.real {ω | f ω = false ∧ g ω = false ∧ M ω} =
      μ.real {ω | (M ω ∧ ¬ f ω = true) ∧ ¬ g ω = true} := by
    apply realCongr
    filter_upwards with ω
    cases f ω <;> cases g ω <;> simp
  have e5 : μ.real {ω | (f ω = g ω ∧ M ω) ∧ g ω = true} =
      μ.real {ω | (M ω ∧ f ω = true) ∧ g ω = true} := by
    apply realCongr
    filter_upwards with ω
    cases f ω <;> cases g ω <;> simp
  have e6 : μ.real {ω | (f ω = g ω ∧ M ω) ∧ ¬ g ω = true} =
      μ.real {ω | (M ω ∧ ¬ f ω = true) ∧ ¬ g ω = true} := by
    apply realCongr
    filter_upwards with ω
    cases f ω <;> cases g ω <;> simp
  have key : μ.real {ω | f ω = true ∧ g ω = true ∧ M ω} -
      μ.real {ω | f ω = true ∧ g ω = false ∧ M ω} -
      μ.real {ω | f ω = false ∧ g ω = true ∧ M ω} +
      μ.real {ω | f ω = false ∧ g ω = false ∧ M ω} =
      2 * μ.real {ω | f ω = g ω ∧ M ω} - μ.real {ω | M ω} := by
    linarith
  have st : sgn true = 1 := rfl
  have sf : sgn false = -1 := rfl
  simp only [Fintype.sum_bool, st, sf]
  linear_combination (μ.real {ω | M ω})⁻¹ * key - mul_inv_cancel₀ hM

theorem frac4 (x1 x2 x3 x4 D : ℝ) (hD : 0 < D) (h0 : 0 ≤ x1 + x2 + x3 - x4)
    (h2 : x1 + x2 + x3 - x4 ≤ 2 * D) :
    0 ≤ x1 / D + x2 / D + x3 / D - x4 / D ∧ x1 / D + x2 / D + x3 / D - x4 / D ≤ 2 := by
  have e : x1 / D + x2 / D + x3 / D - x4 / D = (x1 + x2 + x3 - x4) / D := by ring
  rw [e]
  refine ⟨div_nonneg h0 hD.le, ?_⟩
  first
  | rw [div_le_iff₀ hD]
  | rw [div_le_iff hD]
  linarith

theorem boolB : ∀ a a' b b' : Bool, a' = b' → a = b ∨ a = b' ∨ a' = b := by
  first
  | decide
  | (intro a a' b b'; cases a <;> cases a' <;> cases b <;> cases b' <;> decide)

theorem boolC : ∀ a a' b b' : Bool, ¬ a' = b' → ¬ a = b ∨ ¬ a = b' ∨ ¬ a' = b := by
  first
  | decide
  | (intro a a' b b'; cases a <;> cases a' <;> cases b <;> cases b' <;> decide)

/-- Hidden-variable values on which the outcomes for settings `k` and `l` agree. -/
def agr {mA mB : ℕ} (F : Fin mA × ℝ → Bool) (G : Fin mB × ℝ → Bool) (k : Fin mA)
    (l : Fin mB) : Set ℝ :=
  {r | F (k, r) = G (l, r)}

theorem agr_meas {mA mB : ℕ} {F : Fin mA × ℝ → Bool} {G : Fin mB × ℝ → Bool}
    (hF : Measurable F) (hG : Measurable G) (k : Fin mA) (l : Fin mB) :
    MeasurableSet (agr F G k l) := by
  have h1 : Measurable (fun r : ℝ => F (k, r)) := by
    first
    | fun_prop
    | exact hF.comp (measurable_const.prodMk measurable_id)
    | exact hF.comp (measurable_const.prod_mk measurable_id)
  have h2 : Measurable (fun r : ℝ => G (l, r)) := by
    first
    | fun_prop
    | exact hG.comp (measurable_const.prodMk measurable_id)
    | exact hG.comp (measurable_const.prod_mk measurable_id)
  have e : agr F G k l =
      ((fun r : ℝ => F (k, r)) ⁻¹' {true} ∩ (fun r : ℝ => G (l, r)) ⁻¹' {true}) ∪
        ((fun r : ℝ => F (k, r)) ⁻¹' {false} ∩ (fun r : ℝ => G (l, r)) ⁻¹' {false}) := by
    ext r
    simp only [agr, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    cases F (k, r) <;> cases G (l, r) <;> simp
  rw [e]
  exact ((h1 (measurableSet_singleton _)).inter (h2 (measurableSet_singleton _))).union
    ((h1 (measurableSet_singleton _)).inter (h2 (measurableSet_singleton _)))

theorem corr_formula (T : BellTest Ω μ) [IsProbabilityMeasure μ]
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) (hF : Measurable F)
    (hG : Measurable G)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = 2 * condLam T (agr F G i j) i j - 1 := by
  have hl : Measurable T.lam := T.lam_meas
  have hfm : Measurable (fun ω => F (i, T.lam ω)) := by
    first
    | fun_prop
    | exact hF.comp (measurable_const.prodMk hl)
    | exact hF.comp (measurable_const.prod_mk hl)
  have hgm : Measurable (fun ω => G (j, T.lam ω)) := by
    first
    | fun_prop
    | exact hG.comp (measurable_const.prodMk hl)
    | exact hG.comp (measurable_const.prod_mk hl)
  have hf : MeasurableSet {ω | F (i, T.lam ω) = true} := hfm (measurableSet_singleton true)
  have hg : MeasurableSet {ω | G (j, T.lam ω) = true} := hgm (measurableSet_singleton true)
  have hD : μ.real {ω | T.a ω = i ∧ T.b ω = j} ≠ 0 :=
    (ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top μ _)).ne'
  have hobs : ∀ x y, obs T i j x y =
      μ.real {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ (T.a ω = i ∧ T.b ω = j)} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
    intro x y
    unfold obs
    congr 1
    apply realCongr
    filter_upwards [hA, hB] with ω h1 h2
    constructor
    · rintro ⟨hx, hy, hi, hj⟩
      refine ⟨?_, ?_, hi, hj⟩
      · rw [← hi, ← h1]
        exact hx
      · rw [← hj, ← h2]
        exact hy
    · rintro ⟨hx, hy, hi, hj⟩
      refine ⟨?_, ?_, hi, hj⟩
      · rw [h1, hi]
        exact hx
      · rw [h2, hj]
        exact hy
  have hsum : ∑ x : Bool, ∑ y : Bool, sgn x * sgn y *
      (μ.real {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ (T.a ω = i ∧ T.b ω = j)} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j}) =
      2 * (μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ (T.a ω = i ∧ T.b ω = j)} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j}) - 1 :=
    sumLemma (fun ω => F (i, T.lam ω)) (fun ω => G (j, T.lam ω))
      (fun ω => T.a ω = i ∧ T.b ω = j) hf hg hD
  unfold corr condLam
  simp only [hobs]
  exact hsum

theorem compl_split (T : BellTest Ω μ) [IsFiniteMeasure μ] (X : Set ℝ) (hX : MeasurableSet X)
    (k : Fin T.mA) (l : Fin T.mB) :
    μ.real {ω | T.a ω = k ∧ T.b ω = l} =
      μ.real {ω | T.lam ω ∈ X ∧ T.a ω = k ∧ T.b ω = l} +
        μ.real {ω | T.lam ω ∈ Xᶜ ∧ T.a ω = k ∧ T.b ω = l} :=
  splitQ (fun ω => T.a ω = k ∧ T.b ω = l) (fun ω => T.lam ω ∈ X) (T.lam_meas hX)

theorem bell_cond (T : BellTest Ω μ) [IsProbabilityMeasure μ]
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) (hF : Measurable F)
    (hG : Measurable G) (i i' : Fin T.mA) (j j' : Fin T.mB) (k : Fin T.mA) (l : Fin T.mB) :
    0 ≤ condLam T (agr F G i j) k l + condLam T (agr F G i j') k l +
        condLam T (agr F G i' j) k l - condLam T (agr F G i' j') k l ∧
    condLam T (agr F G i j) k l + condLam T (agr F G i j') k l +
        condLam T (agr F G i' j) k l - condLam T (agr F G i' j') k l ≤ 2 := by
  have hD : 0 < μ.real {ω | T.a ω = k ∧ T.b ω = l} :=
    ENNReal.toReal_pos (T.settings_pos k l) (measure_ne_top μ _)
  have up : μ.real {ω | T.lam ω ∈ agr F G i' j' ∧ T.a ω = k ∧ T.b ω = l} ≤
      μ.real {ω | T.lam ω ∈ agr F G i j ∧ T.a ω = k ∧ T.b ω = l} +
      μ.real {ω | T.lam ω ∈ agr F G i j' ∧ T.a ω = k ∧ T.b ω = l} +
      μ.real {ω | T.lam ω ∈ agr F G i' j ∧ T.a ω = k ∧ T.b ω = l} := by
    apply union3
    intro ω hω
    obtain ⟨h4, hM⟩ := hω
    have h4' : F (i', T.lam ω) = G (j', T.lam ω) := h4
    rcases boolB (F (i, T.lam ω)) (F (i', T.lam ω)) (G (j, T.lam ω)) (G (j', T.lam ω)) h4'
      with h | h | h
    · exact Or.inl ⟨h, hM⟩
    · exact Or.inr (Or.inl ⟨h, hM⟩)
    · exact Or.inr (Or.inr ⟨h, hM⟩)
  have dn : μ.real {ω | T.lam ω ∈ (agr F G i' j')ᶜ ∧ T.a ω = k ∧ T.b ω = l} ≤
      μ.real {ω | T.lam ω ∈ (agr F G i j)ᶜ ∧ T.a ω = k ∧ T.b ω = l} +
      μ.real {ω | T.lam ω ∈ (agr F G i j')ᶜ ∧ T.a ω = k ∧ T.b ω = l} +
      μ.real {ω | T.lam ω ∈ (agr F G i' j)ᶜ ∧ T.a ω = k ∧ T.b ω = l} := by
    apply union3
    intro ω hω
    obtain ⟨h4, hM⟩ := hω
    have h4' : ¬ F (i', T.lam ω) = G (j', T.lam ω) := h4
    rcases boolC (F (i, T.lam ω)) (F (i', T.lam ω)) (G (j, T.lam ω)) (G (j', T.lam ω)) h4'
      with h | h | h
    · exact Or.inl ⟨h, hM⟩
    · exact Or.inr (Or.inl ⟨h, hM⟩)
    · exact Or.inr (Or.inr ⟨h, hM⟩)
  have c1 := compl_split T (agr F G i j) (agr_meas hF hG i j) k l
  have c2 := compl_split T (agr F G i j') (agr_meas hF hG i j') k l
  have c3 := compl_split T (agr F G i' j) (agr_meas hF hG i' j) k l
  have c4 := compl_split T (agr F G i' j') (agr_meas hF hG i' j') k l
  unfold condLam
  exact frac4 _ _ _ _ _ hD (by linarith) (by linarith)

theorem bell_bound (T : BellTest Ω μ) [IsProbabilityMeasure μ] (hT : LocalDeterministic T)
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k k' : Fin T.mA) (l l' : Fin T.mB),
      |chsh T i i' j j'| - 2 ≤ 6 * |condLam T s k l - condLam T s k' l'| := by
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := hT
  by_contra hcon
  push_neg at hcon
  have h2 := hcon _ (agr_meas hF hG i j') i i j' j
  have h3 := hcon _ (agr_meas hF hG i' j) i' i j j
  have h4 := hcon _ (agr_meas hF hG i' j') i' i j' j
  have k1 := corr_formula T F G hF hG hA hB i j
  have k2 := corr_formula T F G hF hG hA hB i j'
  have k3 := corr_formula T F G hF hG hA hB i' j
  have k4 := corr_formula T F G hF hG hA hB i' j'
  obtain ⟨b0, b2⟩ := bell_cond T F G hF hG i i' j j' i j
  have hS : chsh T i i' j j' = corr T i j + corr T i j' + corr T i' j - corr T i' j' := rfl
  have a2 := le_abs_self (condLam T (agr F G i j') i j' - condLam T (agr F G i j') i j)
  have a2' := neg_abs_le (condLam T (agr F G i j') i j' - condLam T (agr F G i j') i j)
  have a3 := le_abs_self (condLam T (agr F G i' j) i' j - condLam T (agr F G i' j) i j)
  have a3' := neg_abs_le (condLam T (agr F G i' j) i' j - condLam T (agr F G i' j) i j)
  have a4 := le_abs_self (condLam T (agr F G i' j') i' j' - condLam T (agr F G i' j') i j)
  have a4' := neg_abs_le (condLam T (agr F G i' j') i' j' - condLam T (agr F G i' j') i j)
  have habs : |chsh T i i' j j'| ≤ 2 + 2 *
      (|condLam T (agr F G i j') i j' - condLam T (agr F G i j') i j| +
        |condLam T (agr F G i' j) i' j - condLam T (agr F G i' j) i j| +
        |condLam T (agr F G i' j') i' j' - condLam T (agr F G i' j') i j|) := by
    rw [abs_le]
    constructor <;> linarith
  linarith

end Gen

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Result
  intro e i i' j j'
  haveI : IsProbabilityMeasure w.μ := w.prob
  exact bell_bound (w.test e) (hw.1 e).1 i i' j j'

theorem obs_gen (t : Om → ℝ) (i j : Fin 2) (x y : Bool) :
    obs (mkTest t) i j x y = (wtN (i, j, x, y) : ℝ) / 20 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [nuJoint, nuMarg]
  ring

theorem corr_gen (t : Om → ℝ) (i j : Fin 2) :
    corr (mkTest t) i j =
      ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * ((wtN (i, j, x, y) : ℝ) / 20) := by
  unfold corr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun u => sgn x * sgn y * u) (obs_gen t i j x y)

theorem chsh_gen (t : Om → ℝ) :
    2 < |chsh (mkTest t) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)| := by
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have h00 := corr_gen t 0 0
  have h01 := corr_gen t 0 1
  have h10 := corr_gen t 1 0
  have h11 := corr_gen t 1 1
  have k : (2 : ℝ) < corr (mkTest t) (0 : Fin 2) (0 : Fin 2) +
      corr (mkTest t) (0 : Fin 2) (1 : Fin 2) +
      corr (mkTest t) (1 : Fin 2) (0 : Fin 2) - corr (mkTest t) (1 : Fin 2) (1 : Fin 2) := by
    rw [h00, h01, h10, h11]
    norm_num [Fintype.sum_bool, sgn, wtN]
  exact k

theorem cond0 (s : Set ℝ) (k l : Fin 2) :
    condLam (mkTest (fun _ => (0 : ℝ))) s k l = nu.real {r : ℝ | (0 : ℝ) ∈ s} := by
  show nu.real {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = k ∧ (decR r).2.1 = l} /
    nu.real {r : ℝ | (decR r).1 = k ∧ (decR r).2.1 = l} = _
  rw [const_indep, nuMarg, mul_div_assoc, div_self (by norm_num : (20 / 80 : ℝ) ≠ 0),
    mul_one]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => (0 : ℝ)), fun h => ?_⟩
  obtain ⟨s, _, k, k', l, l', hk⟩ := h e0 (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)
  have hk' : |chsh (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
      (1 : Fin 2)| - 2 ≤
      6 * |condLam (mkTest (fun _ => (0 : ℝ))) s k l -
        condLam (mkTest (fun _ => (0 : ℝ))) s k' l'| := hk
  have hc := chsh_gen (fun _ => (0 : ℝ))
  have h0 : |condLam (mkTest (fun _ => (0 : ℝ))) s k l -
      condLam (mkTest (fun _ => (0 : ℝ))) s k' l'| = 0 := by
    rw [cond0 s k l, cond0 s k' l', sub_self, abs_zero]
  rw [h0] at hk'
  linarith
