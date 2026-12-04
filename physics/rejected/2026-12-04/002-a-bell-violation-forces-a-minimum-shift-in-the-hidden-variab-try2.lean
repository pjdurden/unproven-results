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

/-- Conditional probability that the hidden variable lies in `s`, given the setting pair. -/
def condP {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) (s : Set ℝ) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Some Bell test exceeds the CHSH bound, and some hidden-variable event changes its
conditional probability between two setting choices by at least a sixth of the excess. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'| ∧
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB),
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condP (w.test e) k l s - condP (w.test e) i' j' s|

-- @@ Proof
open MeasureTheory

theorem measSet_eq {p q : ℝ → Bool} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {ω | p ω = q ω} := by
  have h : {ω | p ω = q ω} =
      (p ⁻¹' {true} ∩ q ⁻¹' {true}) ∪ (p ⁻¹' {false} ∩ q ⁻¹' {false}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    cases p ω <;> cases q ω <;> simp
  rw [h]
  exact ((hp (measurableSet_singleton _)).inter (hq (measurableSet_singleton _))).union
    ((hp (measurableSet_singleton _)).inter (hq (measurableSet_singleton _)))

theorem meas_comp {α : Type} [MeasurableSpace α] (F : α × ℝ → Bool) (hF : Measurable F)
    (x : α) (g : ℝ → ℝ) (hg : Measurable g) : Measurable (fun ω => F (x, g ω)) := by
  first
  | exact hF.comp (measurable_const.prodMk hg)
  | exact hF.comp (measurable_const.prod_mk hg)
  | fun_prop

theorem ineq_div (x1 x2 x3 x4 m : ℝ) (hm : 0 < m) (h1 : x4 ≤ x1 + x2 + x3)
    (h2 : x1 + x2 + x3 ≤ 2 * m + x4) :
    x4 / m ≤ x1 / m + x2 / m + x3 / m ∧ x1 / m + x2 / m + x3 / m ≤ 2 + x4 / m := by
  have hw : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
  have hmw : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have k1 := mul_le_mul_of_nonneg_right h1 hw
  have k2 := mul_le_mul_of_nonneg_right h2 hw
  have e1 : (x1 + x2 + x3) * m⁻¹ = x1 / m + x2 / m + x3 / m := by ring
  have e2 : (2 * m + x4) * m⁻¹ = 2 + x4 / m := by
    rw [add_mul, mul_assoc, hmw, mul_one, div_eq_mul_inv]
  have e3 : x4 * m⁻¹ = x4 / m := (div_eq_mul_inv x4 m).symm
  constructor <;> linarith

theorem pick3 (S R1 R2 R3 R4 P1 P2 P3 : ℝ)
    (h : S = (2 * P1 - 1) + (2 * P2 - 1) + (2 * P3 - 1) - (2 * R4 - 1))
    (lo : R4 ≤ R1 + R2 + R3) (hi : R1 + R2 + R3 ≤ 2 + R4) :
    |S| - 2 ≤ 6 * |P1 - R1| ∨ |S| - 2 ≤ 6 * |P2 - R2| ∨ |S| - 2 ≤ 6 * |P3 - R3| := by
  have a1 := le_abs_self (P1 - R1)
  have b1 := neg_abs_le (P1 - R1)
  have a2 := le_abs_self (P2 - R2)
  have b2 := neg_abs_le (P2 - R2)
  have a3 := le_abs_self (P3 - R3)
  have b3 := neg_abs_le (P3 - R3)
  have hb : |S| ≤ 2 + 2 * (|P1 - R1| + |P2 - R2| + |P3 - R3|) := by
    rw [abs_le]
    constructor <;> linarith
  by_cases h1 : |P2 - R2| ≤ |P1 - R1| ∧ |P3 - R3| ≤ |P1 - R1|
  · left
    linarith [h1.1, h1.2]
  · right
    by_cases h2 : |P3 - R3| ≤ |P2 - R2|
    · left
      have h3 : |P1 - R1| ≤ |P2 - R2| := by
        by_contra hc
        push_neg at hc
        exact h1 ⟨hc.le, le_trans h2 hc.le⟩
      linarith
    · right
      push_neg at h2
      have h3 : |P1 - R1| ≤ |P3 - R3| := by
        by_contra hc
        push_neg at hc
        exact h1 ⟨le_trans h2.le hc.le, hc.le⟩
      linarith

section Aux
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem mR_congr {s t : Set ℝ} (h : ∀ ω, ω ∈ s ↔ ω ∈ t) : μ.real s = μ.real t := by
  rw [Set.ext h]

theorem mR_mono {s t : Set ℝ} (h : s ⊆ t) : μ.real s ≤ μ.real t := by
  show (μ s).toReal ≤ (μ t).toReal
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono h)

theorem mR_ul (s t : Set ℝ) : μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal ≤ (μ s).toReal + (μ t).toReal
  rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)

theorem mR_ui (s t : Set ℝ) (ht : MeasurableSet t) :
    μ.real (s ∪ t) + μ.real (s ∩ t) = μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal + (μ (s ∩ t)).toReal = (μ s).toReal + (μ t).toReal
  rw [← ENNReal.toReal_add (measure_ne_top μ (s ∪ t)) (measure_ne_top μ (s ∩ t)),
    ← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t),
    measure_union_add_inter s ht]

theorem mR_split (p q : ℝ → Prop) (hq : MeasurableSet {ω | q ω}) :
    μ.real {ω | p ω} = μ.real {ω | p ω ∧ q ω} + μ.real {ω | p ω ∧ ¬ q ω} := by
  have h : μ {ω | p ω ∧ q ω} + μ {ω | p ω ∧ ¬ q ω} = μ {ω | p ω} :=
    measure_inter_add_diff {ω | p ω} hq
  show (μ {ω | p ω}).toReal = (μ {ω | p ω ∧ q ω}).toReal + (μ {ω | p ω ∧ ¬ q ω}).toReal
  rw [← h, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]

theorem mR_total (u v : ℝ → Bool) (e : ℝ → Prop) (hu : Measurable u) (hv : Measurable v) :
    μ.real {ω | u ω = true ∧ v ω = true ∧ e ω} + μ.real {ω | u ω = true ∧ v ω = false ∧ e ω} +
      μ.real {ω | u ω = false ∧ v ω = true ∧ e ω} +
      μ.real {ω | u ω = false ∧ v ω = false ∧ e ω} = μ.real {ω | e ω} := by
  have mu1 : MeasurableSet {ω | u ω = true} := hu (measurableSet_singleton true)
  have mv1 : MeasurableSet {ω | v ω = true} := hv (measurableSet_singleton true)
  have h0 : μ.real {ω | e ω} =
      μ.real {ω | e ω ∧ u ω = true} + μ.real {ω | e ω ∧ ¬ u ω = true} :=
    mR_split (fun ω => e ω) (fun ω => u ω = true) mu1
  have h1 : μ.real {ω | e ω ∧ u ω = true} =
      μ.real {ω | (e ω ∧ u ω = true) ∧ v ω = true} +
        μ.real {ω | (e ω ∧ u ω = true) ∧ ¬ v ω = true} :=
    mR_split (fun ω => e ω ∧ u ω = true) (fun ω => v ω = true) mv1
  have h2 : μ.real {ω | e ω ∧ ¬ u ω = true} =
      μ.real {ω | (e ω ∧ ¬ u ω = true) ∧ v ω = true} +
        μ.real {ω | (e ω ∧ ¬ u ω = true) ∧ ¬ v ω = true} :=
    mR_split (fun ω => e ω ∧ ¬ u ω = true) (fun ω => v ω = true) mv1
  have k1 : μ.real {ω | (e ω ∧ u ω = true) ∧ v ω = true} =
      μ.real {ω | u ω = true ∧ v ω = true ∧ e ω} :=
    mR_congr fun ω => by
      simp only [Set.mem_setOf_eq]
      cases u ω <;> cases v ω <;> simp
  have k2 : μ.real {ω | (e ω ∧ u ω = true) ∧ ¬ v ω = true} =
      μ.real {ω | u ω = true ∧ v ω = false ∧ e ω} :=
    mR_congr fun ω => by
      simp only [Set.mem_setOf_eq]
      cases u ω <;> cases v ω <;> simp
  have k3 : μ.real {ω | (e ω ∧ ¬ u ω = true) ∧ v ω = true} =
      μ.real {ω | u ω = false ∧ v ω = true ∧ e ω} :=
    mR_congr fun ω => by
      simp only [Set.mem_setOf_eq]
      cases u ω <;> cases v ω <;> simp
  have k4 : μ.real {ω | (e ω ∧ ¬ u ω = true) ∧ ¬ v ω = true} =
      μ.real {ω | u ω = false ∧ v ω = false ∧ e ω} :=
    mR_congr fun ω => by
      simp only [Set.mem_setOf_eq]
      cases u ω <;> cases v ω <;> simp
  linarith

theorem mR_agree (u v : ℝ → Bool) (e : ℝ → Prop) (hu : Measurable u) :
    μ.real {ω | u ω = true ∧ v ω = true ∧ e ω} + μ.real {ω | u ω = false ∧ v ω = false ∧ e ω} =
      μ.real {ω | u ω = v ω ∧ e ω} := by
  have mu1 : MeasurableSet {ω | u ω = true} := hu (measurableSet_singleton true)
  have h0 : μ.real {ω | u ω = v ω ∧ e ω} =
      μ.real {ω | (u ω = v ω ∧ e ω) ∧ u ω = true} +
        μ.real {ω | (u ω = v ω ∧ e ω) ∧ ¬ u ω = true} :=
    mR_split (fun ω => u ω = v ω ∧ e ω) (fun ω => u ω = true) mu1
  have k1 : μ.real {ω | (u ω = v ω ∧ e ω) ∧ u ω = true} =
      μ.real {ω | u ω = true ∧ v ω = true ∧ e ω} :=
    mR_congr fun ω => by
      simp only [Set.mem_setOf_eq]
      cases u ω <;> cases v ω <;> simp
  have k2 : μ.real {ω | (u ω = v ω ∧ e ω) ∧ ¬ u ω = true} =
      μ.real {ω | u ω = false ∧ v ω = false ∧ e ω} :=
    mR_congr fun ω => by
      simp only [Set.mem_setOf_eq]
      cases u ω <;> cases v ω <;> simp
  linarith

theorem mR_bell (p1 p2 q1 q2 : ℝ → Bool) (e : ℝ → Prop)
    (m2 : MeasurableSet {ω | p1 ω = q2 ω ∧ e ω}) (m3 : MeasurableSet {ω | p2 ω = q1 ω ∧ e ω}) :
    μ.real {ω | p2 ω = q2 ω ∧ e ω} ≤ μ.real {ω | p1 ω = q1 ω ∧ e ω} +
        μ.real {ω | p1 ω = q2 ω ∧ e ω} + μ.real {ω | p2 ω = q1 ω ∧ e ω} ∧
    μ.real {ω | p1 ω = q1 ω ∧ e ω} + μ.real {ω | p1 ω = q2 ω ∧ e ω} +
        μ.real {ω | p2 ω = q1 ω ∧ e ω} ≤
      2 * μ.real {ω | e ω} + μ.real {ω | p2 ω = q2 ω ∧ e ω} := by
  constructor
  · have hsub : {ω | p2 ω = q2 ω ∧ e ω} ⊆
        ({ω | p1 ω = q1 ω ∧ e ω} ∪ {ω | p1 ω = q2 ω ∧ e ω}) ∪ {ω | p2 ω = q1 ω ∧ e ω} := by
      rintro ω ⟨h, he⟩
      simp only [Set.mem_union, Set.mem_setOf_eq]
      revert h
      cases p1 ω <;> cases p2 ω <;> cases q1 ω <;> cases q2 ω <;> simp [he]
    have a1 := mR_mono (μ := μ) hsub
    have a2 := mR_ul (μ := μ) ({ω | p1 ω = q1 ω ∧ e ω} ∪ {ω | p1 ω = q2 ω ∧ e ω})
      {ω | p2 ω = q1 ω ∧ e ω}
    have a3 := mR_ul (μ := μ) {ω | p1 ω = q1 ω ∧ e ω} {ω | p1 ω = q2 ω ∧ e ω}
    linarith
  · have h12 := mR_ui (μ := μ) {ω | p1 ω = q1 ω ∧ e ω} {ω | p1 ω = q2 ω ∧ e ω} m2
    have h3 := mR_ui (μ := μ) ({ω | p1 ω = q1 ω ∧ e ω} ∩ {ω | p1 ω = q2 ω ∧ e ω})
      {ω | p2 ω = q1 ω ∧ e ω} m3
    have b1 : μ.real ({ω | p1 ω = q1 ω ∧ e ω} ∪ {ω | p1 ω = q2 ω ∧ e ω}) ≤
        μ.real {ω | e ω} :=
      mR_mono (Set.union_subset (fun ω h => h.2) (fun ω h => h.2))
    have b2 : μ.real (({ω | p1 ω = q1 ω ∧ e ω} ∩ {ω | p1 ω = q2 ω ∧ e ω}) ∪
        {ω | p2 ω = q1 ω ∧ e ω}) ≤ μ.real {ω | e ω} :=
      mR_mono (Set.union_subset (fun ω h => h.1.2) (fun ω h => h.2))
    have b3 : μ.real (({ω | p1 ω = q1 ω ∧ e ω} ∩ {ω | p1 ω = q2 ω ∧ e ω}) ∩
        {ω | p2 ω = q1 ω ∧ e ω}) ≤ μ.real {ω | p2 ω = q2 ω ∧ e ω} :=
      mR_mono (fun ω h => ⟨h.2.1.trans (h.1.1.1.symm.trans h.1.2.1), h.1.1.2⟩)
    linarith

end Aux

theorem corr_lhv {μ : Measure ℝ} [IsProbabilityMeasure μ] (T : BellTest ℝ μ)
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = 2 * condP T i j {r | F (i, r) = G (j, r)} - 1 := by
  have hm : 0 < μ.real {ω | T.a ω = i ∧ T.b ω = j} :=
    ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top μ _)
  have hcorr : corr T i j =
      (μ.real {ω | T.A ω = true ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j}
        + μ.real {ω | T.A ω = false ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j}
        - μ.real {ω | T.A ω = true ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j}
        - μ.real {ω | T.A ω = false ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j})
        / μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
    unfold corr obs
    simp only [Fintype.sum_bool, sgn]
    ring
  have hT : μ.real {ω | T.A ω = true ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j}
      + μ.real {ω | T.A ω = true ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j}
      + μ.real {ω | T.A ω = false ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j}
      + μ.real {ω | T.A ω = false ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j}
      = μ.real {ω | T.a ω = i ∧ T.b ω = j} :=
    mR_total T.A T.B (fun ω => T.a ω = i ∧ T.b ω = j) T.A_meas T.B_meas
  have hA : μ.real {ω | T.A ω = true ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j}
      + μ.real {ω | T.A ω = false ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j}
      = μ.real {ω | T.A ω = T.B ω ∧ T.a ω = i ∧ T.b ω = j} :=
    mR_agree T.A T.B (fun ω => T.a ω = i ∧ T.b ω = j) T.A_meas
  have hae : {ω | T.A ω = T.B ω ∧ T.a ω = i ∧ T.b ω = j} =ᵐ[μ]
      {ω | T.lam ω ∈ {r | F (i, r) = G (j, r)} ∧ T.a ω = i ∧ T.b ω = j} := by
    filter_upwards [hF, hG] with ω h1 h2
    have key : (T.A ω = T.B ω ∧ T.a ω = i ∧ T.b ω = j) ↔
        (F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j) := by
      constructor
      · rintro ⟨hAB, ha, hb⟩
        refine ⟨?_, ha, hb⟩
        rw [← ha, ← hb, ← h1, ← h2]
        exact hAB
      · rintro ⟨hs, ha, hb⟩
        refine ⟨?_, ha, hb⟩
        rw [h1, h2, ha, hb]
        exact hs
    first
    | exact key
    | exact propext key
  have hJ : μ.real {ω | T.A ω = T.B ω ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | T.lam ω ∈ {r | F (i, r) = G (j, r)} ∧ T.a ω = i ∧ T.b ω = j} :=
    congrArg ENNReal.toReal (measure_congr hae)
  have hnum : μ.real {ω | T.A ω = true ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j}
        + μ.real {ω | T.A ω = false ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j}
        - μ.real {ω | T.A ω = true ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j}
        - μ.real {ω | T.A ω = false ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j}
      = 2 * μ.real {ω | T.lam ω ∈ {r | F (i, r) = G (j, r)} ∧ T.a ω = i ∧ T.b ω = j}
        - μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
    linarith
  show corr T i j =
    2 * (μ.real {ω | T.lam ω ∈ {r | F (i, r) = G (j, r)} ∧ T.a ω = i ∧ T.b ω = j} /
      μ.real {ω | T.a ω = i ∧ T.b ω = j}) - 1
  rw [hcorr, hnum, sub_div, div_self hm.ne']
  ring

theorem bell_ref {μ : Measure ℝ} [IsProbabilityMeasure μ] (T : BellTest ℝ μ)
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) (hFm : Measurable F)
    (hGm : Measurable G) (i i' : Fin T.mA) (j j' : Fin T.mB) (k : Fin T.mA) (l : Fin T.mB) :
    condP T k l {r | F (i', r) = G (j', r)} ≤ condP T k l {r | F (i, r) = G (j, r)} +
        condP T k l {r | F (i, r) = G (j', r)} + condP T k l {r | F (i', r) = G (j, r)} ∧
    condP T k l {r | F (i, r) = G (j, r)} + condP T k l {r | F (i, r) = G (j', r)} +
        condP T k l {r | F (i', r) = G (j, r)} ≤ 2 + condP T k l {r | F (i', r) = G (j', r)} := by
  have hm : 0 < μ.real {ω | T.a ω = k ∧ T.b ω = l} :=
    ENNReal.toReal_pos (T.settings_pos k l) (measure_ne_top μ _)
  have mE : MeasurableSet {ω | T.a ω = k ∧ T.b ω = l} :=
    (T.a_meas (measurableSet_singleton k)).inter (T.b_meas (measurableSet_singleton l))
  have mp1 : Measurable (fun ω => F (i, T.lam ω)) := meas_comp F hFm i T.lam T.lam_meas
  have mp2 : Measurable (fun ω => F (i', T.lam ω)) := meas_comp F hFm i' T.lam T.lam_meas
  have mq1 : Measurable (fun ω => G (j, T.lam ω)) := meas_comp G hGm j T.lam T.lam_meas
  have mq2 : Measurable (fun ω => G (j', T.lam ω)) := meas_comp G hGm j' T.lam T.lam_meas
  obtain ⟨hlo, hhi⟩ := mR_bell (μ := μ) (fun ω => F (i, T.lam ω)) (fun ω => F (i', T.lam ω))
    (fun ω => G (j, T.lam ω)) (fun ω => G (j', T.lam ω)) (fun ω => T.a ω = k ∧ T.b ω = l)
    ((measSet_eq mp1 mq2).inter mE) ((measSet_eq mp2 mq1).inter mE)
  unfold condP
  exact ineq_div _ _ _ _ _ hm hlo hhi

theorem lhv_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (T : BellTest ℝ μ)
    (hT : LocalDeterministic T) (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k : Fin T.mA) (l : Fin T.mB),
      |chsh T i i' j j'| - 2 ≤ 6 * |condP T k l s - condP T i' j' s| := by
  obtain ⟨⟨F, hFm, hF⟩, ⟨G, hGm, hG⟩⟩ := hT
  have c1 := corr_lhv T F G hF hG i j
  have c2 := corr_lhv T F G hF hG i j'
  have c3 := corr_lhv T F G hF hG i' j
  have c4 := corr_lhv T F G hF hG i' j'
  obtain ⟨blo, bhi⟩ := bell_ref T F G hFm hGm i i' j j' i' j'
  have ms : ∀ (x : Fin T.mA) (y : Fin T.mB), MeasurableSet {r : ℝ | F (x, r) = G (y, r)} :=
    fun x y => measSet_eq (meas_comp F hFm x (fun r => r) measurable_id')
      (meas_comp G hGm y (fun r => r) measurable_id')
  have hS : chsh T i i' j j' =
      (2 * condP T i j {r | F (i, r) = G (j, r)} - 1) +
      (2 * condP T i j' {r | F (i, r) = G (j', r)} - 1) +
      (2 * condP T i' j {r | F (i', r) = G (j, r)} - 1) -
      (2 * condP T i' j' {r | F (i', r) = G (j', r)} - 1) := by
    show corr T i j + corr T i j' + corr T i' j - corr T i' j' = _
    rw [c1, c2, c3, c4]
  rcases pick3 (chsh T i i' j j') (condP T i' j' {r | F (i, r) = G (j, r)})
      (condP T i' j' {r | F (i, r) = G (j', r)}) (condP T i' j' {r | F (i', r) = G (j, r)})
      (condP T i' j' {r | F (i', r) = G (j', r)}) (condP T i j {r | F (i, r) = G (j, r)})
      (condP T i j' {r | F (i, r) = G (j', r)}) (condP T i' j {r | F (i', r) = G (j, r)})
      hS blo bhi with h | h | h
  · exact ⟨{r | F (i, r) = G (j, r)}, ms i j, i, j, h⟩
  · exact ⟨{r | F (i, r) = G (j', r)}, ms i j', i, j', h⟩
  · exact ⟨{r | F (i', r) = G (j, r)}, ms i' j, i', j, h⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨hall, e, i, i', j, j', hviol⟩ := hw
  haveI := w.prob
  exact ⟨e, i, i', j, j', hviol, lhv_shift (w.test e) (hall e).1 i i' j j'⟩

theorem condP_const (e : (mkWorld (fun _ => 0)).Exp) (s : Set ℝ) (i j : Fin 2) :
    condP ((mkWorld (fun _ => 0)).test e) i j s = nu.real {r : ℝ | (0 : ℝ) ∈ s} := by
  have hm : nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} ≠ 0 := by
    rw [nuMarg]
    norm_num
  show nu.real {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = i ∧ (decR r).2.1 = j} /
      nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [const_indep, mul_div_assoc, div_self hm, mul_one]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => 0), ?_⟩
  rintro ⟨e, i, i', j, j', hviol, s, -, k, l, hle⟩
  have h1 := condP_const e s k l
  have h2 := condP_const e s i' j'
  rw [h1, h2, sub_self, abs_zero, mul_zero] at hle
  linarith
