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

/-- Conditional probability that the initial data lie in `S`, given the setting pair. -/
def condI {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type} (init : Ω → I)
    (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (S : Set I) : ℝ :=
  μ.real {ω | init ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- In every Bell test the conditional laws of the initial data for distinct setting pairs
are mutually singular, yet each outcome is a function of the local setting and the initial
data whose deciding events have conditional probabilities blind to the distant setting. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp,
    (∀ (i : Fin (w.test e).mA) (j : Fin (w.test e).mB) (i' : Fin (w.test e).mA)
        (j' : Fin (w.test e).mB), (i, j) ≠ (i', j') →
      ∃ S : Set ℝ, MeasurableSet S ∧ condI w.init (w.test e) i j S = 1 ∧
        condI w.init (w.test e) i' j' S = 0) ∧
    ∃ (FA : Fin (w.test e).mA × ℝ → Bool) (FB : Fin (w.test e).mB × ℝ → Bool),
      (∀ᵐ ω ∂w.μ, (w.test e).A ω = FA ((w.test e).a ω, w.init ω)) ∧
      (∀ᵐ ω ∂w.μ, (w.test e).B ω = FB ((w.test e).b ω, w.init ω)) ∧
      (∀ (i : Fin (w.test e).mA) (j j' : Fin (w.test e).mB) (x : Bool),
        condI w.init (w.test e) i j {ι | FA (i, ι) = x} =
          condI w.init (w.test e) i j' {ι | FA (i, ι) = x}) ∧
      (∀ (i i' : Fin (w.test e).mA) (j : Fin (w.test e).mB) (y : Bool),
        condI w.init (w.test e) i j {ι | FB (j, ι) = y} =
          condI w.init (w.test e) i' j {ι | FB (j, ι) = y})

-- @@ Proof
open MeasureTheory

theorem real_congr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set Ω}
    (h : ∀ᵐ ω ∂μ, (ω ∈ s ↔ ω ∈ t)) : μ.real s = μ.real t := by
  have h' : μ s = μ t := measure_congr (Filter.eventuallyEq_set.mpr h)
  show (μ s).toReal = (μ t).toReal
  rw [h']

theorem real_null {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∉ s) : μ.real s = 0 := by
  have e : μ.real s = μ.real (∅ : Set Ω) :=
    real_congr (h.mono fun ω hω => ⟨fun h1 => absurd h1 hω, fun h1 => by simp at h1⟩)
  rw [e]
  simp

theorem proj_add {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) :
    proj O true + proj O false = 1 := by
  ext k l
  simp only [proj, sgn, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
    Complex.ofReal_one, Complex.ofReal_neg]
  split_ifs <;> ring

theorem bornNum_addQ {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q Q' : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ P (Q + Q') = bornNum ψ P Q + bornNum ψ P Q' := by
  simp only [bornNum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem bornNum_addP {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P P' : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ (P + P') Q = bornNum ψ P Q + bornNum ψ P' Q := by
  simp only [bornNum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem born_sumQ {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    born ψ P (proj Q true) + born ψ P (proj Q false) = born ψ P 1 := by
  rw [← proj_add Q]
  unfold born
  rw [bornNum_addQ, Complex.add_re, add_div]

theorem born_sumP {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    born ψ (proj P true) Q + born ψ (proj P false) Q = born ψ 1 Q := by
  rw [← proj_add P]
  unfold born
  rw [bornNum_addP, Complex.add_re, add_div]

theorem splitB {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (x : Bool) :
    μ.real {ω | T.A ω = x ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | T.A ω = x ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j} +
        μ.real {ω | T.A ω = x ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j} := by
  have mS : MeasurableSet {ω | T.A ω = x ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j} :=
    (T.A_meas (measurableSet_singleton x)).inter
      ((T.B_meas (measurableSet_singleton false)).inter
        ((T.a_meas (measurableSet_singleton i)).inter (T.b_meas (measurableSet_singleton j))))
  have hd : Disjoint {ω | T.A ω = x ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j}
      {ω | T.A ω = x ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j} := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    have h1' : T.B ω = true :=
      (show T.A ω = x ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j from h1).2.1
    have h2' : T.B ω = false :=
      (show T.A ω = x ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j from h2).2.1
    exact absurd (h1'.symm.trans h2') (by decide)
  have hs : {ω | T.A ω = x ∧ T.a ω = i ∧ T.b ω = j} =
      {ω | T.A ω = x ∧ T.B ω = true ∧ T.a ω = i ∧ T.b ω = j} ∪
        {ω | T.A ω = x ∧ T.B ω = false ∧ T.a ω = i ∧ T.b ω = j} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
    rcases Bool.eq_false_or_eq_true (T.B ω) with h | h <;> simp [h]
  have hu := measure_union hd mS (μ := μ)
  show (μ _).toReal = (μ _).toReal + (μ _).toReal
  rw [hs, hu, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem splitA {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (y : Bool) :
    μ.real {ω | T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | T.A ω = true ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} +
        μ.real {ω | T.A ω = false ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} := by
  have mS : MeasurableSet {ω | T.A ω = false ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} :=
    (T.A_meas (measurableSet_singleton false)).inter
      ((T.B_meas (measurableSet_singleton y)).inter
        ((T.a_meas (measurableSet_singleton i)).inter (T.b_meas (measurableSet_singleton j))))
  have hd : Disjoint {ω | T.A ω = true ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j}
      {ω | T.A ω = false ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    have h1' : T.A ω = true :=
      (show T.A ω = true ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j from h1).1
    have h2' : T.A ω = false :=
      (show T.A ω = false ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j from h2).1
    exact absurd (h1'.symm.trans h2') (by decide)
  have hs : {ω | T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} =
      {ω | T.A ω = true ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} ∪
        {ω | T.A ω = false ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
    rcases Bool.eq_false_or_eq_true (T.A ω) with h | h <;> simp [h]
  have hu := measure_union hd mS (μ := μ)
  show (μ _).toReal = (μ _).toReal + (μ _).toReal
  rw [hs, hu, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem margA {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (hq : QuantumStatistics T) (i : Fin T.mA) (j : Fin T.mB) (x : Bool) :
    μ.real {ω | T.A ω = x ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j} =
      born T.ψ (proj (T.OA i) x) 1 := by
  have h1 := hq i j x true
  have h2 := hq i j x false
  unfold obs at h1 h2
  rw [splitB, add_div, h1, h2, born_sumQ]

theorem margB {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (hq : QuantumStatistics T) (i : Fin T.mA) (j : Fin T.mB) (y : Bool) :
    μ.real {ω | T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j} =
      born T.ψ 1 (proj (T.OB j) y) := by
  have h1 := hq i j true y
  have h2 := hq i j false y
  unfold obs at h1 h2
  rw [splitA, add_div, h1, h2, born_sumP]

theorem condI_A {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type} {init : Ω → I}
    {T : BellTest Ω μ} {F : Fin T.mA × I → Bool}
    (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, init ω)) (i : Fin T.mA) (j : Fin T.mB) (x : Bool) :
    condI init T i j {ι | F (i, ι) = x} =
      μ.real {ω | T.A ω = x ∧ T.a ω = i ∧ T.b ω = j} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
  unfold condI
  congr 1
  apply real_congr
  filter_upwards [hF] with ω hω
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [hω, h2]
    exact h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [← h2, ← hω]
    exact h1

theorem condI_B {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type} {init : Ω → I}
    {T : BellTest Ω μ} {G : Fin T.mB × I → Bool}
    (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, init ω)) (i : Fin T.mA) (j : Fin T.mB) (y : Bool) :
    condI init T i j {ι | G (j, ι) = y} =
      μ.real {ω | T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
  unfold condI
  congr 1
  apply real_congr
  filter_upwards [hG] with ω hω
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [hω, h3]
    exact h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [← h3, ← hω]
    exact h1

theorem condI_sing {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {I : Type} {init : Ω → I} {T : BellTest Ω μ} {sf : I → Fin T.mA × Fin T.mB}
    (hs : ∀ᵐ ω ∂μ, (T.a ω, T.b ω) = sf (init ω))
    (i : Fin T.mA) (j : Fin T.mB) (i' : Fin T.mA) (j' : Fin T.mB)
    (hne : (i, j) ≠ (i', j')) :
    condI init T i j (sf ⁻¹' {(i, j)}) = 1 ∧ condI init T i' j' (sf ⁻¹' {(i, j)}) = 0 := by
  constructor
  · unfold condI
    have e1 : μ.real {ω | init ω ∈ sf ⁻¹' {(i, j)} ∧ T.a ω = i ∧ T.b ω = j} =
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
      apply real_congr
      filter_upwards [hs] with ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1, h2⟩
        rw [← hω, h1, h2]
    rw [e1]
    exact div_self (ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top _ _)).ne'
  · unfold condI
    have e2 : μ.real {ω | init ω ∈ sf ⁻¹' {(i, j)} ∧ T.a ω = i' ∧ T.b ω = j'} = 0 := by
      apply real_null
      filter_upwards [hs] with ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rintro ⟨h1, h2, h3⟩
      apply hne
      rw [← h1, ← hω, h2, h3]
    rw [e2, zero_div]

theorem nosigA {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : BellTest Ω μ} (hq : QuantumStatistics T) {I : Type} {init : Ω → I}
    {F : Fin T.mA × I → Bool} (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, init ω)) :
    ∀ (i : Fin T.mA) (j j' : Fin T.mB) (x : Bool),
      condI init T i j {ι | F (i, ι) = x} = condI init T i j' {ι | F (i, ι) = x} := by
  intro i j j' x
  rw [condI_A hF, condI_A hF, margA T hq, margA T hq]

theorem nosigB {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : BellTest Ω μ} (hq : QuantumStatistics T) {I : Type} {init : Ω → I}
    {G : Fin T.mB × I → Bool} (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, init ω)) :
    ∀ (i i' : Fin T.mA) (j : Fin T.mB) (y : Bool),
      condI init T i j {ι | G (j, ι) = y} = condI init T i' j {ι | G (j, ι) = y} := by
  intro i i' j y
  rw [condI_B hG, condI_B hG, margB T hq, margB T hq]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw e
  have := w.prob
  obtain ⟨⟨⟨F, -, hF⟩, ⟨G, -, hG⟩⟩, ⟨⟨sf, hsm, hs⟩, ⟨hfun, -, hh⟩⟩, hq, -⟩ := hw.1 e
  have hA : ∀ᵐ ω ∂w.μ, (w.test e).A ω =
      (fun p : Fin (w.test e).mA × ℝ => F (p.1, hfun p.2)) ((w.test e).a ω, w.init ω) := by
    filter_upwards [hF, hh] with ω h1 h2
    exact h1.trans (congrArg (fun t => F ((w.test e).a ω, t)) h2)
  have hB : ∀ᵐ ω ∂w.μ, (w.test e).B ω =
      (fun p : Fin (w.test e).mB × ℝ => G (p.1, hfun p.2)) ((w.test e).b ω, w.init ω) := by
    filter_upwards [hG, hh] with ω h1 h2
    exact h1.trans (congrArg (fun t => G ((w.test e).b ω, t)) h2)
  exact ⟨fun i j i' j' hne =>
      ⟨sf ⁻¹' {(i, j)}, hsm (measurableSet_singleton (i, j)), condI_sing hs i j i' j' hne⟩,
    fun p => F (p.1, hfun p.2), fun p => G (p.1, hfun p.2), hA, hB,
    nosigA hq hA, nosigB hq hB⟩

/-! A world in which Alice's outcome reports Bob's setting. -/

def sigTest : BellTest ℝ nu :=
  { mkTest tag with
    A := fun r => decide ((decR r).2.1 = 0)
    A_meas := (Measurable.of_discrete : Measurable (fun ω : Om => decide (ω.2.1 = 0))).comp
      dec_meas }

def sigWorld : World where
  μ := nu
  prob := nu_prob
  init := fun r => r
  init_meas := measurable_id
  Exp := Set.univ
  test := fun _ => sigTest

theorem cntS0 : N (fun ω : Om => decide (ω.2.1 = 0) = true ∧ ω.1 = 0 ∧ ω.2.1 = 0) = 20 := by
  decide +kernel

theorem cntS1 : N (fun ω : Om => decide (ω.2.1 = 0) = true ∧ ω.1 = 0 ∧ ω.2.1 = 1) = 0 := by
  decide +kernel

theorem sig0 : nu.real {r : ℝ | decide ((decR r).2.1 = 0) = true ∧ (decR r).1 = 0 ∧
    (decR r).2.1 = 0} = 20 / 80 :=
  (nuR (fun ω : Om => decide (ω.2.1 = 0) = true ∧ ω.1 = 0 ∧ ω.2.1 = 0)).trans
    ((muR (fun ω : Om => decide (ω.2.1 = 0) = true ∧ ω.1 = 0 ∧ ω.2.1 = 0)).trans
      (by rw [cntS0]; norm_num))

theorem sig1 : nu.real {r : ℝ | decide ((decR r).2.1 = 0) = true ∧ (decR r).1 = 0 ∧
    (decR r).2.1 = 1} = 0 / 80 :=
  (nuR (fun ω : Om => decide (ω.2.1 = 0) = true ∧ ω.1 = 0 ∧ ω.2.1 = 1)).trans
    ((muR (fun ω : Om => decide (ω.2.1 = 0) = true ∧ ω.1 = 0 ∧ ω.2.1 = 1)).trans
      (by rw [cntS1]; norm_num))

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨sigWorld, fun h => ?_⟩
  obtain ⟨_, Fi, Gi, hF, hG, hA, hB⟩ := h e0
  have k := hA (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) true
  have k' : nu.real {r : ℝ | decide ((decR r).2.1 = 0) = true ∧ (decR r).1 = 0 ∧
        (decR r).2.1 = 0} / nu.real {r : ℝ | (decR r).1 = 0 ∧ (decR r).2.1 = 0} =
      nu.real {r : ℝ | decide ((decR r).2.1 = 0) = true ∧ (decR r).1 = 0 ∧
        (decR r).2.1 = 1} / nu.real {r : ℝ | (decR r).1 = 0 ∧ (decR r).2.1 = 1} :=
    (condI_A hF _ _ _).symm.trans (k.trans (condI_A hF _ _ _))
  rw [sig0, sig1, nuMarg, nuMarg] at k'
  norm_num at k'
