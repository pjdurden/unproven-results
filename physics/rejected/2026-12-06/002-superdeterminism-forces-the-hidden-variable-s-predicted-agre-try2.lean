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

/-- CHSH combination of the actual correlations. -/
def chsh (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Probability that the hidden variable predicts agreeing outcomes at settings `(i, j)`. -/
def agree (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω)}

/-- The same probability, conditioned on the settings `(i, j)` being chosen. -/
def agreeGiven (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} /
    μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Setting-induced shift of the predicted agreement probability. -/
def shift (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  agreeGiven T F G i j - agree T F G i j

end ResultDefs

def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (F : Fin (w.test e).mA × ℝ → Bool) (G : Fin (w.test e).mB × ℝ → Bool),
    Measurable F ∧ Measurable G ∧
    (∀ᵐ ω ∂w.μ, (w.test e).A ω = F ((w.test e).a ω, (w.test e).lam ω)) ∧
    (∀ᵐ ω ∂w.μ, (w.test e).B ω = G ((w.test e).b ω, (w.test e).lam ω)) ∧
    ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
      2 < |chsh (w.test e) i i' j j'| ∧
      (|chsh (w.test e) i i' j j'| - 2) / 2 ≤
        |shift (w.test e) F G i j| + |shift (w.test e) F G i j'| +
          |shift (w.test e) F G i' j| + |shift (w.test e) F G i' j'|

-- @@ Proof
open MeasureTheory

section Aux
variable {Ω : Type} [MeasurableSpace Ω]

theorem wr_union (μ : Measure Ω) [IsFiniteMeasure μ] {s t : Set Ω}
    (hd : Disjoint s t) (ht : MeasurableSet t) :
    μ.real (s ∪ t) = μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal = (μ s).toReal + (μ t).toReal
  rw [measure_union hd ht, ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]

theorem wr_compl (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) : μ.real sᶜ = 1 - μ.real s := by
  have h1 : μ.real (s ∪ sᶜ) = μ.real s + μ.real sᶜ :=
    wr_union μ (Set.disjoint_left.mpr fun _ x1 x2 => x2 x1) hs.compl
  have h2 : μ.real (s ∪ sᶜ) = 1 := by
    rw [Set.union_compl_self]
    show (μ Set.univ).toReal = 1
    rw [measure_univ]
    simp
  linarith

theorem wr_le3 (μ : Measure Ω) [IsFiniteMeasure μ] {s t u v : Set Ω}
    (h : s ⊆ t ∪ u ∪ v) : μ.real s ≤ μ.real t + μ.real u + μ.real v := by
  have h1 : μ s ≤ μ t + μ u + μ v :=
    (measure_mono h).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  have htu : μ t + μ u ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ t, measure_ne_top μ u⟩
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htu, measure_ne_top μ v⟩) h1
  rw [ENNReal.toReal_add htu (measure_ne_top μ v),
    ENNReal.toReal_add (measure_ne_top μ t) (measure_ne_top μ u)] at h2
  exact h2

end Aux

theorem alg {tt tf ft ff ag m : ℝ} (hm : m ≠ 0) (u1 : ag = tt + ff)
    (u2 : m = tf + ft + ag) :
    tt / m - tf / m - ft / m + ff / m = 2 * (ag / m) - 1 := by
  have hd : m / m = 1 := div_self hm
  linear_combination (-1 / m) * u1 + (1 / m) * u2 - hd

theorem alg2 (g1 g2 g3 g4 p1 p2 p3 p4 : ℝ) (b1 : 0 ≤ p1 + p2 + p3 - p4)
    (b2 : p1 + p2 + p3 - p4 ≤ 2) :
    (|(2 * g1 - 1) + (2 * g2 - 1) + (2 * g3 - 1) - (2 * g4 - 1)| - 2) / 2 ≤
      |g1 - p1| + |g2 - p2| + |g3 - p3| + |g4 - p4| := by
  have h1 := le_abs_self (g1 - p1)
  have h2 := le_abs_self (g2 - p2)
  have h3 := le_abs_self (g3 - p3)
  have h4 := le_abs_self (g4 - p4)
  have h1' := neg_abs_le (g1 - p1)
  have h2' := neg_abs_le (g2 - p2)
  have h3' := neg_abs_le (g3 - p3)
  have h4' := neg_abs_le (g4 - p4)
  have k : |(2 * g1 - 1) + (2 * g2 - 1) + (2 * g3 - 1) - (2 * g4 - 1)| ≤
      2 + 2 * (|g1 - p1| + |g2 - p2| + |g3 - p3| + |g4 - p4|) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

section Main
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem wmset (T : BellTest Ω μ) {F : Fin T.mA × ℝ → Bool} {G : Fin T.mB × ℝ → Bool}
    (hF : Measurable F) (hG : Measurable G) (i : Fin T.mA) (j : Fin T.mB)
    (Q : Bool × Bool × Fin T.mA × Fin T.mB → Prop) :
    MeasurableSet {ω | Q (F (i, T.lam ω), G (j, T.lam ω), T.a ω, T.b ω)} := by
  have h1 := T.lam_meas
  have h2 := T.a_meas
  have h3 := T.b_meas
  have hg : Measurable (fun ω => (F (i, T.lam ω), G (j, T.lam ω), T.a ω, T.b ω)) := by
    fun_prop
  exact hg (MeasurableSet.of_discrete :
    MeasurableSet {q : Bool × Bool × Fin T.mA × Fin T.mB | Q q})

theorem corr_expand (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = obs T i j true true - obs T i j true false - obs T i j false true
      + obs T i j false false := by
  simp only [corr, Fintype.sum_bool, sgn]
  ring

theorem obs_rep (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) :
    obs T i j x y =
      μ.real {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ T.a ω = i ∧ T.b ω = j} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
  have hst : {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} =ᵐ[μ]
      {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ T.a ω = i ∧ T.b ω = j} := by
    filter_upwards [hA, hB] with ω h1 h2
    try apply propext
    change (T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j) ↔
      (F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ T.a ω = i ∧ T.b ω = j)
    rw [h1, h2]
    constructor
    · rintro ⟨h3, h4, h5, h6⟩
      rw [h5] at h3
      rw [h6] at h4
      exact ⟨h3, h4, h5, h6⟩
    · rintro ⟨h3, h4, h5, h6⟩
      refine ⟨?_, ?_, h5, h6⟩
      · rw [h5]; exact h3
      · rw [h6]; exact h4
  have hm : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ T.a ω = i ∧ T.b ω = j} :=
    congrArg ENNReal.toReal (measure_congr hst)
  show μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} /
      μ.real {ω | T.a ω = i ∧ T.b ω = j} = _
  rw [hm]

theorem corr_rep [IsProbabilityMeasure μ] (T : BellTest Ω μ)
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = 2 * agreeGiven T F G i j - 1 := by
  have mff : MeasurableSet
      {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} :=
    wmset T hF hG i j (fun q => q.1 = false ∧ q.2.1 = false ∧ q.2.2.1 = i ∧ q.2.2.2 = j)
  have mft : MeasurableSet
      {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} :=
    wmset T hF hG i j (fun q => q.1 = false ∧ q.2.1 = true ∧ q.2.2.1 = i ∧ q.2.2.2 = j)
  have mAg : MeasurableSet
      {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} :=
    wmset T hF hG i j (fun q => q.1 = q.2.1 ∧ q.2.2.1 = i ∧ q.2.2.2 = j)
  have e1 : {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} =
      {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} ∪
      {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} := by
    ext ω
    simp only [Set.mem_union, Set.mem_setOf_eq]
    generalize F (i, T.lam ω) = u
    generalize G (j, T.lam ω) = v
    cases u <;> cases v <;> simp
  have d1 : Disjoint
      {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j}
      {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    simp only [Set.mem_setOf_eq] at h1 h2
    revert h1 h2
    generalize F (i, T.lam ω) = u
    generalize G (j, T.lam ω) = v
    cases u <;> cases v <;> simp
  have e2 : {ω | T.a ω = i ∧ T.b ω = j} =
      ({ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} ∪
      {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j}) ∪
      {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} := by
    ext ω
    simp only [Set.mem_union, Set.mem_setOf_eq]
    generalize F (i, T.lam ω) = u
    generalize G (j, T.lam ω) = v
    cases u <;> cases v <;> simp
  have d2 : Disjoint
      {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j}
      {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    simp only [Set.mem_setOf_eq] at h1 h2
    revert h1 h2
    generalize F (i, T.lam ω) = u
    generalize G (j, T.lam ω) = v
    cases u <;> cases v <;> simp
  have d3 : Disjoint
      ({ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} ∪
      {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j})
      {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    simp only [Set.mem_union, Set.mem_setOf_eq] at h1 h2
    revert h1 h2
    generalize F (i, T.lam ω) = u
    generalize G (j, T.lam ω) = v
    cases u <;> cases v <;> simp
  have u1 : μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} +
      μ.real {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧
        T.b ω = j} := by
    rw [e1]
    exact wr_union μ d1 mff
  have u2 : μ.real {ω | T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} +
      μ.real {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} +
      μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} := by
    rw [e2, wr_union μ d3 mAg, wr_union μ d2 mft]
  have hS : μ.real {ω | T.a ω = i ∧ T.b ω = j} ≠ 0 := by
    intro h0
    have h0' : (μ {ω | T.a ω = i ∧ T.b ω = j}).toReal = 0 := h0
    rw [ENNReal.toReal_eq_zero_iff] at h0'
    rcases h0' with h | h
    · exact T.settings_pos i j h
    · exact measure_ne_top μ _ h
  rw [corr_expand, obs_rep T F G hA hB, obs_rep T F G hA hB, obs_rep T F G hA hB,
    obs_rep T F G hA hB]
  unfold agreeGiven
  exact alg hS u1 u2

theorem bell_agree [IsProbabilityMeasure μ] (T : BellTest Ω μ)
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G)
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    0 ≤ agree T F G i j + agree T F G i j' + agree T F G i' j - agree T F G i' j' ∧
    agree T F G i j + agree T F G i j' + agree T F G i' j - agree T F G i' j' ≤ 2 := by
  have m1 : MeasurableSet {ω | F (i, T.lam ω) = G (j, T.lam ω)} :=
    wmset T hF hG i j (fun q => q.1 = q.2.1)
  have m2 : MeasurableSet {ω | F (i, T.lam ω) = G (j', T.lam ω)} :=
    wmset T hF hG i j' (fun q => q.1 = q.2.1)
  have m3 : MeasurableSet {ω | F (i', T.lam ω) = G (j, T.lam ω)} :=
    wmset T hF hG i' j (fun q => q.1 = q.2.1)
  have m4 : MeasurableSet {ω | F (i', T.lam ω) = G (j', T.lam ω)} :=
    wmset T hF hG i' j' (fun q => q.1 = q.2.1)
  have s1 : {ω | F (i', T.lam ω) = G (j', T.lam ω)} ⊆
      {ω | F (i, T.lam ω) = G (j, T.lam ω)} ∪ {ω | F (i, T.lam ω) = G (j', T.lam ω)} ∪
      {ω | F (i', T.lam ω) = G (j, T.lam ω)} := by
    intro ω h
    simp only [Set.mem_union, Set.mem_setOf_eq] at h ⊢
    revert h
    generalize F (i, T.lam ω) = x
    generalize F (i', T.lam ω) = x'
    generalize G (j, T.lam ω) = y
    generalize G (j', T.lam ω) = y'
    cases x <;> cases x' <;> cases y <;> cases y' <;> decide
  have s2 : {ω | F (i', T.lam ω) = G (j', T.lam ω)}ᶜ ⊆
      {ω | F (i, T.lam ω) = G (j, T.lam ω)}ᶜ ∪ {ω | F (i, T.lam ω) = G (j', T.lam ω)}ᶜ ∪
      {ω | F (i', T.lam ω) = G (j, T.lam ω)}ᶜ := by
    intro ω h
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_setOf_eq] at h ⊢
    revert h
    generalize F (i, T.lam ω) = x
    generalize F (i', T.lam ω) = x'
    generalize G (j, T.lam ω) = y
    generalize G (j', T.lam ω) = y'
    cases x <;> cases x' <;> cases y <;> cases y' <;> decide
  have l1 := wr_le3 μ s1
  have l2 := wr_le3 μ s2
  rw [wr_compl μ m4, wr_compl μ m1, wr_compl μ m2, wr_compl μ m3] at l2
  unfold agree
  constructor <;> linarith

theorem chsh_bound [IsProbabilityMeasure μ] (T : BellTest Ω μ)
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    (|chsh T i i' j j'| - 2) / 2 ≤
      |shift T F G i j| + |shift T F G i j'| + |shift T F G i' j| + |shift T F G i' j'| := by
  have c1 := corr_rep T F G hF hG hA hB i j
  have c2 := corr_rep T F G hF hG hA hB i j'
  have c3 := corr_rep T F G hF hG hA hB i' j
  have c4 := corr_rep T F G hF hG hA hB i' j'
  obtain ⟨b1, b2⟩ := bell_agree T F G hF hG i i' j j'
  unfold shift chsh
  rw [c1, c2, c3, c4]
  exact alg2 _ _ _ _ _ _ _ _ b1 b2

end Main

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have := w.prob
  obtain ⟨e, i, i', j, j', hv⟩ := hw.2
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := (hw.1 e).1
  exact ⟨e, F, G, hF, hG, hA, hB, i, i', j, j', hv,
    chsh_bound (w.test e) F G hF hG hA hB i i' j j'⟩

theorem empty_elim (e : (∅ : Set ℕ)) : False := by
  rcases e with ⟨n, hn⟩
  first
    | exact hn
    | exact absurd hn (Set.notMem_empty n)
    | exact absurd hn (Set.not_mem_empty n)
    | simp at hn

def wEmpty : World where
  μ := nu
  prob := nu_prob
  init := fun r => r
  init_meas := measurable_id
  Exp := ∅
  test := fun e => (empty_elim e).elim

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wEmpty, ?_⟩
  rintro ⟨e, -⟩
  exact empty_elim e
