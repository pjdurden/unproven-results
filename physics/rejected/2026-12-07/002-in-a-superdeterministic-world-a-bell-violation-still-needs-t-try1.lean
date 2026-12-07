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
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |corr (w.test e) i j + corr (w.test e) i j' + corr (w.test e) i' j -
      corr (w.test e) i' j'| ∧
    (w.test e).OA i' ≠ (w.test e).OA i ∧ (w.test e).OA i' ≠ -(w.test e).OA i ∧
    (w.test e).OB j' ≠ (w.test e).OB j ∧ (w.test e).OB j' ≠ -(w.test e).OB j

-- @@ Proof
open MeasureTheory

theorem sdProjSum {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) :
    proj O true + proj O false = 1 := by
  ext k l
  rw [Matrix.add_apply, Matrix.one_apply]
  unfold proj
  simp only [Matrix.of_apply, sgn]
  push_cast
  ring

theorem sdProjNeg {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (x : Bool) :
    proj (-O) x = proj O (!x) := by
  ext k l
  unfold proj
  cases x <;>
    simp only [Matrix.of_apply, Matrix.neg_apply, sgn, Bool.not_true, Bool.not_false] <;>
    push_cast <;> ring

theorem sdAddL {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P P' : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ P Q + bornNum ψ P' Q = bornNum ψ (P + P') Q := by
  unfold bornNum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [Matrix.add_apply]
  ring

theorem sdAddR {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q Q' : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ P Q + bornNum ψ P Q' = bornNum ψ P (Q + Q') := by
  unfold bornNum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [Matrix.add_apply]
  ring

theorem sdInnerOne {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (k : Fin m) (l : Fin n) :
    ∑ k', ∑ l', star (ψ k l) * (1 : Matrix (Fin m) (Fin m) ℂ) k k' *
      (1 : Matrix (Fin n) (Fin n) ℂ) l l' * ψ k' l' = star (ψ k l) * ψ k l := by
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      rw [Matrix.one_apply_ne (Ne.symm hl')]
      ring
    · intro h
      exact absurd (Finset.mem_univ l) h
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hk')]
    ring
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem sdBornNumOne {m n : ℕ} (ψ : Fin m → Fin n → ℂ) :
    bornNum ψ 1 1 = ∑ k, ∑ l, star (ψ k l) * ψ k l := by
  unfold bornNum
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => sdInnerOne ψ k l

theorem sdStarMulRe (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [Complex.normSq_apply, Complex.mul_re]
  first
    | (show z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im; ring)
    | (simp [Complex.star_def]; ring)
    | simp [Complex.star_def]

theorem sdFourDiv (u v w z D : ℝ) (hD : D ≠ 0) (h : u + v + (w + z) = D) :
    u / D + v / D + (w / D + z / D) = 1 := by
  have e : u / D + v / D + (w / D + z / D) = (u + v + (w + z)) / D := by ring
  rw [e, h, div_self hD]

theorem sdBornTotal {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (hψ : ψ ≠ 0)
    (O : Matrix (Fin m) (Fin m) ℂ) (O' : Matrix (Fin n) (Fin n) ℂ) :
    ∑ x : Bool, ∑ y : Bool, born ψ (proj O x) (proj O' y) = 1 := by
  have hN : bornNum ψ (proj O true) (proj O' true) + bornNum ψ (proj O true) (proj O' false) +
      (bornNum ψ (proj O false) (proj O' true) + bornNum ψ (proj O false) (proj O' false)) =
      ∑ k, ∑ l, star (ψ k l) * ψ k l := by
    rw [sdAddR, sdAddR, sdProjSum, sdAddL, sdProjSum]
    exact sdBornNumOne ψ
  have hre : (∑ k, ∑ l, star (ψ k l) * ψ k l).re = ∑ k, ∑ l, Complex.normSq (ψ k l) := by
    simp only [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => sdStarMulRe (ψ k l)
  have hD : (∑ k, ∑ l, Complex.normSq (ψ k l)) ≠ 0 := by
    intro h0
    apply hψ
    funext k l
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Finset.sum_nonneg fun l _ => Complex.normSq_nonneg (ψ k l))).1 h0 k (Finset.mem_univ k)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      Complex.normSq_nonneg (ψ k l))).1 h1 l (Finset.mem_univ l)
    show ψ k l = 0
    exact Complex.normSq_eq_zero.1 h2
  have key := congrArg Complex.re hN
  simp only [Complex.add_re] at key
  rw [hre] at key
  unfold born
  simp only [Fintype.sum_bool]
  exact sdFourDiv _ _ _ _ _ hD key

section Lemmas
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sdObsNonneg (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) :
    0 ≤ obs T i j x y := by
  unfold obs
  first
    | exact div_nonneg measureReal_nonneg measureReal_nonneg
    | exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem sdCorrBound (T : BellTest Ω μ) (hq : QuantumStatistics T) (i : Fin T.mA)
    (j : Fin T.mB) : |corr T i j| ≤ 1 := by
  have hs : ∑ x : Bool, ∑ y : Bool, obs T i j x y = 1 := by
    refine Eq.trans ?_ (sdBornTotal T.ψ T.ψ_ne (T.OA i) (T.OB j))
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hq i j x y
  have p1 := sdObsNonneg T i j true true
  have p2 := sdObsNonneg T i j true false
  have p3 := sdObsNonneg T i j false true
  have p4 := sdObsNonneg T i j false false
  simp only [Fintype.sum_bool] at hs
  unfold corr
  simp only [Fintype.sum_bool, sgn]
  rw [abs_le]
  constructor <;> linarith

theorem sdCorrEqA (T : BellTest Ω μ) (hq : QuantumStatistics T) (i i' : Fin T.mA)
    (j : Fin T.mB) (h : T.OA i' = T.OA i) : corr T i' j = corr T i j := by
  have e : ∀ x y, obs T i' j x y = obs T i j x y := fun x y => by
    rw [hq i' j x y, hq i j x y, h]
  unfold corr
  simp only [e]

theorem sdCorrNegA (T : BellTest Ω μ) (hq : QuantumStatistics T) (i i' : Fin T.mA)
    (j : Fin T.mB) (h : T.OA i' = -T.OA i) : corr T i' j = -corr T i j := by
  have e : ∀ x y, obs T i' j x y = obs T i j (!x) y := fun x y => by
    rw [hq i' j x y, hq i j (!x) y, h, sdProjNeg]
  unfold corr
  simp only [Fintype.sum_bool, e, Bool.not_true, Bool.not_false, sgn]
  ring

theorem sdCorrEqB (T : BellTest Ω μ) (hq : QuantumStatistics T) (i : Fin T.mA)
    (j j' : Fin T.mB) (h : T.OB j' = T.OB j) : corr T i j' = corr T i j := by
  have e : ∀ x y, obs T i j' x y = obs T i j x y := fun x y => by
    rw [hq i j' x y, hq i j x y, h]
  unfold corr
  simp only [e]

theorem sdCorrNegB (T : BellTest Ω μ) (hq : QuantumStatistics T) (i : Fin T.mA)
    (j j' : Fin T.mB) (h : T.OB j' = -T.OB j) : corr T i j' = -corr T i j := by
  have e : ∀ x y, obs T i j' x y = obs T i j x (!y) := fun x y => by
    rw [hq i j' x y, hq i j x (!y), h, sdProjNeg]
  unfold corr
  simp only [Fintype.sum_bool, e, Bool.not_true, Bool.not_false, sgn]
  ring

theorem sdChsh (T : BellTest Ω μ) (hq : QuantumStatistics T) (i i' : Fin T.mA)
    (j j' : Fin T.mB)
    (h : T.OA i' = T.OA i ∨ T.OA i' = -T.OA i ∨ T.OB j' = T.OB j ∨ T.OB j' = -T.OB j) :
    |corr T i j + corr T i j' + corr T i' j - corr T i' j'| ≤ 2 := by
  obtain ⟨a1, a2⟩ := abs_le.1 (sdCorrBound T hq i j)
  obtain ⟨b1, b2⟩ := abs_le.1 (sdCorrBound T hq i j')
  obtain ⟨c1, c2⟩ := abs_le.1 (sdCorrBound T hq i' j)
  obtain ⟨d1, d2⟩ := abs_le.1 (sdCorrBound T hq i' j')
  rw [abs_le]
  rcases h with h | h | h | h
  · have e1 := sdCorrEqA T hq i i' j h
    have e2 := sdCorrEqA T hq i i' j' h
    constructor <;> linarith
  · have e1 := sdCorrNegA T hq i i' j h
    have e2 := sdCorrNegA T hq i i' j' h
    constructor <;> linarith
  · have e1 := sdCorrEqB T hq i j j' h
    have e2 := sdCorrEqB T hq i' j j' h
    constructor <;> linarith
  · have e1 := sdCorrNegB T hq i j j' h
    have e2 := sdCorrNegB T hq i' j j' h
    constructor <;> linarith

end Lemmas

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨e, i, i', j, j', hv⟩ := hw.2
  have hq : QuantumStatistics (w.test e) := (hw.1 e).2.2.1
  refine ⟨e, i, i', j, j', hv, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (sdChsh (w.test e) hq i i' j j' (Or.inl h)) (not_le.2 hv)
  · intro h
    exact absurd (sdChsh (w.test e) hq i i' j j' (Or.inr (Or.inl h))) (not_le.2 hv)
  · intro h
    exact absurd (sdChsh (w.test e) hq i i' j j' (Or.inr (Or.inr (Or.inl h)))) (not_le.2 hv)
  · intro h
    exact absurd (sdChsh (w.test e) hq i i' j j' (Or.inr (Or.inr (Or.inr h)))) (not_le.2 hv)

def sdEmptyWorld : World where
  μ := nu
  prob := nu_prob
  init := fun r => r
  init_meas := measurable_id
  Exp := ∅
  test := fun _ => mkTest tag

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨sdEmptyWorld, ?_⟩
  rintro ⟨⟨n, hn⟩, _⟩
  first
    | exact hn
    | simp [sdEmptyWorld] at hn
