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

/-- Conditional probability that the hidden variable lies in `s`, given the settings `(i, j)`. -/
def condHV {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def CHSH {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- In every Bell test, a CHSH value `S` forces some event about the hidden variable to change
its conditional probability by at least `(|S| - 2)/6` between the setting pair `(i, j)` and one
of the other setting pairs built from `i, i', j, j'`. -/
def Result (w : World) : Prop :=
  ∀ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧
      ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB), (k = i ∨ k = i') ∧ (l = j ∨ l = j') ∧
        (|CHSH (w.test e) i i' j j'| - 2) / 6 ≤
          |condHV (w.test e) s k l - condHV (w.test e) s i j|

-- @@ Proof
open MeasureTheory

theorem splitR {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (E X : Set Ω) (hX : MeasurableSet X) :
    μ.real (E ∩ X) + μ.real (E \ X) = μ.real E := by
  first
    | exact measureReal_inter_add_sdiff E hX
    | exact measureReal_inter_add_diff E hX
    | exact measureReal_inter_add_diff hX
    | (show (μ (E ∩ X)).toReal + (μ (E \ X)).toReal = (μ E).toReal
       rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
         measure_inter_add_diff E hX])

theorem uLe {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (s t : Set Ω) : μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  first
    | exact measureReal_union_le s t
    | exact measureReal_union_le
    | (show (μ (s ∪ t)).toReal ≤ (μ s).toReal + (μ t).toReal
       rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
       exact ENNReal.toReal_mono
         (ENNReal.add_ne_top.2 ⟨measure_ne_top μ s, measure_ne_top μ t⟩) (measure_union_le s t))

theorem mLe {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (h : s ⊆ t) : μ.real s ≤ μ.real t := by
  first
    | exact measureReal_mono h
    | exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono h)

theorem rEq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → Prop}
    (h : ∀ ω, (p ω ↔ q ω)) : μ.real {ω | p ω} = μ.real {ω | q ω} := by
  have e : {ω | p ω} = {ω | q ω} := Set.ext h
  rw [e]

theorem rZero {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → Prop}
    (h : ∀ ω, ¬ p ω) : μ.real {ω | p ω} = 0 := by
  have e : {ω | p ω} = (∅ : Set Ω) :=
    Set.ext fun ω => ⟨fun hω => h ω hω, fun hω => False.elim hω⟩
  rw [e]
  simp

theorem aeEq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → Prop}
    (h : ∀ᵐ ω ∂μ, (p ω ↔ q ω)) : μ.real {ω | p ω} = μ.real {ω | q ω} := by
  have H : {ω | p ω} =ᵐ[μ] {ω | q ω} := by
    first
      | exact Filter.eventuallyEqSet_iff.2 h
      | exact Filter.eventuallyEq_set.2 h
      | exact h.mono fun ω hω => propext hω
  first
    | exact measureReal_congr H
    | exact congrArg ENNReal.toReal (measure_congr H)

theorem mSec {X : Type} [MeasurableSpace X] (F : X × ℝ → Bool) (hF : Measurable F) (x : X) :
    Measurable (fun r : ℝ => F (x, r)) := by
  first
    | fun_prop
    | exact hF.comp (measurable_const.prodMk measurable_id)
    | exact hF.comp (measurable_const.prod_mk measurable_id)

theorem mset_eq {f g : ℝ → Bool} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {r | f r = g r} := by
  have h : {r | f r = g r} =
      (f ⁻¹' {true} ∩ g ⁻¹' {true}) ∪ (f ⁻¹' {false} ∩ g ⁻¹' {false}) := by
    ext r
    show f r = g r ↔ (f r = true ∧ g r = true) ∨ (f r = false ∧ g r = false)
    cases h1 : f r <;> cases h2 : g r <;> simp
  rw [h]
  exact ((hf (measurableSet_singleton true)).inter (hg (measurableSet_singleton true))).union
    ((hf (measurableSet_singleton false)).inter (hg (measurableSet_singleton false)))

theorem part4 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (U V : Ω → Bool) (hU : Measurable U) (hV : Measurable V) (R : Ω → Prop) :
    μ.real {ω | R ω} =
      μ.real {ω | U ω = true ∧ V ω = true ∧ R ω} +
      μ.real {ω | U ω = true ∧ V ω = false ∧ R ω} +
      μ.real {ω | U ω = false ∧ V ω = true ∧ R ω} +
      μ.real {ω | U ω = false ∧ V ω = false ∧ R ω} := by
  have mU : MeasurableSet (U ⁻¹' {true}) := hU (measurableSet_singleton true)
  have mV : MeasurableSet (V ⁻¹' {true}) := hV (measurableSet_singleton true)
  have s1 := splitR (μ := μ) {ω | R ω} (U ⁻¹' {true}) mU
  have s2 := splitR (μ := μ) ({ω | R ω} ∩ U ⁻¹' {true}) (V ⁻¹' {true}) mV
  have s3 := splitR (μ := μ) ({ω | R ω} \ U ⁻¹' {true}) (V ⁻¹' {true}) mV
  have e1 : μ.real (({ω | R ω} ∩ U ⁻¹' {true}) ∩ V ⁻¹' {true}) =
      μ.real {ω | U ω = true ∧ V ω = true ∧ R ω} := by
    congr 1
    ext ω
    show (R ω ∧ U ω = true) ∧ V ω = true ↔ U ω = true ∧ V ω = true ∧ R ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  have e2 : μ.real (({ω | R ω} ∩ U ⁻¹' {true}) \ V ⁻¹' {true}) =
      μ.real {ω | U ω = true ∧ V ω = false ∧ R ω} := by
    congr 1
    ext ω
    show (R ω ∧ U ω = true) ∧ ¬ V ω = true ↔ U ω = true ∧ V ω = false ∧ R ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  have e3 : μ.real (({ω | R ω} \ U ⁻¹' {true}) ∩ V ⁻¹' {true}) =
      μ.real {ω | U ω = false ∧ V ω = true ∧ R ω} := by
    congr 1
    ext ω
    show (R ω ∧ ¬ U ω = true) ∧ V ω = true ↔ U ω = false ∧ V ω = true ∧ R ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  have e4 : μ.real (({ω | R ω} \ U ⁻¹' {true}) \ V ⁻¹' {true}) =
      μ.real {ω | U ω = false ∧ V ω = false ∧ R ω} := by
    congr 1
    ext ω
    show (R ω ∧ ¬ U ω = true) ∧ ¬ V ω = true ↔ U ω = false ∧ V ω = false ∧ R ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  linarith

theorem eq2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (U V : Ω → Bool) (hU : Measurable U) (hV : Measurable V) (R : Ω → Prop) :
    μ.real {ω | U ω = V ω ∧ R ω} =
      μ.real {ω | U ω = true ∧ V ω = true ∧ R ω} +
      μ.real {ω | U ω = false ∧ V ω = false ∧ R ω} := by
  have h : μ.real {ω | U ω = V ω ∧ R ω} =
      μ.real {ω | U ω = true ∧ V ω = true ∧ (U ω = V ω ∧ R ω)} +
      μ.real {ω | U ω = true ∧ V ω = false ∧ (U ω = V ω ∧ R ω)} +
      μ.real {ω | U ω = false ∧ V ω = true ∧ (U ω = V ω ∧ R ω)} +
      μ.real {ω | U ω = false ∧ V ω = false ∧ (U ω = V ω ∧ R ω)} :=
    part4 U V hU hV (fun ω => U ω = V ω ∧ R ω)
  have h1 : μ.real {ω | U ω = true ∧ V ω = true ∧ (U ω = V ω ∧ R ω)} =
      μ.real {ω | U ω = true ∧ V ω = true ∧ R ω} := by
    apply rEq
    intro ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  have h2 : μ.real {ω | U ω = true ∧ V ω = false ∧ (U ω = V ω ∧ R ω)} = 0 := by
    apply rZero
    intro ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  have h3 : μ.real {ω | U ω = false ∧ V ω = true ∧ (U ω = V ω ∧ R ω)} = 0 := by
    apply rZero
    intro ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  have h4 : μ.real {ω | U ω = false ∧ V ω = false ∧ (U ω = V ω ∧ R ω)} =
      μ.real {ω | U ω = false ∧ V ω = false ∧ R ω} := by
    apply rEq
    intro ω
    cases h1 : U ω <;> cases h2 : V ω <;> simp
  linarith

theorem chshSets {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (P : Ω → Prop) (S1 S2 S3 S4 : Set ℝ)
    (h2 : MeasurableSet S2) (h3 : MeasurableSet S3)
    (hsub : ∀ r, r ∈ S1 → r ∈ S2 → r ∈ S3 → r ∈ S4)
    (hsup : ∀ r, r ∈ S4 → r ∈ S1 ∨ r ∈ S2 ∨ r ∈ S3) :
    0 ≤ μ.real {ω | g ω ∈ S1 ∧ P ω} + μ.real {ω | g ω ∈ S2 ∧ P ω} +
        μ.real {ω | g ω ∈ S3 ∧ P ω} - μ.real {ω | g ω ∈ S4 ∧ P ω} ∧
      μ.real {ω | g ω ∈ S1 ∧ P ω} + μ.real {ω | g ω ∈ S2 ∧ P ω} +
        μ.real {ω | g ω ∈ S3 ∧ P ω} - μ.real {ω | g ω ∈ S4 ∧ P ω} ≤
          2 * μ.real {ω | P ω} := by
  constructor
  · have hA : {ω | g ω ∈ S4 ∧ P ω} ⊆
        ({ω | g ω ∈ S1 ∧ P ω} ∪ {ω | g ω ∈ S2 ∧ P ω}) ∪ {ω | g ω ∈ S3 ∧ P ω} := by
      rintro ω ⟨h4, hp⟩
      rcases hsup _ h4 with h | h | h
      · exact Or.inl (Or.inl ⟨h, hp⟩)
      · exact Or.inl (Or.inr ⟨h, hp⟩)
      · exact Or.inr ⟨h, hp⟩
    have k1 := mLe (μ := μ) hA
    have k2 := uLe (μ := μ) ({ω | g ω ∈ S1 ∧ P ω} ∪ {ω | g ω ∈ S2 ∧ P ω})
      {ω | g ω ∈ S3 ∧ P ω}
    have k3 := uLe (μ := μ) {ω | g ω ∈ S1 ∧ P ω} {ω | g ω ∈ S2 ∧ P ω}
    linarith
  · have hB : {ω | g ω ∈ S1 ∧ P ω} ⊆
        ({ω | g ω ∈ S4 ∧ P ω} ∪ ({ω | P ω} \ g ⁻¹' S2)) ∪ ({ω | P ω} \ g ⁻¹' S3) := by
      rintro ω ⟨h1, hp⟩
      by_cases q2 : g ω ∈ S2
      · by_cases q3 : g ω ∈ S3
        · exact Or.inl (Or.inl ⟨hsub _ h1 q2 q3, hp⟩)
        · exact Or.inr ⟨hp, q3⟩
      · exact Or.inl (Or.inr ⟨hp, q2⟩)
    have k1 := mLe (μ := μ) hB
    have k2 := uLe (μ := μ) ({ω | g ω ∈ S4 ∧ P ω} ∪ ({ω | P ω} \ g ⁻¹' S2))
      ({ω | P ω} \ g ⁻¹' S3)
    have k3 := uLe (μ := μ) {ω | g ω ∈ S4 ∧ P ω} ({ω | P ω} \ g ⁻¹' S2)
    have s2 := splitR (μ := μ) {ω | P ω} (g ⁻¹' S2) (hg h2)
    have s3 := splitR (μ := μ) {ω | P ω} (g ⁻¹' S3) (hg h3)
    have e2 : {ω | P ω} ∩ g ⁻¹' S2 = {ω | g ω ∈ S2 ∧ P ω} := by
      ext ω
      constructor
      · rintro ⟨x, y⟩
        exact ⟨y, x⟩
      · rintro ⟨x, y⟩
        exact ⟨y, x⟩
    have e3 : {ω | P ω} ∩ g ⁻¹' S3 = {ω | g ω ∈ S3 ∧ P ω} := by
      ext ω
      constructor
      · rintro ⟨x, y⟩
        exact ⟨y, x⟩
      · rintro ⟨x, y⟩
        exact ⟨y, x⟩
    rw [e2] at s2
    rw [e3] at s3
    linarith

/-- The hidden-variable values for which the predetermined answers agree. -/
def agree {X Y : Type} (F : X × ℝ → Bool) (G : Y × ℝ → Bool) (x : X) (y : Y) : Set ℝ :=
  {r | F (x, r) = G (y, r)}

def Mm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (α : Fin T.mA) (β : Fin T.mB) : ℝ :=
  μ.real {ω | T.a ω = α ∧ T.b ω = β}

def Qm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (α : Fin T.mA) (β : Fin T.mB) (x y : Bool) : ℝ :=
  μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = α ∧ T.b ω = β}

def Nm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (α : Fin T.mA) (β : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = α ∧ T.b ω = β}

theorem condHV_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (s : Set ℝ) (α : Fin T.mA) (β : Fin T.mB) :
    condHV T s α β = Nm T s α β / Mm T α β := rfl

theorem Mpos {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (α : Fin T.mA) (β : Fin T.mB) : 0 < Mm T α β := by
  show 0 < (μ {ω | T.a ω = α ∧ T.b ω = β}).toReal
  exact ENNReal.toReal_pos (T.settings_pos α β) (measure_ne_top μ _)

theorem corr_agree {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (α : Fin T.mA) (β : Fin T.mB) :
    corr T α β = 2 * condHV T (agree F G α β) α β - 1 := by
  have hM : 0 < Mm T α β := Mpos T α β
  have hp : Mm T α β = Qm T α β true true + Qm T α β true false +
      Qm T α β false true + Qm T α β false false :=
    part4 T.A T.B T.A_meas T.B_meas (fun ω => T.a ω = α ∧ T.b ω = β)
  have hq : μ.real {ω | T.A ω = T.B ω ∧ T.a ω = α ∧ T.b ω = β} =
      Qm T α β true true + Qm T α β false false :=
    eq2 T.A T.B T.A_meas T.B_meas (fun ω => T.a ω = α ∧ T.b ω = β)
  have hN : Nm T (agree F G α β) α β =
      μ.real {ω | T.A ω = T.B ω ∧ T.a ω = α ∧ T.b ω = β} := by
    show μ.real {ω | T.lam ω ∈ agree F G α β ∧ T.a ω = α ∧ T.b ω = β} = _
    apply aeEq
    filter_upwards [hA, hB] with ω h1 h2
    constructor
    · rintro ⟨hs, ha, hb⟩
      refine ⟨?_, ha, hb⟩
      rw [h1, h2, ha, hb]
      exact hs
    · rintro ⟨hs, ha, hb⟩
      refine ⟨?_, ha, hb⟩
      show F (α, T.lam ω) = G (β, T.lam ω)
      rw [← ha, ← hb, ← h1, ← h2]
      exact hs
  have hobs : ∀ x y, obs T α β x y = Qm T α β x y / Mm T α β := fun _ _ => rfl
  have key : corr T α β = (Qm T α β true true - Qm T α β true false -
      Qm T α β false true + Qm T α β false false) / Mm T α β := by
    simp only [corr, hobs, Fintype.sum_bool, sgn]
    ring
  have key2 : condHV T (agree F G α β) α β =
      (Qm T α β true true + Qm T α β false false) / Mm T α β := by
    show Nm T (agree F G α β) α β / Mm T α β = _
    rw [hN, hq]
  have e : Qm T α β true true - Qm T α β true false - Qm T α β false true +
      Qm T α β false false =
      2 * (Qm T α β true true + Qm T α β false false) - Mm T α β := by
    linarith
  rw [key, key2, e]
  first
    | (rw [sub_div, div_self hM.ne', mul_div_assoc]; done)
    | (field_simp; done)
    | (field_simp; ring)

theorem shiftBound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ s : Set ℝ, MeasurableSet s ∧
      ∃ (k : Fin T.mA) (l : Fin T.mB), (k = i ∨ k = i') ∧ (l = j ∨ l = j') ∧
        (|CHSH T i i' j j'| - 2) / 6 ≤ |condHV T s k l - condHV T s i j| := by
  have m2 : MeasurableSet (agree F G i j') := mset_eq (mSec F hF i) (mSec G hG j')
  have m3 : MeasurableSet (agree F G i' j) := mset_eq (mSec F hF i') (mSec G hG j)
  have m4 : MeasurableSet (agree F G i' j') := mset_eq (mSec F hF i') (mSec G hG j')
  have hsub : ∀ r, r ∈ agree F G i j → r ∈ agree F G i j' → r ∈ agree F G i' j →
      r ∈ agree F G i' j' := by
    intro r h1 h2 h3
    change F (i, r) = G (j, r) at h1
    change F (i, r) = G (j', r) at h2
    change F (i', r) = G (j, r) at h3
    show F (i', r) = G (j', r)
    exact h3.trans (h1.symm.trans h2)
  have hsup : ∀ r, r ∈ agree F G i' j' →
      r ∈ agree F G i j ∨ r ∈ agree F G i j' ∨ r ∈ agree F G i' j := by
    intro r h4
    change F (i', r) = G (j', r) at h4
    show F (i, r) = G (j, r) ∨ F (i, r) = G (j', r) ∨ F (i', r) = G (j, r)
    revert h4
    generalize F (i, r) = p
    generalize F (i', r) = q
    generalize G (j, r) = u
    generalize G (j', r) = v
    revert p q u v
    first
      | decide
      | (intro p q u v
         cases p <;> cases q <;> cases u <;> cases v <;> simp)
  have hbase : 0 ≤ condHV T (agree F G i j) i j + condHV T (agree F G i j') i j +
        condHV T (agree F G i' j) i j - condHV T (agree F G i' j') i j ∧
      condHV T (agree F G i j) i j + condHV T (agree F G i j') i j +
        condHV T (agree F G i' j) i j - condHV T (agree F G i' j') i j ≤ 2 := by
    obtain ⟨hL1, hL2⟩ := chshSets (μ := μ) T.lam T.lam_meas
      (fun ω => T.a ω = i ∧ T.b ω = j) (agree F G i j) (agree F G i j')
      (agree F G i' j) (agree F G i' j') m2 m3 hsub hsup
    have hL1' : 0 ≤ Nm T (agree F G i j) i j + Nm T (agree F G i j') i j +
        Nm T (agree F G i' j) i j - Nm T (agree F G i' j') i j := hL1
    have hL2' : Nm T (agree F G i j) i j + Nm T (agree F G i j') i j +
        Nm T (agree F G i' j) i j - Nm T (agree F G i' j') i j ≤ 2 * Mm T i j := hL2
    have hM0 : 0 < Mm T i j := Mpos T i j
    have eq : condHV T (agree F G i j) i j + condHV T (agree F G i j') i j +
        condHV T (agree F G i' j) i j - condHV T (agree F G i' j') i j =
        (Nm T (agree F G i j) i j + Nm T (agree F G i j') i j +
          Nm T (agree F G i' j) i j - Nm T (agree F G i' j') i j) / Mm T i j := by
      simp only [condHV_eq]
      ring
    rw [eq]
    constructor
    · exact div_nonneg hL1' hM0.le
    · first
        | exact (div_le_iff₀ hM0).2 (by linarith)
        | exact (div_le_iff hM0).2 (by linarith)
  have c1 := corr_agree T F G hA hB i j
  have c2 := corr_agree T F G hA hB i j'
  have c3 := corr_agree T F G hA hB i' j
  have c4 := corr_agree T F G hA hB i' j'
  have hS : CHSH T i i' j j' = corr T i j + corr T i j' + corr T i' j - corr T i' j' := rfl
  have habs : |CHSH T i i' j j'| ≤ 2 + 2 *
      (|condHV T (agree F G i j') i j' - condHV T (agree F G i j') i j| +
       |condHV T (agree F G i' j) i' j - condHV T (agree F G i' j) i j| +
       |condHV T (agree F G i' j') i' j' - condHV T (agree F G i' j') i j|) := by
    rw [hS, c1, c2, c3, c4]
    obtain ⟨b1, b2⟩ := hbase
    have a2 := le_abs_self (condHV T (agree F G i j') i j' - condHV T (agree F G i j') i j)
    have a2' := neg_abs_le (condHV T (agree F G i j') i j' - condHV T (agree F G i j') i j)
    have a3 := le_abs_self (condHV T (agree F G i' j) i' j - condHV T (agree F G i' j) i j)
    have a3' := neg_abs_le (condHV T (agree F G i' j) i' j - condHV T (agree F G i' j) i j)
    have a4 := le_abs_self
      (condHV T (agree F G i' j') i' j' - condHV T (agree F G i' j') i j)
    have a4' := neg_abs_le
      (condHV T (agree F G i' j') i' j' - condHV T (agree F G i' j') i j)
    rw [abs_le]
    constructor <;> linarith
  by_cases h2 : (|CHSH T i i' j j'| - 2) / 6 ≤
      |condHV T (agree F G i j') i j' - condHV T (agree F G i j') i j|
  · exact ⟨agree F G i j', m2, i, j', Or.inl rfl, Or.inr rfl, h2⟩
  by_cases h3 : (|CHSH T i i' j j'| - 2) / 6 ≤
      |condHV T (agree F G i' j) i' j - condHV T (agree F G i' j) i j|
  · exact ⟨agree F G i' j, m3, i', j, Or.inr rfl, Or.inl rfl, h3⟩
  refine ⟨agree F G i' j', m4, i', j', Or.inr rfl, Or.inr rfl, ?_⟩
  rw [not_le] at h2 h3
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw e i i' j j'
  haveI : IsProbabilityMeasure w.μ := w.prob
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := (hw.1 e).1
  exact shiftBound (w.test e) F G hF hG hA hB i i' j j'

theorem obsZ (t : Om → ℝ) (i j : Fin 2) (x y : Bool) :
    obs (mkTest t) i j x y = (wtN (i, j, x, y) : ℝ) / 20 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [nuJoint, nuMarg]
  ring

theorem corrZ (t : Om → ℝ) (i j : Fin 2) :
    corr (mkTest t) i j =
      ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * ((wtN (i, j, x, y) : ℝ) / 20) := by
  unfold corr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun u => sgn x * sgn y * u) (obsZ t i j x y)

theorem condHV_const (s : Set ℝ) (k l : Fin 2) :
    condHV (mkTest (fun _ => (0 : ℝ))) s k l = nu.real {r : ℝ | (0 : ℝ) ∈ s} := by
  show nu.real {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = k ∧ (decR r).2.1 = l} /
    nu.real {r : ℝ | (decR r).1 = k ∧ (decR r).2.1 = l} = _
  rw [const_indep, nuMarg]
  first
    | (rw [mul_div_assoc, div_self (by norm_num : (20 : ℝ) / 80 ≠ 0), mul_one]; done)
    | exact mul_div_cancel_right₀ _ (by norm_num : (20 : ℝ) / 80 ≠ 0)
    | (field_simp; done)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => (0 : ℝ)), fun h => ?_⟩
  obtain ⟨s, -, k, l, -, -, hb⟩ := h e0 (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)
  have hb' : (|CHSH (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
      (1 : Fin 2)| - 2) / 6 ≤
      |condHV (mkTest (fun _ => (0 : ℝ))) s k l -
        condHV (mkTest (fun _ => (0 : ℝ))) s (0 : Fin 2) (0 : Fin 2)| := hb
  have c1 := condHV_const s k l
  have c2 := condHV_const s (0 : Fin 2) (0 : Fin 2)
  rw [c1, c2, sub_self, abs_zero] at hb'
  have h00 := corrZ (fun _ => (0 : ℝ)) (0 : Fin 2) (0 : Fin 2)
  have h01 := corrZ (fun _ => (0 : ℝ)) (0 : Fin 2) (1 : Fin 2)
  have h10 := corrZ (fun _ => (0 : ℝ)) (1 : Fin 2) (0 : Fin 2)
  have h11 := corrZ (fun _ => (0 : ℝ)) (1 : Fin 2) (1 : Fin 2)
  have k0 : (2 : ℝ) < corr (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (0 : Fin 2) +
      corr (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (1 : Fin 2) +
      corr (mkTest (fun _ => (0 : ℝ))) (1 : Fin 2) (0 : Fin 2) -
      corr (mkTest (fun _ => (0 : ℝ))) (1 : Fin 2) (1 : Fin 2) := by
    rw [h00, h01, h10, h11]
    norm_num [Fintype.sum_bool, sgn, wtN]
  have hv : (2 : ℝ) < |CHSH (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
      (1 : Fin 2)| :=
    lt_of_lt_of_le k0 (le_abs_self _)
  linarith
