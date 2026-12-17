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

/-- The CHSH combination `E(i,j) + E(i,j') + E(i',j) - E(i',j')` of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Deviation from statistical independence of the event `λ ∈ s` and the settings `(k, l)`. -/
def dev {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (k : Fin T.mA) (l : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = k ∧ T.b ω = l} -
    μ.real {ω | T.lam ω ∈ s} * μ.real {ω | T.a ω = k ∧ T.b ω = l}

/-- In every Bell test and for every choice of CHSH indices, some event about the hidden
variable has its probability shifted by at least `(S - 2)/8` by learning the settings. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ∀ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB),
      (chsh (w.test e) i i' j j' - 2) / 8 *
          w.μ.real {ω | (w.test e).a ω = k ∧ (w.test e).b ω = l} ≤
        |dev (w.test e) s k l|

-- @@ Proof
open MeasureTheory

section Aux
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sgn_t : sgn true = 1 := rfl
theorem sgn_f : sgn false = -1 := rfl

def Jm (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) (x y : Bool) : ℝ :=
  μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = k ∧ T.b ω = l}

def Pm (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) : ℝ :=
  μ.real {ω | T.a ω = k ∧ T.b ω = l}

def dset {m n : ℕ} (F : Fin m × ℝ → Bool) (G : Fin n × ℝ → Bool) (k : Fin m) (l : Fin n) :
    Set ℝ :=
  {r | F (k, r) ≠ G (l, r)}

theorem real_union [IsFiniteMeasure μ] (s t : Set Ω) (ht : MeasurableSet t)
    (hd : Disjoint s t) : μ.real (s ∪ t) = μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal = (μ s).toReal + (μ t).toReal
  rw [measure_union hd ht]
  exact ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)

theorem msRec (T : BellTest Ω μ) (p : Bool × Bool × Fin T.mA × Fin T.mB → Prop) :
    MeasurableSet {ω | p (T.A ω, T.B ω, T.a ω, T.b ω)} := by
  have h : Measurable (fun ω => (T.A ω, T.B ω, T.a ω, T.b ω)) :=
    T.A_meas.prodMk (T.B_meas.prodMk (T.a_meas.prodMk T.b_meas))
  exact h (MeasurableSet.of_discrete :
    MeasurableSet {z : Bool × Bool × Fin T.mA × Fin T.mB | p z})

theorem Ppos [IsFiniteMeasure μ] (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) :
    0 < μ.real {ω | T.a ω = k ∧ T.b ω = l} :=
  ENNReal.toReal_pos (T.settings_pos k l) (measure_ne_top μ _)

theorem corr_mul [IsFiniteMeasure μ] (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) :
    corr T k l * Pm T k l =
      Pm T k l - 2 * μ.real {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} := by
  have hP : Pm T k l ≠ 0 := (Ppos T k l).ne'
  have key : ∀ X : ℝ, X / Pm T k l * Pm T k l = X := fun X => div_mul_cancel₀ X hP
  have hc : corr T k l * Pm T k l = Jm T k l true true - Jm T k l true false -
      Jm T k l false true + Jm T k l false false := by
    have hobs : ∀ x y : Bool, obs T k l x y = Jm T k l x y / Pm T k l := fun _ _ => rfl
    unfold corr
    simp only [Fintype.sum_bool, hobs, sgn_t, sgn_f]
    linear_combination key (Jm T k l true true) - key (Jm T k l true false) -
      key (Jm T k l false true) + key (Jm T k l false false)
  have hS1 : MeasurableSet {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} :=
    msRec T (fun z => z.1 ≠ z.2.1 ∧ z.2.2.1 = k ∧ z.2.2.2 = l)
  have hpart : Pm T k l = μ.real {ω | T.A ω = T.B ω ∧ T.a ω = k ∧ T.b ω = l} +
      μ.real {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} := by
    have hset : {ω | T.a ω = k ∧ T.b ω = l} =
        {ω | T.A ω = T.B ω ∧ T.a ω = k ∧ T.b ω = l} ∪
          {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union]
      tauto
    unfold Pm
    rw [hset]
    exact real_union _ _ hS1 (Set.disjoint_left.2 fun ω h1 h2 => h2.1 h1.1)
  have hEq : μ.real {ω | T.A ω = T.B ω ∧ T.a ω = k ∧ T.b ω = l} =
      Jm T k l true true + Jm T k l false false := by
    have hset : {ω | T.A ω = T.B ω ∧ T.a ω = k ∧ T.b ω = l} =
        {ω | T.A ω = true ∧ T.B ω = true ∧ T.a ω = k ∧ T.b ω = l} ∪
          {ω | T.A ω = false ∧ T.B ω = false ∧ T.a ω = k ∧ T.b ω = l} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union]
      generalize T.A ω = x
      generalize T.B ω = y
      cases x <;> cases y <;> simp
    rw [hset]
    exact real_union _ _
      (msRec T (fun z => z.1 = false ∧ z.2.1 = false ∧ z.2.2.1 = k ∧ z.2.2.2 = l))
      (Set.disjoint_left.2 fun ω h1 h2 => absurd (h1.1.symm.trans h2.1) (by decide))
  have hNe : μ.real {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} =
      Jm T k l true false + Jm T k l false true := by
    have hset : {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} =
        {ω | T.A ω = true ∧ T.B ω = false ∧ T.a ω = k ∧ T.b ω = l} ∪
          {ω | T.A ω = false ∧ T.B ω = true ∧ T.a ω = k ∧ T.b ω = l} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union]
      generalize T.A ω = x
      generalize T.B ω = y
      cases x <;> cases y <;> simp
    rw [hset]
    exact real_union _ _
      (msRec T (fun z => z.1 = false ∧ z.2.1 = true ∧ z.2.2.1 = k ∧ z.2.2.2 = l))
      (Set.disjoint_left.2 fun ω h1 h2 => absurd (h1.1.symm.trans h2.1) (by decide))
  linarith

theorem transfer (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (k : Fin T.mA) (l : Fin T.mB) :
    μ.real {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} =
      μ.real {ω | T.lam ω ∈ dset F G k l ∧ T.a ω = k ∧ T.b ω = l} := by
  have h : {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} =ᵐ[μ]
      {ω | T.lam ω ∈ dset F G k l ∧ T.a ω = k ∧ T.b ω = l} := by
    refine (hF.and hG).mono fun ω hω => ?_
    show (T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l) ↔
      (F (k, T.lam ω) ≠ G (l, T.lam ω) ∧ T.a ω = k ∧ T.b ω = l)
    constructor
    · rintro ⟨h3, h4, h5⟩
      refine ⟨?_, h4, h5⟩
      rw [← h4, ← h5, ← hω.1, ← hω.2]
      exact h3
    · rintro ⟨h3, h4, h5⟩
      refine ⟨?_, h4, h5⟩
      rw [hω.1, hω.2, h4, h5]
      exact h3
  show (μ _).toReal = (μ _).toReal
  rw [measure_congr h]

theorem pair_eq [IsFiniteMeasure μ] (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (G : Fin T.mB × ℝ → Bool)
    (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (k : Fin T.mA) (l : Fin T.mB) :
    corr T k l * μ.real {ω | T.a ω = k ∧ T.b ω = l} =
      μ.real {ω | T.a ω = k ∧ T.b ω = l} - 2 * dev T (dset F G k l) k l -
        2 * μ.real {ω | T.lam ω ∈ dset F G k l} * μ.real {ω | T.a ω = k ∧ T.b ω = l} := by
  have h1 : corr T k l * Pm T k l =
      Pm T k l - 2 * μ.real {ω | T.A ω ≠ T.B ω ∧ T.a ω = k ∧ T.b ω = l} := corr_mul T k l
  have h2 := transfer T F G hF hG k l
  have h3 : Pm T k l = μ.real {ω | T.a ω = k ∧ T.b ω = l} := rfl
  unfold dev
  rw [h3] at h1
  rw [h2] at h1
  linarith

theorem sec_meas {m : ℕ} {F : Fin m × ℝ → Bool} (hF : Measurable F) (k : Fin m) :
    Measurable (fun r : ℝ => F (k, r)) :=
  hF.comp (measurable_const.prodMk measurable_id)

theorem dset_meas {m n : ℕ} {F : Fin m × ℝ → Bool} {G : Fin n × ℝ → Bool}
    (hF : Measurable F) (hG : Measurable G) (k : Fin m) (l : Fin n) :
    MeasurableSet (dset F G k l) := by
  have h : Measurable (fun r : ℝ => (F (k, r), G (l, r))) :=
    (sec_meas hF k).prodMk (sec_meas hG l)
  exact h (MeasurableSet.of_discrete : MeasurableSet {z : Bool × Bool | z.1 ≠ z.2})

theorem bell3 [IsFiniteMeasure μ] (s t u v : Set Ω) (h : v ⊆ s ∪ t ∪ u) :
    μ.real v ≤ μ.real s + μ.real t + μ.real u := by
  have hst : μ (s ∪ t) ≤ μ s + μ t := measure_union_le s t
  have h1 : μ v ≤ μ s + μ t + μ u := by
    calc μ v ≤ μ (s ∪ t ∪ u) := measure_mono h
      _ ≤ μ (s ∪ t) + μ u := measure_union_le _ _
      _ ≤ μ s + μ t + μ u := add_le_add hst le_rfl
  have hfin : μ s + μ t ≠ ⊤ := ENNReal.add_ne_top.2 ⟨measure_ne_top μ s, measure_ne_top μ t⟩
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, measure_ne_top μ u⟩) h1
  rw [ENNReal.toReal_add hfin (measure_ne_top μ u),
    ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)] at h2
  exact h2

theorem bell_incl (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    {ω | T.lam ω ∈ dset F G i' j'} ⊆
      {ω | T.lam ω ∈ dset F G i' j} ∪ {ω | T.lam ω ∈ dset F G i j} ∪
        {ω | T.lam ω ∈ dset F G i j'} := by
  intro ω hω
  simp only [dset, Set.mem_union, Set.mem_setOf_eq] at hω ⊢
  revert hω
  generalize F (i', T.lam ω) = b1
  generalize F (i, T.lam ω) = b2
  generalize G (j, T.lam ω) = b3
  generalize G (j', T.lam ω) = b4
  revert b1 b2 b3 b4
  decide

theorem bnd {c P δ ρ K : ℝ} (hP : 0 < P) (h : c * P = P - 2 * δ - 2 * ρ * P)
    (hd : |δ| < K * P) : 1 - 2 * ρ - 2 * K < c ∧ c < 1 - 2 * ρ + 2 * K := by
  have h1 := le_abs_self δ
  have h2 := neg_abs_le δ
  constructor
  · by_contra hc
    have hc' := not_lt.mp hc
    have := mul_le_mul_of_nonneg_right hc' hP.le
    nlinarith
  · by_contra hc
    have hc' := not_lt.mp hc
    have := mul_le_mul_of_nonneg_right hc' hP.le
    nlinarith

theorem quant_bound [IsFiniteMeasure μ] (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (hFm : Measurable F) (hF : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω))
    (G : Fin T.mB × ℝ → Bool) (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω)) (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k : Fin T.mA) (l : Fin T.mB),
      (chsh T i i' j j' - 2) / 8 * μ.real {ω | T.a ω = k ∧ T.b ω = l} ≤ |dev T s k l| := by
  by_contra hcon
  have hc : ∀ s : Set ℝ, MeasurableSet s → ∀ (k : Fin T.mA) (l : Fin T.mB),
      |dev T s k l| < (chsh T i i' j j' - 2) / 8 * μ.real {ω | T.a ω = k ∧ T.b ω = l} :=
    fun s hs k l => not_le.mp fun hle => hcon ⟨s, hs, k, l, hle⟩
  have b1 := bnd (Ppos T i j) (pair_eq T F G hF hG i j)
    (hc _ (dset_meas hFm hGm i j) i j)
  have b2 := bnd (Ppos T i j') (pair_eq T F G hF hG i j')
    (hc _ (dset_meas hFm hGm i j') i j')
  have b3 := bnd (Ppos T i' j) (pair_eq T F G hF hG i' j)
    (hc _ (dset_meas hFm hGm i' j) i' j)
  have b4 := bnd (Ppos T i' j') (pair_eq T F G hF hG i' j')
    (hc _ (dset_meas hFm hGm i' j') i' j')
  have hb := bell3 (μ := μ) _ _ _ _ (bell_incl T F G i i' j j')
  have hS : chsh T i i' j j' = corr T i j + corr T i j' + corr T i' j - corr T i' j' := rfl
  obtain ⟨-, c1⟩ := b1
  obtain ⟨-, c2⟩ := b2
  obtain ⟨-, c3⟩ := b3
  obtain ⟨c4, -⟩ := b4
  linarith

end Aux

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw e i i' j j'
  haveI : IsProbabilityMeasure w.μ := w.prob
  obtain ⟨⟨F, hFm, hF⟩, ⟨G, hGm, hG⟩⟩ := (hw.1 e).1
  exact quant_bound (w.test e) F hFm hF G hGm hG i i' j j'

theorem obs0 (t : Om → ℝ) (i j : Fin 2) (x y : Bool) :
    obs (mkTest t) i j x y = (wtN (i, j, x, y) : ℝ) / 20 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [nuJoint, nuMarg]
  ring

theorem corr0 (t : Om → ℝ) (i j : Fin 2) :
    corr (mkTest t) i j =
      ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * ((wtN (i, j, x, y) : ℝ) / 20) := by
  unfold corr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun u => sgn x * sgn y * u) (obs0 t i j x y)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => 0), fun h => ?_⟩
  haveI : IsProbabilityMeasure (mkWorld (fun _ => 0)).μ := (mkWorld (fun _ => 0)).prob
  obtain ⟨s, -, k, l, hkl⟩ := h e0 (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)
  have hS : (2 : ℝ) < chsh ((mkWorld (fun _ => 0)).test e0) (0 : Fin 2) (1 : Fin 2)
      (0 : Fin 2) (1 : Fin 2) := by
    show (2 : ℝ) < corr (mkTest (fun _ => 0)) (0 : Fin 2) (0 : Fin 2) +
      corr (mkTest (fun _ => 0)) (0 : Fin 2) (1 : Fin 2) +
      corr (mkTest (fun _ => 0)) (1 : Fin 2) (0 : Fin 2) -
      corr (mkTest (fun _ => 0)) (1 : Fin 2) (1 : Fin 2)
    rw [corr0, corr0, corr0, corr0]
    norm_num [Fintype.sum_bool, sgn, wtN]
  have hP := Ppos ((mkWorld (fun _ => 0)).test e0) k l
  have hdev : dev ((mkWorld (fun _ => 0)).test e0) s k l = 0 := by
    unfold dev
    rw [sub_eq_zero]
    exact const_indep s k l
  rw [hdev, abs_zero] at hkl
  nlinarith [mul_pos (sub_pos.2 hS) hP]
