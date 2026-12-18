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

/-- Probability of a hidden-variable event given a pair of settings. -/
def condP {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (S : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Some test violates CHSH, and the conditional law of the hidden variable shifts between
setting pairs, in total, by at least half the excess of the violation over 2. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'| ∧
    ∃ S1 S2 S3 : Set ℝ, MeasurableSet S1 ∧ MeasurableSet S2 ∧ MeasurableSet S3 ∧
      (|chsh (w.test e) i i' j j'| - 2) / 2 ≤
        |condP (w.test e) S1 i j' - condP (w.test e) S1 i j| +
        |condP (w.test e) S2 i' j - condP (w.test e) S2 i j| +
        |condP (w.test e) S3 i' j' - condP (w.test e) S3 i j|

-- @@ Proof
open MeasureTheory

def Jt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) : Set Ω :=
  {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j}

def Mt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) : Set Ω :=
  {ω | T.a ω = i ∧ T.b ω = j}

def Pre {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (S : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : Set Ω :=
  {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j}

def Eset {mA mB : ℕ} (F : Fin mA × ℝ → Bool) (G : Fin mB × ℝ → Bool) (i : Fin mA)
    (j : Fin mB) : Set ℝ :=
  {r | F (i, r) = G (j, r)}

theorem condP_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) :
    condP T S i j = μ.real (Pre T S i j) / μ.real (Mt T i j) := rfl

theorem obsJ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) :
    obs T i j x y = μ.real (Jt T i j x y) / μ.real (Mt T i j) := rfl

theorem measEqB {α : Type} [MeasurableSpace α] {f : α → Bool} (hf : Measurable f) (x : Bool) :
    MeasurableSet {a | f a = x} := by
  first
    | exact hf (measurableSet_singleton x)
    | exact hf (MeasurableSet.of_discrete : MeasurableSet ({x} : Set Bool))

theorem measEqF {α : Type} [MeasurableSpace α] {n : ℕ} {f : α → Fin n} (hf : Measurable f)
    (x : Fin n) : MeasurableSet {a | f a = x} := by
  first
    | exact hf (measurableSet_singleton x)
    | exact hf (MeasurableSet.of_discrete : MeasurableSet ({x} : Set (Fin n)))

theorem measJ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) : MeasurableSet (Jt T i j x y) :=
  (measEqB T.A_meas x).inter ((measEqB T.B_meas y).inter
    ((measEqF T.a_meas i).inter (measEqF T.b_meas j)))

theorem measPre {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    {S : Set ℝ} (hS : MeasurableSet S) (i : Fin T.mA) (j : Fin T.mB) :
    MeasurableSet (Pre T S i j) :=
  (T.lam_meas hS).inter ((measEqF T.a_meas i).inter (measEqF T.b_meas j))

theorem preSub {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : Pre T S i j ⊆ Mt T i j := by
  intro ω h
  simp only [Pre, Mt, Set.mem_setOf_eq] at h ⊢
  exact h.2

theorem measE {mA mB : ℕ} {F : Fin mA × ℝ → Bool} {G : Fin mB × ℝ → Bool}
    (hF : Measurable F) (hG : Measurable G) (i : Fin mA) (j : Fin mB) :
    MeasurableSet (Eset F G i j) := by
  have hp : Measurable (fun r : ℝ => (F (i, r), G (j, r))) := by
    first
      | fun_prop
      | exact (hF.comp (measurable_const.prodMk measurable_id)).prodMk
          (hG.comp (measurable_const.prodMk measurable_id))
      | exact (hF.comp (measurable_const.prod_mk measurable_id)).prod_mk
          (hG.comp (measurable_const.prod_mk measurable_id))
  exact hp (MeasurableSet.of_discrete : MeasurableSet {p : Bool × Bool | p.1 = p.2})

theorem realUnion {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (hd : Disjoint s t) (ht : MeasurableSet t) :
    μ.real (s ∪ t) = μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal = (μ s).toReal + (μ t).toReal
  rw [measure_union hd ht, ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]

theorem realMono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (h : s ⊆ t) : μ.real s ≤ μ.real t := by
  show (μ s).toReal ≤ (μ t).toReal
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono h)

theorem realSubadd {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (s t : Set Ω) : μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal ≤ (μ s).toReal + (μ t).toReal
  rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)

theorem twoLe {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X Y Z : Set Ω) (hY : MeasurableSet Y) (hXZ : X ⊆ Z) (hYZ : Y ⊆ Z) :
    μ.real X + μ.real Y ≤ μ.real Z + μ.real (X ∩ Y) := by
  have h1 : μ (X ∪ Y) + μ (X ∩ Y) = μ X + μ Y := measure_union_add_inter X hY
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (measure_ne_top μ (X ∪ Y)) (measure_ne_top μ (X ∩ Y)),
    ENNReal.toReal_add (measure_ne_top μ X) (measure_ne_top μ Y)] at h2
  have h3 : (μ (X ∪ Y)).toReal ≤ (μ Z).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ Z) (measure_mono (Set.union_subset hXZ hYZ))
  show (μ X).toReal + (μ Y).toReal ≤ (μ Z).toReal + (μ (X ∩ Y)).toReal
  linarith

theorem boolA (p q u v : Bool) (h : q = v) : p = u ∨ p = v ∨ q = u := by
  revert h
  cases p <;> cases q <;> cases u <;> cases v <;> decide

theorem boolB (p q u v : Bool) (h1 : p = u) (h2 : p = v) (h3 : q = u) : q = v :=
  h3.trans (h1.symm.trans h2)

theorem unionM {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) :
    (Jt T i j true true ∪ Jt T i j false false) ∪ (Jt T i j true false ∪ Jt T i j false true) =
      Mt T i j := by
  ext ω
  simp only [Jt, Mt, Set.mem_union, Set.mem_setOf_eq]
  cases ha : T.A ω <;> cases hb : T.B ω <;> simp

theorem corrForm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = 2 * condP T (Eset F G i j) i j - 1 := by
  have hm : μ.real (Mt T i j) ≠ 0 :=
    (ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top μ _)).ne'
  have d1 : Disjoint (Jt T i j true true) (Jt T i j false false) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Jt, Set.mem_setOf_eq] at h1 h2
    simp_all
  have d2 : Disjoint (Jt T i j true false) (Jt T i j false true) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Jt, Set.mem_setOf_eq] at h1 h2
    simp_all
  have d3 : Disjoint (Jt T i j true true ∪ Jt T i j false false)
      (Jt T i j true false ∪ Jt T i j false true) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Jt, Set.mem_union, Set.mem_setOf_eq] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  have hae : (Jt T i j true true ∪ Jt T i j false false) =ᵐ[μ] Pre T (Eset F G i j) i j := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [hA, hB] with ω hAω hBω
    simp only [Jt, Pre, Eset, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;>
        exact ⟨by rw [← h3, ← h4, ← hAω, ← hBω, h1, h2], h3, h4⟩
    · rintro ⟨h, h3, h4⟩
      rw [← h3, ← h4, ← hAω, ← hBω] at h
      cases ha : T.A ω
      · exact Or.inr ⟨rfl, by rw [← h, ha], h3, h4⟩
      · exact Or.inl ⟨rfl, by rw [← h, ha], h3, h4⟩
  have u1 := realUnion (μ := μ) d1 (measJ T i j false false)
  have u2 := realUnion (μ := μ) d2 (measJ T i j false true)
  have u3 := realUnion (μ := μ) d3 ((measJ T i j true false).union (measJ T i j false true))
  rw [unionM] at u3
  have ae : μ.real (Jt T i j true true ∪ Jt T i j false false) =
      μ.real (Pre T (Eset F G i j) i j) := by
    show (μ _).toReal = (μ _).toReal
    rw [measure_congr hae]
  have ecorr : corr T i j = (μ.real (Jt T i j true true) + μ.real (Jt T i j false false)
      - μ.real (Jt T i j true false) - μ.real (Jt T i j false true)) / μ.real (Mt T i j) := by
    simp only [corr, obsJ, Fintype.sum_bool, sgn]
    ring
  have key : μ.real (Jt T i j true true) + μ.real (Jt T i j false false)
      - μ.real (Jt T i j true false) - μ.real (Jt T i j false true) =
      2 * μ.real (Pre T (Eset F G i j) i j) - μ.real (Mt T i j) := by
    linarith
  rw [ecorr, key, condP_eq, sub_div, div_self hm]
  ring

theorem chshBound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    (|chsh T i i' j j'| - 2) / 2 ≤
      |condP T (Eset F G i j') i j' - condP T (Eset F G i j') i j| +
      |condP T (Eset F G i' j) i' j - condP T (Eset F G i' j) i j| +
      |condP T (Eset F G i' j') i' j' - condP T (Eset F G i' j') i j| := by
  have c00 := corrForm T F G hA hB i j
  have c01 := corrForm T F G hA hB i j'
  have c10 := corrForm T F G hA hB i' j
  have c11 := corrForm T F G hA hB i' j'
  have hm : 0 < μ.real (Mt T i j) :=
    ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top μ _)
  have t1 := twoLe (μ := μ) (Pre T (Eset F G i j) i j) (Pre T (Eset F G i j') i j) (Mt T i j)
    (measPre T (measE hF hG i j') i j) (preSub T _ i j) (preSub T _ i j)
  have t2 := twoLe (μ := μ) (Pre T (Eset F G i j) i j ∩ Pre T (Eset F G i j') i j)
    (Pre T (Eset F G i' j) i j) (Mt T i j)
    (measPre T (measE hF hG i' j) i j) (fun ω h => preSub T _ i j h.1) (preSub T _ i j)
  have t3 : μ.real ((Pre T (Eset F G i j) i j ∩ Pre T (Eset F G i j') i j) ∩
      Pre T (Eset F G i' j) i j) ≤ μ.real (Pre T (Eset F G i' j') i j) := by
    refine realMono ?_
    intro ω h
    simp only [Set.mem_inter_iff, Pre, Eset, Set.mem_setOf_eq] at h ⊢
    exact ⟨boolB _ _ _ _ h.1.1.1 h.1.2.1 h.2.1, h.1.1.2⟩
  have v1 : μ.real (Pre T (Eset F G i' j') i j) ≤
      μ.real ((Pre T (Eset F G i j) i j ∪ Pre T (Eset F G i j') i j) ∪
        Pre T (Eset F G i' j) i j) := by
    refine realMono ?_
    intro ω h
    simp only [Set.mem_union, Pre, Eset, Set.mem_setOf_eq] at h ⊢
    rcases boolA (F (i, T.lam ω)) (F (i', T.lam ω)) (G (j, T.lam ω)) (G (j', T.lam ω)) h.1
      with h' | h' | h'
    · exact Or.inl (Or.inl ⟨h', h.2⟩)
    · exact Or.inl (Or.inr ⟨h', h.2⟩)
    · exact Or.inr ⟨h', h.2⟩
  have v2 := realSubadd (μ := μ) (Pre T (Eset F G i j) i j ∪ Pre T (Eset F G i j') i j)
    (Pre T (Eset F G i' j) i j)
  have v3 := realSubadd (μ := μ) (Pre T (Eset F G i j) i j) (Pre T (Eset F G i j') i j)
  have hs : condP T (Eset F G i j) i j + condP T (Eset F G i j') i j +
      condP T (Eset F G i' j) i j - condP T (Eset F G i' j') i j =
      (μ.real (Pre T (Eset F G i j) i j) + μ.real (Pre T (Eset F G i j') i j) +
        μ.real (Pre T (Eset F G i' j) i j) - μ.real (Pre T (Eset F G i' j') i j)) *
        (μ.real (Mt T i j))⁻¹ := by
    simp only [condP_eq]
    ring
  have hle : condP T (Eset F G i j) i j + condP T (Eset F G i j') i j +
      condP T (Eset F G i' j) i j - condP T (Eset F G i' j') i j ≤ 2 := by
    rw [hs]
    calc _ ≤ (2 * μ.real (Mt T i j)) * (μ.real (Mt T i j))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hm.le)
      _ = 2 := mul_inv_cancel_right₀ hm.ne' 2
  have hge : 0 ≤ condP T (Eset F G i j) i j + condP T (Eset F G i j') i j +
      condP T (Eset F G i' j) i j - condP T (Eset F G i' j') i j := by
    rw [hs]
    exact mul_nonneg (by linarith) (inv_nonneg.2 hm.le)
  have hc : chsh T i i' j j' = 2 * (condP T (Eset F G i j) i j + condP T (Eset F G i j') i j +
      condP T (Eset F G i' j) i j - condP T (Eset F G i' j') i j) +
      2 * ((condP T (Eset F G i j') i j' - condP T (Eset F G i j') i j) +
        (condP T (Eset F G i' j) i' j - condP T (Eset F G i' j) i j) -
        (condP T (Eset F G i' j') i' j' - condP T (Eset F G i' j') i j)) - 2 := by
    unfold chsh
    rw [c00, c01, c10, c11]
    ring
  have a1 := abs_le.1 (le_refl |condP T (Eset F G i j') i j' - condP T (Eset F G i j') i j|)
  have a2 := abs_le.1 (le_refl |condP T (Eset F G i' j) i' j - condP T (Eset F G i' j) i j|)
  have a3 := abs_le.1 (le_refl |condP T (Eset F G i' j') i' j' - condP T (Eset F G i' j') i j|)
  have hab : |chsh T i i' j j'| ≤ 2 + 2 *
      (|condP T (Eset F G i j') i j' - condP T (Eset F G i j') i j| +
      |condP T (Eset F G i' j) i' j - condP T (Eset F G i' j) i j| +
      |condP T (Eset F G i' j') i' j' - condP T (Eset F G i' j') i j|) := by
    rw [abs_le]
    constructor
    · linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    · linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  haveI := w.prob
  obtain ⟨e, he⟩ := hw.2
  obtain ⟨i, i', j, j', hv⟩ := he
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := (hw.1 e).1
  exact ⟨e, i, i', j, j', hv, Eset F G i j', Eset F G i' j, Eset F G i' j',
    measE hF hG _ _, measE hF hG _ _, measE hF hG _ _,
    chshBound (w.test e) F G hF hG hA hB i i' j j'⟩

theorem condPConst (S : Set ℝ) (k l : Fin 2) :
    condP (mkTest (fun _ => (0 : ℝ))) S k l = nu.real {r : ℝ | (0 : ℝ) ∈ S} := by
  show nu.real {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = k ∧ (decR r).2.1 = l} /
      nu.real {r : ℝ | (decR r).1 = k ∧ (decR r).2.1 = l} = _
  rw [const_indep S k l, nuMarg, mul_div_assoc,
    div_self (by norm_num : (20 / 80 : ℝ) ≠ 0), mul_one]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => 0), ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨e, i, i', j, j', hc, S1, S2, S3, -, -, -, h⟩ := hR
  have hk : ∀ (S : Set ℝ) (k : Fin ((mkWorld (fun _ => (0 : ℝ))).test e).mA)
      (l : Fin ((mkWorld (fun _ => (0 : ℝ))).test e).mB),
      condP ((mkWorld (fun _ => (0 : ℝ))).test e) S k l = nu.real {r : ℝ | (0 : ℝ) ∈ S} :=
    fun S k l => condPConst S k l
  simp only [hk, sub_self, abs_zero, add_zero] at h
  linarith
