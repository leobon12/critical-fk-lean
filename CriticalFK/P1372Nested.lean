import CriticalFK.P1372Chart
import CriticalFK.P1209Nested
import CriticalFK.P1209Law

/-! P1372: the Gaussian input of the comparison for two nested records of ONE field, whose
windows are any random windows in the side of a wall, in the chart `(k, n)`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1372
open S10 P801 P1209
open P1183 hiding dsk up
open P25 (Fr rd covJ)
open P1074 (ScalarLawOn)
open P1187 (up Lifts Nested)

/-- The normalized bump of the chart, as a test off the origin. -/
theorem exists_bump {y : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : closedBall y δ ⊆ points hole) :
    ∃ χ : Test hole, (∀ z, χ z = (δ ^ 2 * bumpMass)⁻¹ * bumpFun y δ z) ∧
      tsupport χ ⊆ closedBall y δ := by
  have hχc : ∀ z, ((δ ^ 2 * bumpMass)⁻¹ • (bumpTest y hδ hB : Test hole)) z =
      (δ ^ 2 * bumpMass)⁻¹ * bumpFun y δ z := fun z => by
    have hβ : ⇑(bumpTest y hδ hB : Test hole) = bumpFun y δ := coe_bumpTest _ _ _
    rw [← hβ]; rfl
  refine ⟨_, hχc, closure_minimal (fun z hz => ?_) isClosed_closedBall⟩
  by_contra hc
  exact hz (by rw [hχc, bumpFun_eq_zero hδ (not_le.1 fun k => hc (mem_closedBall.2 k)).le,
    mul_zero])

/-- A harmonic function is read by the bump at its centre. -/
theorem read_pull {a : ℂ} {O : Window} {u : ℂ → ℝ} (hu : Harmonic (points O) u) {y : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hb : closedBall y δ ⊆ points (ch a O)) {χ : Test hole}
    (hχ : ∀ z, χ z = (δ ^ 2 * bumpMass)⁻¹ * bumpFun y δ z) :
    ∫ z, u z * pull a χ z = u (bk a y) := by
  have hM0 : δ ^ 2 * bumpMass ≠ 0 := by have := bumpMass_pos; positivity
  rw [integral_pull]
  have h0 : Harmonic (points (ch a O)) (fun w => u (bk a w)) :=
    LQGMetric.harmonicOnNhd_comp_holo O.isOpen (ch a O).isOpen hu
      (fun w hw => ((differentiableAt_inv (mem_ch.1 hw).1).add_const a).differentiableWithinAt)
      fun w hw => (mem_ch.1 hw).2
  have h1 := integral_mul_bumpFun_of_harmonic (ch a O).isOpen h0 hδ hb
  have h2 : (fun z => u (bk a z) * χ z) =
      fun z => (δ ^ 2 * bumpMass)⁻¹ * (u (bk a z) * bumpFun y δ z) := by
    funext z; rw [hχ]; ring
  rw [h2, integral_const_mul, h1, mul_comm (u _), inv_mul_cancel_left₀ hM0]

/-- The variance of the bump in a window of the disc. -/
theorem green_bump {n : ℕ} {V : Window} (hV : V ≤ dsk n) {y : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hy : δ < y.im) (hb : closedBall (y - lft n) δ ⊆ points (dsk n)) {χ : ℂ → ℝ}
    (hχ : ∀ z, χ z = (δ ^ 2 * bumpMass)⁻¹ * bumpFun (y - lft n) δ z) :
    greenCov (points V) χ χ = covJ δ hδ (up (lft n) V) y y / (δ ^ 2 * bumpMass) ^ 2 := by
  have hadm : LQGMetric.ZBAdmissible (dsk n) :=
    LQGMetric.zbAdmissible_of_isBounded isBounded_ball
  have hβ : ⇑(bumpTest (y - lft n) hδ hb : Test (dsk n)) = bumpFun (y - lft n) δ :=
    coe_bumpTest _ _ _
  have e1 : χ = ⇑((δ ^ 2 * bumpMass)⁻¹ • (bumpTest (y - lft n) hδ hb : Test (dsk n))) := by
    funext z; rw [hχ, ← hβ]; rfl
  rw [e1, P1131.greenCov_smul hadm hV, P1187.covJ_up (lifts_of_dsk hV) hδ hy hβ, inv_pow,
    div_eq_inv_mul]

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The window in the chart on the event `D`, else empty. -/
def cut (k : ℕ) (D : Set Ω) (A : Ω → Window) (ω : Ω) : Window :=
  if ω ∈ D then ch (rationalPoint k) (A ω) else ⊥

omit mΩ in
theorem cut_le_hole (k : ℕ) (D : Set Ω) (A : Ω → Window) (ω : Ω) : cut k D A ω ≤ hole := by
  unfold cut
  split_ifs
  · exact ch_le_hole _ _
  · exact bot_le

omit mΩ in
theorem measurable_cut {𝒜 : MeasurableSpace Ω} (k : ℕ) {D : Set Ω} {A : Ω → Window}
    (hD : MeasurableSet[𝒜] D) (hA : Measurable[𝒜] A) : Measurable[𝒜] (cut k D A) :=
  Measurable.ite hD ((measurable_ch _).comp hA) measurable_const

/-- One field `X` with two nested records of the windows `O ≤ A` in the side of a wall,
on the event `D`, where the side is bounded in the chart `(k, n)`. -/
structure Two (k n : ℕ) (𝒢 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (V : Ω → S10.Wall) (s : Side) (D : Set Ω) (A O : Ω → Window) (X M₀ M₂ : PlaneTest → Ω → ℝ)
    (v₀ v₂ : Ω → ℂ → ℝ) (r : Ω × ℂ → ℝ) : Prop where
  le1 : 𝒢 ≤ 𝒥
  le2 : 𝒥 ≤ mΩ
  mD : MeasurableSet[𝒢] D
  mV : Measurable[𝒢] V
  mA : Measurable[𝒢] A
  mO : Measurable[𝒥] O
  mX : ∀ φ, Measurable (X φ)
  m0 : ∀ φ, Measurable[𝒥] (M₀ φ)
  m2 : ∀ φ, Measurable[𝒢] (M₂ φ)
  mr : Measurable r
  geo : ∀ᵐ ω ∂P, ω ∈ D → (V ω).Valid ∧ sid (rationalPoint k) (V ω) s ≤ dsk n ∧
    O ω ≤ A ω ∧ A ω ≤ sideWindow (V ω) s
  own : ∀ φ : PlaneTest, ScalarLawOn 𝒢 P (D ∩ {ω | tsupport φ ⊆ points (A ω)})
    (X φ) (M₂ φ) (fun ω => greenCov (points (A ω)) φ φ)
  joint : ∀ φ : PlaneTest, ScalarLawOn 𝒥 P (D ∩ {ω | tsupport φ ⊆ points (O ω)})
    (X φ) (M₀ φ) (fun ω => greenCov (points (O ω)) φ φ)
  mean2 : ∀ᵐ ω ∂P, ω ∈ D → Harmonic (points (A ω)) (v₂ ω) ∧
    ∀ φ : PlaneTest, tsupport φ ⊆ points (A ω) → M₂ φ ω = ∫ z, v₂ ω z * φ z
  mean0 : ∀ᵐ ω ∂P, ω ∈ D → Harmonic (points (O ω)) (v₀ ω) ∧
    ∀ φ : PlaneTest, tsupport φ ⊆ points (O ω) → M₀ φ ω = ∫ z, v₀ ω z * φ z
  read : ∀ᵐ ω ∂P, ω ∈ D → ∀ z ∈ points (O ω), r (ω, z) = v₀ ω z - v₂ ω z

variable {k n : ℕ} {V : Ω → S10.Wall} {s : Side} {D : Set Ω} {A O : Ω → Window}
  {X M₀ M₂ : PlaneTest → Ω → ℝ} {v₀ v₂ : Ω → ℂ → ℝ} {r : Ω × ℂ → ℝ}

/-- The difference of the means in the chart. -/
def dr (k n : ℕ) (r : Ω × ℂ → ℝ) (p : Ω × ℂ) : ℝ := r (p.1, bk (rationalPoint k) (p.2 - lft n))

theorem measurable_dr (hr : Measurable r) : Measurable (dr k n r) := by
  have h : Measurable fun y : ℂ => bk (rationalPoint k) (y - lft n) := by
    unfold bk; fun_prop
  exact hr.comp (measurable_fst.prodMk (h.comp measurable_snd))

theorem Two.nested (T : Two k n 𝒢 𝒥 P V s D A O X M₀ M₂ v₀ v₂ r) :
    Nested 𝒢 𝒥 P (fun ω => up (lft n) (cut k D A ω)) (fun ω => up (lft n) (cut k D O ω))
      (dr k n r) := by
  intro δ hδ y
  set a : ℂ := rationalPoint k with ha
  by_cases hB : closedBall (y - lft n) δ ⊆ points hole
  swap
  · exact Or.inl fun ω h => hB ((P1187.free_ball hδ h).trans (cut_le_hole _ _ _ _))
  right
  obtain ⟨χ, hχ, hsupp⟩ := exists_bump hδ hB
  set φ : PlaneTest := pull a χ with hφ
  have hK := φ.hasCompactSupport.isCompact
  have h𝒢 : 𝒢 ≤ mΩ := T.le1.trans T.le2
  have gr : ∀ {𝒜 : MeasurableSpace Ω} {O : Ω → Window}, Measurable[𝒜] O →
      Measurable[𝒜] fun ω => greenCov (points (O ω)) φ φ := fun hO => measurable_green hO φ
  set E₂ : Set Ω := D ∩ {ω | tsupport φ ⊆ points (A ω)} with hE2
  set E₀ : Set Ω := D ∩ {ω | tsupport φ ⊆ points (O ω)} with hE0
  have m2 : MeasurableSet[𝒢] E₂ := T.mD.inter (T.mA (Lib.N2_3.measurableSet_subset_window hK))
  have m0 : MeasurableSet[𝒥] E₀ :=
    (T.le1 _ T.mD).inter (T.mO (Lib.N2_3.measurableSet_subset_window hK))
  have n2 : ∀ᵐ ω ∂P, ω ∈ E₂ → 0 ≤ greenCov (points (A ω)) φ φ := by
    filter_upwards [T.geo] with ω h hω
    obtain ⟨a1, -, -, a4⟩ := h hω.1
    exact green_nonneg a1 s a4 φ (hω.2.trans a4)
  have n0 : ∀ᵐ ω ∂P, ω ∈ E₀ → 0 ≤ greenCov (points (O ω)) φ φ := by
    filter_upwards [T.geo] with ω h hω
    obtain ⟨a1, -, a3, a4⟩ := h hω.1
    exact green_nonneg a1 s (a3.trans a4) φ (hω.2.trans (a3.trans a4))
  refine ⟨E₀.indicator (X φ), E₂.indicator (X φ), E₀.indicator (M₀ φ), E₂.indicator (M₂ φ),
    E₀.indicator (fun ω => max (greenCov (points (O ω)) φ φ) 0),
    E₂.indicator (fun ω => max (greenCov (points (A ω)) φ φ) 0),
    (T.mX φ).indicator (T.le2 _ m0), (T.mX φ).indicator (h𝒢 _ m2),
    P1187.condGauss_of_scalar h𝒢 m2 (T.mX φ) (T.m2 φ) (gr T.mA) n2 (T.own φ),
    P1187.condGauss_of_scalar T.le2 m0 (T.mX φ) (T.m0 φ) (gr T.mO) n0 (T.joint φ), ?_⟩
  filter_upwards [T.geo, T.mean2, T.mean0, T.read, n0, n2] with ω hg hm2 hm0 hr n0 n2 hF
  have hball := P1187.free_ball hδ hF
  have hy : δ < y.im := by have := hF.1; linarith
  have hD : ω ∈ D := by
    by_contra h
    have := hball (mem_closedBall_self hδ.le)
    rw [cut, ite_eq_right h] at this
    exact this.elim
  have eA : cut k D A ω = ch a (A ω) := ite_eq_left hD
  have eO : cut k D O ω = ch a (O ω) := ite_eq_left hD
  obtain ⟨hW, hds, hOA, hAS⟩ := hg hD
  rw [eO] at hball
  have hballA := hball.trans (ch_mono a hOA)
  have hAd : ch a (A ω) ≤ dsk n := (ch_side a hW hAS).trans hds
  have hs : tsupport φ ⊆ points (O ω) := support_pull (match_ch a _) (hsupp.trans hball)
  have hω0 : ω ∈ E₀ := ⟨hD, hs⟩
  have hω2 : ω ∈ E₂ := ⟨hD, hs.trans hOA⟩
  have haA : a ∉ points (A ω) := fun h => off_of_dsk hW hds (by
    have := hAS h
    change a ∈ points _ at this
    rwa [P206.points_side] at this)
  simp only [indicator_of_mem hω0, indicator_of_mem hω2, max_eq_left (n0 hω0),
    max_eq_left (n2 hω2)]
  refine ⟨trivial, ?_, ?_⟩
  · rw [(hm0 hD).2 φ hs, (hm2 hD).2 φ hω2.2, read_pull (hm0 hD).1 hδ hball hχ,
      read_pull (hm2 hD).1 hδ hballA hχ, dr,
      hr hD _ (mem_ch.1 (hball (mem_closedBall_self hδ.le))).2]
  · have hbd := hballA.trans hAd
    rw [hφ, green_pull (match_ch a _) haA, green_pull (match_ch a _) fun h => haA (hOA h), eA, eO,
      green_bump hAd hδ hy hbd hχ, green_bump ((ch_mono a hOA).trans hAd) hδ hy hbd hχ, P25.rd,
      ← sub_div]

end CriticalFK.P1372
