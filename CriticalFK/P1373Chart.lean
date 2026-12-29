import CriticalFK.P1249

/-! P1373: the countably many charts `w ↦ 1/w + a` for a random WINDOW (not a side of a
wall). The origin of the chart is always left out, so no point is added at the pole. The
Gaussian input `P1187.Nested` for two nested records with harmonic means. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1373
open S10 P801 P1209
open P1183 (bk bk_inv bk_ne)
open P25 (Fr rd covJ)
open P1074 (ScalarLawOn)
open P1187 (up Lifts Nested)

/-- The window `S` in the chart `a`, without the origin. -/
def img (a : ℂ) (S : Window) : Window :=
  ⟨{w | w ≠ 0 ∧ bk a w ∈ points S}, by
    have hc : ContinuousOn (bk a) {0}ᶜ := fun w hw =>
      ((continuousAt_inv₀ hw).add continuousAt_const).continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_compl_singleton S.isOpen⟩

theorem mem_img {a : ℂ} {S : Window} {w : ℂ} :
    w ∈ points (img a S) ↔ w ≠ 0 ∧ bk a w ∈ points S := Iff.rfl

theorem match_img (a : ℂ) (S : Window) : Match a S (img a S) := fun _ hw =>
  ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

theorem img_mono (a : ℂ) {S T : Window} (h : S ≤ T) : img a S ≤ img a T :=
  fun _ hw => ⟨hw.1, h hw.2⟩

theorem measurable_img (a : ℂ) : Measurable (img a) := by
  refine P201.meas_win_iff fun n => ?_
  by_cases h0 : (0 : ℂ) ∈ (P201.bl n : Set ℂ)
  · have : {S : Window | (P201.bl n : Set ℂ) ⊆ points (img a S)} = ∅ :=
      eq_empty_of_forall_notMem fun S hS => (hS h0).1 rfl
    rw [this]; exact MeasurableSet.empty
  · have hc : ContinuousOn (fun z : ℂ => (z - a)⁻¹) {a}ᶜ := fun z hz =>
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz)).continuousWithinAt
    have ho := hc.isOpen_inter_preimage isOpen_compl_singleton (P201.bl n).isOpen
    convert P201.meas_sub ho using 1
    ext S
    constructor
    · intro h z hz
      have := (h hz.2).2
      rwa [bk_inv] at this
    · intro h w hw
      have hw0 : w ≠ 0 := fun k => h0 (k ▸ hw)
      refine ⟨hw0, h ⟨bk_ne a hw0, ?_⟩⟩
      show (bk a w - a)⁻¹ ∈ (P201.bl n : Set ℂ)
      rwa [bk, add_sub_cancel_right, inv_inv]

/-- A window which is bounded in the chart `a` does not contain `a`. -/
theorem off_of_img {n : ℕ} {a : ℂ} {S : Window} (h : img a S ≤ dsk n) : a ∉ points S := by
  intro ha
  have hc : Tendsto (fun w : ℂ => w + a) (𝓝[≠] 0) (𝓝 a) := by
    have : Tendsto (fun w : ℂ => w + a) (𝓝 0) (𝓝 (0 + a)) :=
      (continuous_id.add continuous_const).tendsto 0
    rw [zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ w : ℂ in 𝓝[≠] 0, (n : ℝ) < ‖w⁻¹‖ :=
    (tendsto_norm_inv_nhdsNE_zero_atTop).eventually_gt_atTop _
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ :=
    (((hc.eventually (S.isOpen.mem_nhds ha)).and h2).and self_mem_nhdsWithin).exists
  have h6 : w⁻¹ ∈ points (img a S) := ⟨inv_ne_zero h5, by rw [bk, inv_inv]; exact h3⟩
  have h7 : ‖w⁻¹‖ < n := by simpa [dsk] using h h6
  exact lt_asymm h4 h7

variable {Ω : Type}

/-- The own window in the chart `(k, n)`; empty if it is not contained in the disc. -/
def WA (k n : ℕ) (S : Ω → Window) (ω : Ω) : Window :=
  if img (rationalPoint k) (S ω) ≤ dsk n then img (rationalPoint k) (S ω) else ⊥

/-- The finer window in the chart `(k, n)`. -/
def WC (k n : ℕ) (G : Set Ω) (S O : Ω → Window) (ω : Ω) : Window :=
  if ω ∈ G ∧ img (rationalPoint k) (S ω) ≤ dsk n then img (rationalPoint k) (O ω) else ⊥

/-- The difference of the two means in the chart `(k, n)`. -/
def dif (k n : ℕ) (r₂ r : Ω × ℂ → ℝ) (p : Ω × ℂ) : ℝ :=
  r (p.1, bk (rationalPoint k) (p.2 - lft n)) - r₂ (p.1, bk (rationalPoint k) (p.2 - lft n))

theorem measurable_WA {𝒜 : MeasurableSpace Ω} (k n : ℕ) {S : Ω → Window}
    (hS : Measurable[𝒜] S) : Measurable[𝒜] (WA k n S) := by
  have h : Measurable[𝒜] fun ω => img (rationalPoint k) (S ω) := (measurable_img _).comp hS
  exact Measurable.ite (h (Lib.N25_1.measurableSet_le_window (dsk n))) h measurable_const

theorem measurable_WC {𝒜 : MeasurableSpace Ω} (k n : ℕ) {G : Set Ω} {S O : Ω → Window}
    (hG : MeasurableSet[𝒜] G) (hS : Measurable[𝒜] S) (hO : Measurable[𝒜] O) :
    Measurable[𝒜] (WC k n G S O) := by
  have h : Measurable[𝒜] fun ω => img (rationalPoint k) (S ω) := (measurable_img _).comp hS
  have h' : Measurable[𝒜] fun ω => img (rationalPoint k) (O ω) := (measurable_img _).comp hO
  exact Measurable.ite (hG.inter (h (Lib.N25_1.measurableSet_le_window (dsk n)))) h'
    measurable_const

theorem measurable_dif [MeasurableSpace Ω] (k n : ℕ) {r₂ r : Ω × ℂ → ℝ} (hr₂ : Measurable r₂)
    (hr : Measurable r) : Measurable (dif k n r₂ r) := by
  have h : Measurable fun y : ℂ => bk (rationalPoint k) (y - lft n) := by
    unfold bk; fun_prop
  have h' : Measurable fun p : Ω × ℂ => (p.1, bk (rationalPoint k) (p.2 - lft n)) :=
    measurable_fst.prodMk (h.comp measurable_snd)
  exact (hr.comp h').sub (hr₂.comp h')

/-- `v` is the harmonic density of `M` in `O`, and `r` reads it. -/
def Rep (O : Window) (M : PlaneTest → ℝ) (v r : ℂ → ℝ) : Prop :=
  Harmonic (points O) v ∧ (∀ φ : PlaneTest, tsupport φ ⊆ points O → M φ = ∫ z, v z * φ z) ∧
    ∀ z ∈ points O, r z = v z

/-- Two nested records with windows `O ≤ S` and harmonic means. No wall occurs. -/
structure Dat (𝒢 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (S O : Ω → Window) (G : Set Ω) (X M₂ M : PlaneTest → Ω → ℝ)
    (v₂ v : Ω → ℂ → ℝ) (r₂ r : Ω × ℂ → ℝ) : Prop where
  le1 : 𝒢 ≤ 𝒥
  le2 : 𝒥 ≤ mΩ
  mS : Measurable[𝒢] S
  mO : Measurable[𝒥] O
  mG : MeasurableSet[𝒥] G
  adm : ∀ᵐ ω ∂P, LQGMetric.ZBAdmissible (S ω)
  sub : ∀ᵐ ω ∂P, ω ∈ G → O ω ≤ S ω
  mX : ∀ φ, Measurable (X φ)
  mM₂ : ∀ φ, Measurable[𝒢] (M₂ φ)
  mM : ∀ φ, Measurable[𝒥] (M φ)
  mr₂ : Measurable r₂
  mr : Measurable r
  own : ∀ φ : PlaneTest, ScalarLawOn 𝒢 P {ω | tsupport φ ⊆ points (S ω)}
    (X φ) (M₂ φ) (fun ω => greenCov (points (S ω)) φ φ)
  joint : ∀ φ : PlaneTest, ScalarLawOn 𝒥 P (G ∩ {ω | tsupport φ ⊆ points (O ω)})
    (X φ) (M φ) (fun ω => greenCov (points (O ω)) φ φ)
  mean₂ : ∀ᵐ ω ∂P, Rep (S ω) (fun φ => M₂ φ ω) (v₂ ω) (fun z => r₂ (ω, z))
  mean : ∀ᵐ ω ∂P, ω ∈ G → Rep (O ω) (fun φ => M φ ω) (v ω) (fun z => r (ω, z))

variable {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {S O : Ω → Window} {G : Set Ω} {X M₂ M : PlaneTest → Ω → ℝ}
  {v₂ v : Ω → ℂ → ℝ} {r₂ r : Ω × ℂ → ℝ}

theorem nested (D : Dat 𝒢 𝒥 P S O G X M₂ M v₂ v r₂ r) (k n : ℕ) :
    Nested 𝒢 𝒥 P (fun ω => up (lft n) (WA k n S ω)) (fun ω => up (lft n) (WC k n G S O ω))
      (dif k n r₂ r) := by
  intro δ hδ y
  set a : ℂ := rationalPoint k with ha
  by_cases hB : closedBall (y - lft n) δ ⊆ points hole
  swap
  · refine Or.inl fun ω h => hB ((P1187.free_ball hδ h).trans fun z hz => ?_)
    unfold WC at hz
    split_ifs at hz with hG
    · exact mem_hole.2 hz.1
    · exact hz.elim
  right
  set M₀ : ℝ := δ ^ 2 * bumpMass with hM
  have hM0 : M₀ ≠ 0 := by have := bumpMass_pos; positivity
  set β : Test hole := bumpTest (y - lft n) hδ hB with hβ
  have hβc : ⇑β = bumpFun (y - lft n) δ := coe_bumpTest _ _ _
  set χ : Test hole := M₀⁻¹ • β with hχ
  have hχc : ∀ z, χ z = M₀⁻¹ * bumpFun (y - lft n) δ z := fun z => by rw [← hβc]; rfl
  have hsupp : tsupport χ ⊆ closedBall (y - lft n) δ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hc
    exact hz (by
      rw [hχc, bumpFun_eq_zero hδ (not_le.1 fun k => hc (mem_closedBall.2 k)).le, mul_zero])
  set φ : PlaneTest := pull a χ with hφ
  have hK := φ.hasCompactSupport.isCompact
  have h𝒢 : 𝒢 ≤ mΩ := D.le1.trans D.le2
  have gr : ∀ {𝒜 : MeasurableSpace Ω} {O : Ω → Window}, Measurable[𝒜] O →
      Measurable[𝒜] fun ω => greenCov (points (O ω)) φ φ := fun hO =>
    Lib.N21_2Fin.measurable_greenCov_open (fun ω => (_ : Window).isOpen)
      (fun _ hK => hO (Lib.N2_3.measurableSet_subset_window hK)) φ φ
  set A : Set Ω := {ω | tsupport φ ⊆ points (S ω)} with hA
  set C : Set Ω := G ∩ {ω | tsupport φ ⊆ points (O ω)} with hC
  have mA : MeasurableSet[𝒢] A := D.mS (Lib.N2_3.measurableSet_subset_window hK)
  have mC : MeasurableSet[𝒥] C := D.mG.inter (D.mO (Lib.N2_3.measurableSet_subset_window hK))
  have n2 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ greenCov (points (S ω)) φ φ := by
    filter_upwards [D.adm] with ω h hω
    have hc : ⇑(asTest (S ω) φ) = ⇑φ := Lib.N2_3.coe_asTest φ hω
    have := Lib.N26_1Fin.greenCov_nonneg h le_rfl (asTest (S ω) φ)
    rwa [hc] at this
  have n0 : ∀ᵐ ω ∂P, ω ∈ C → 0 ≤ greenCov (points (O ω)) φ φ := by
    filter_upwards [D.adm, D.sub] with ω h h' hω
    have hc : ⇑(asTest (S ω) φ) = ⇑φ := Lib.N2_3.coe_asTest φ (hω.2.trans (h' hω.1))
    have := Lib.N26_1Fin.greenCov_nonneg h (h' hω.1) (asTest (S ω) φ)
    rwa [hc] at this
  refine ⟨C.indicator (X φ), A.indicator (X φ), C.indicator (M φ), A.indicator (M₂ φ),
    C.indicator (fun ω => max (greenCov (points (O ω)) φ φ) 0),
    A.indicator (fun ω => max (greenCov (points (S ω)) φ φ) 0),
    (D.mX φ).indicator (D.le2 _ mC), (D.mX φ).indicator (h𝒢 _ mA),
    P1187.condGauss_of_scalar h𝒢 mA (D.mX φ) (D.mM₂ φ) (gr D.mS) n2 (D.own φ),
    P1187.condGauss_of_scalar D.le2 mC (D.mX φ) (D.mM φ) (gr D.mO) n0 (D.joint φ), ?_⟩
  filter_upwards [D.sub, D.mean₂, D.mean, n0, n2] with ω hsub hm₂ hm n0 n2 hF
  have hball := P1187.free_ball hδ hF
  have hy : δ < y.im := by have := hF.1; linarith
  have hy0 : y - lft n ∈ points (WC k n G S O ω) := hball (mem_closedBall_self hδ.le)
  have hGL : ω ∈ G ∧ img a (S ω) ≤ dsk n := by
    by_contra h
    rw [WC, ite_eq_right h] at hy0
    exact hy0.elim
  obtain ⟨hG, hL⟩ := hGL
  have eA : WA k n S ω = img a (S ω) := ite_eq_left hL
  have eC : WC k n G S O ω = img a (O ω) := ite_eq_left ⟨hG, hL⟩
  have hOS := hsub hG
  rw [eC] at hball hy0
  have hs : tsupport φ ⊆ points (O ω) := support_pull (match_img a _) (hsupp.trans hball)
  have hωC : ω ∈ C := ⟨hG, hs⟩
  have hωA : ω ∈ A := hs.trans hOS
  have haS : a ∉ points (S ω) := off_of_img hL
  simp only [indicator_of_mem hωA, indicator_of_mem hωC, max_eq_left (n0 hωC),
    max_eq_left (n2 hωA)]
  -- the average of a harmonic density is its value at the centre
  have key : ∀ {f : ℂ → ℝ}, Harmonic (points (O ω)) f →
      ∫ z, f z * φ z = f (bk a (y - lft n)) := fun {f} hf => by
    rw [hφ, integral_pull]
    have h0 : Harmonic (points (img a (O ω))) (fun w => f (bk a w)) :=
      LQGMetric.harmonicOnNhd_comp_holo (O ω).isOpen (TopologicalSpace.Opens.isOpen _) hf
        (fun w hw => ((differentiableAt_inv hw.1).add_const a).differentiableWithinAt)
        fun w hw => hw.2
    have h1 := integral_mul_bumpFun_of_harmonic (TopologicalSpace.Opens.isOpen _) h0 hδ hball
    have h2 : (fun z => f (bk a z) * χ z) =
        fun z => M₀⁻¹ * (f (bk a z) * bumpFun (y - lft n) δ z) := by
      funext z; rw [hχc]; ring
    rw [h2, integral_const_mul, h1, ← hM]
    field_simp
  obtain ⟨m1, m2, m3⟩ := hm hG
  obtain ⟨p1, p2, p3⟩ := hm₂
  refine ⟨trivial, ?_, ?_⟩
  · have e1 := m2 φ hs
    have e2 := p2 φ hωA
    have e3 := m3 _ hy0.2
    have e4 := p3 _ (hOS hy0.2)
    simp only at e1 e2 e3 e4
    rw [e1, e2, key m1, key fun z hz => p1 z (hOS hz), dif, e3, e4]
  · have g : ∀ V : Window, V ≤ dsk n → greenCov (points V) χ χ =
        covJ δ hδ (up (lft n) V) y y / M₀ ^ 2 := fun V hV => by
      have hadm : LQGMetric.ZBAdmissible (dsk n) :=
        LQGMetric.zbAdmissible_of_isBounded isBounded_ball
      have hBd : closedBall (y - lft n) δ ⊆ points (dsk n) :=
        hball.trans fun _ h => hL (img_mono a hOS h)
      have e1 : ⇑χ = ⇑(M₀⁻¹ • (bumpTest (y - lft n) hδ hBd : Test (dsk n))) := by
        funext z; rw [hχc]; rfl
      rw [e1, P1131.greenCov_smul hadm hV, P1187.covJ_up (lifts_of_dsk hV) hδ hy rfl, inv_pow,
        div_eq_inv_mul]
      rfl
    rw [hφ, green_pull (match_img a _) haS, green_pull (match_img a _) fun h => haS (hOS h),
      eA, eC, g _ hL, g _ ((img_mono a hOS).trans hL), P25.rd, ← sub_div]

end CriticalFK.P1373
