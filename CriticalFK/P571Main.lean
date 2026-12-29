import CriticalFK.P571Actual
import CriticalFK.P571Germ
import CriticalFK.P571Transfer
import CriticalFK.P571Codes
import CriticalFK.P571Tangent
import CriticalFK.P345Quantile
import Mathlib.MeasureTheory.Measure.Support

/-! P571: tangent families of the limiting flow, p.147, and the three theorems. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.I01

variable {Ω : Type} [MeasurableSpace Ω]

instance roundArea_sigmaFinite : SigmaFinite S15.roundArea := by
  have h1 : SigmaFinite ((volume : Measure ℂ).withDensity fun z => ENNReal.ofReal (ST2.ground z)) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  exact P30.isOpenEmbedding_pt.measurableEmbedding.sigmaFinite_map

theorem plane_val {w : ℂ} (h : ‖w‖ < 32) : planeExtension 32 (pt w) = w :=
  P500.PlaneExtensionExists_of 32 w h.le

theorem norm_of_ball {w : ℂ} (h : w ∈ Metric.ball (10 : ℂ) 4) : ‖w‖ < 32 := by
  have h1 := norm_add_le (w - 10) 10
  rw [sub_add_cancel] at h1
  have h2 := Metric.mem_ball.1 h
  rw [dist_eq_norm] at h2
  have h3 : ‖(10 : ℂ)‖ = 10 := by norm_num
  linarith

/-- In the chart domain the placed curve is the image of the projected one. -/
theorem placed_eq (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) {y : ST1.Sphere}
    (h : y ∈ (rawChartReaders x 32).chartDomain j ω) :
    (primaryCoordinate x.primary ω j).symm y = pt ((rawChartReaders x 32).project j ω y) := by
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := h
  change _ = pt (planeExtension 32 ((primaryCoordinate x.primary ω j).symm _))
  rw [Homeomorph.symm_apply_apply, plane_val (by simpa using hw)]

/-- The points of a directional tube in the test disk. -/
def tubeSet (θ s : ℝ) (z : ℂ) : Set ℂ :=
  Metric.ball 10 4 ∩ {w | |(coord θ z w).im| < s / 4 ∧ |(coord θ z w).re| < 3 * s}

theorem isOpen_tubeSet (θ s : ℝ) (z : ℂ) : IsOpen (tubeSet θ s z) :=
  Metric.isOpen_ball.inter ((isOpen_tube θ s).preimage (continuous_id.sub continuous_const))

theorem continuous_re (θ : ℝ) (z : ℂ) : Continuous fun w => (coord θ z w).re := by
  unfold coord; fun_prop

/-- **Finite directional cost** from one passage of a curve in the support of the limiting flow. -/
theorem cost_finite {x : RawSurfaceData Ω} {ε : ℝ} {ω : Ω} {c C a : ℝ}
    (hsm : ω ∈ S15.smallMeasurements (rawPrototype x) ε)
    (hF : FlowData S15.roundArea (fun n => (rawChartReaders x 32).project (smallIndex x ε ω n) ω)
      (fun n => (rawChartReaders x 32).chartDomain (smallIndex x ε ω n) ω)
      (fun n => (rawPrototype x).quantile ε (smallIndex x ε ω n))
      (fun n => finiteRawFlow x (smallIndex x ε ω n) ω) c C a)
    (hEL : ∀ q k, Tendsto (fun j => (rawVariationalArray x ω).value j q k /
        ENNReal.ofReal ((rawPrototype x).quantile ε j)) atTop
      (𝓝 (liminf (fun j => (rawVariationalArray x ω).value j q k /
        ENNReal.ofReal ((rawPrototype x).quantile ε j)) atTop)))
    {r : ℕ → ℕ} (hr : StrictMono r) {Q : Measure (S15.Curve ℂ)}
    (hQ : S09.FiniteWeakly (fun j => clocked
      (fun n => (rawChartReaders x 32).project (smallIndex x ε ω n) ω)
      (fun n => finiteRawFlow x (smallIndex x ε ω n) ω) (r j)) Q)
    {γ : S15.Curve ℂ} (hγ : γ ∈ Q.support) (hK : range γ ⊆ Metric.closedBall 10 3)
    {θ : ℝ} {z : ℂ} {k : ℕ} {t₁ t₂ : S15.Time} (ht : t₁ < t₂)
    (h1 : ∀ t ∈ Icc t₁ t₂, |(coord θ z (γ t)).im| < (2 : ℝ) ^ (-(k : ℤ)) / 4 ∧
      |(coord θ z (γ t)).re| < 3 * (2 : ℝ) ^ (-(k : ℤ)))
    (h2 : (coord θ z (γ t₁)).re < -(2 : ℝ) ^ (-(k : ℤ)))
    (h3 : (2 : ℝ) ^ (-(k : ℤ)) < (coord θ z (γ t₂)).re) :
    rawDirectionalCost x ((rawPrototype x).quantile ε) 32 ω z θ k < ∞ := by
  set s : ℝ := (2 : ℝ) ^ (-(k : ℤ)) with hs
  have hpt : Continuous (pt : ℂ → ST1.Sphere) := P30.isOpenEmbedding_pt.continuous
  have hop : ∀ W : Set ℂ, IsOpen W → IsOpen ((pt : ℂ → ST1.Sphere) '' W) :=
    fun W hW => P30.isOpenEmbedding_pt.isOpenMap W hW
  have hinj : Function.Injective (pt : ℂ → ST1.Sphere) := P30.isOpenEmbedding_pt.injective
  -- the three codes
  obtain ⟨cd, k₁, hc1, hc2⟩ := exists_code (C := (fun t => pt (γ t)) '' Icc t₁ t₂)
    (U := pt '' tubeSet θ s z) (isCompact_Icc.image (hpt.comp γ.continuous))
    (hop _ (isOpen_tubeSet θ s z)) (by
      rintro _ ⟨t, htt, rfl⟩
      exact ⟨γ t, ⟨Metric.closedBall_subset_ball (by norm_num) (hK (mem_range_self t)), h1 t htt⟩, rfl⟩)
  obtain ⟨cd₀, k₂, hd1, hd2⟩ := exists_code (C := {pt (γ t₁)})
    (U := pt '' {w | (coord θ z w).re < -s}) isCompact_singleton
    (hop _ (isOpen_lt (continuous_re θ z) continuous_const)) (by
      rw [singleton_subset_iff]; exact ⟨γ t₁, h2, rfl⟩)
  obtain ⟨cd₁, k₃, he1, he2⟩ := exists_code (C := {pt (γ t₂)})
    (U := pt '' {w | s < (coord θ z w).re}) isCompact_singleton
    (hop _ (isOpen_lt continuous_const (continuous_re θ z))) (by
      rw [singleton_subset_iff]; exact ⟨γ t₂, h3, rfl⟩)
  set κ := max k₁ (max k₂ k₃)
  have hc3 := hc2 κ (le_max_left _ _)
  have hd3 := hd2 κ ((le_max_left _ _).trans (le_max_right _ _))
  have he3 := he2 κ ((le_max_right _ _).trans (le_max_right _ _))
  have hslack : (0 : ℝ) ≤ 1 / ((κ : ℝ) + 1) := by positivity
  set q := portTest cd₀ cd₁ cd
  -- the flows cross the test family along the small indices
  let O : Set (S15.Curve ℂ) := {β | MapsTo β (Icc t₁ t₂) (pt ⁻¹' region cd 0)} ∩
    ({β | β t₁ ∈ pt ⁻¹' region cd₀ 0} ∩ {β | β t₂ ∈ pt ⁻¹' region cd₁ 0})
  have hO : IsOpen O := by
    refine (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
      ((region_open _ _).preimage hpt)).inter (IsOpen.inter ?_ ?_)
    · exact ((region_open _ _).preimage hpt).preimage (ContinuousEvalConst.continuous_eval_const _)
    · exact ((region_open _ _).preimage hpt).preimage (ContinuousEvalConst.continuous_eval_const _)
  have hγO : γ ∈ O := ⟨fun t htt => hc1 ⟨t, htt, rfl⟩, hd1 rfl, he1 rfl⟩
  have hQO : 0 < Q O := (Measure.mem_support_iff_forall γ).1 hγ O (hO.mem_nhds hγO)
  obtain ⟨K, hKt, hKb⟩ := transfer hF hQ hO hQO
    (F := fun n => rawBufferedFamily x ω (smallIndex x ε ω n) q κ) (by
      intro n γ' hD hβ
      set j := smallIndex x ε ω n
      obtain ⟨f, hf, -, -, he⟩ := P328.retime_spec (((rawChartReaders x 32).project j ω).comp γ')
      obtain ⟨hβ1, hβ2, hβ3⟩ := hβ
      let g : C(S15.Time, S15.Time) := (⟨f, f.continuous⟩ : C(S15.Time, S15.Time)).comp (seg t₁ t₂)
      have hg : Monotone g := hf.monotone.comp (seg_mono ht.le)
      have hval : ∀ t, rawPlacedCurve x ω j (γ'.comp g) t =
          pt (S15.retimedPath (((rawChartReaders x 32).project j ω).comp γ') (seg t₁ t₂ t)) := by
        intro t
        rw [he]
        exact placed_eq x ω j (hD (mem_range_self _))
      refine ⟨γ'.comp g, accepts_of ?_ ?_ fun t => ?_, P30.arcMeasure_comp_le γ' g (Or.inl hg)⟩
      · rw [hval, seg_zero ht.le]; exact region_mono _ hslack hβ2
      · rw [hval, seg_one ht.le]; exact region_mono _ hslack hβ3
      · rw [hval]; exact region_mono _ hslack (hβ1 (seg_mem ht.le t)))
  have hlim := (hEL q κ).comp ((smallIndex_strictMono hsm).comp hr).tendsto_atTop
  have hLK := le_of_tendsto hlim hKb
  -- every curve of the test family makes the directional passage
  have hmand : ∀ j, S15.extremalLength S15.roundArea
      {γ : S15.Curve ST1.Sphere | range γ ⊆ (rawChartReaders x 32).chartDomain j ω ∧
        ((rawChartReaders x 32).project j ω).comp γ ∈ S15.directionalFamily z θ s} ≤
      (rawVariationalArray x ω).value j q κ := by
    intro j
    refine P30.comparison' _ fun γ' hγ' => ?_
    obtain ⟨u₁, u₂, hu, a1, a2, a3⟩ := of_accepts hγ'
    have hw : ∀ t, ∃ w ∈ tubeSet θ s z, pt w = (primaryCoordinate x.primary ω j).symm (γ' t) :=
      fun t => hc3 (a3 t)
    have hdom : ∀ t, γ' t ∈ (rawChartReaders x 32).chartDomain j ω := by
      intro t
      obtain ⟨w, hw1, hw2⟩ := hw t
      refine ⟨pt w, ⟨w, by simpa using norm_of_ball hw1.1, rfl⟩, ?_⟩
      rw [hw2, Homeomorph.apply_symm_apply]
    have hval : ∀ t, pt ((rawChartReaders x 32).project j ω (γ' t)) =
        (primaryCoordinate x.primary ω j).symm (γ' t) := fun t => (placed_eq x ω j (hdom t)).symm
    refine ⟨γ'.comp (seg u₁ u₂), ⟨?_, fun t => ?_, Or.inl ⟨?_, ?_⟩⟩,
      seg u₁ u₂, Or.inl (seg_mono hu.le), rfl⟩
    · rintro _ ⟨t, rfl⟩; exact hdom _
    · obtain ⟨w, hw1, hw2⟩ := hw (seg u₁ u₂ t)
      have e : (rawChartReaders x 32).project j ω (γ' (seg u₁ u₂ t)) = w :=
        hinj ((hval _).trans hw2.symm)
      have := hw1.2
      rw [← e] at this; exact this
    · obtain ⟨w, hw1, hw2⟩ := hd3 a1
      have e : (rawChartReaders x 32).project j ω (γ' u₁) = w := hinj ((hval _).trans hw2.symm)
      change (coord θ z ((rawChartReaders x 32).project j ω (γ' (seg u₁ u₂ _)))).re < -s
      rw [seg_zero hu.le, e]; exact hw1
    · obtain ⟨w, hw1, hw2⟩ := he3 a2
      have e : (rawChartReaders x 32).project j ω (γ' u₂) = w := hinj ((hval _).trans hw2.symm)
      change s < (coord θ z ((rawChartReaders x 32).project j ω (γ' (seg u₁ u₂ _)))).re
      rw [seg_one hu.le, e]; exact hw1
  refine lt_of_le_of_lt ?_ (hLK.trans_lt hKt)
  rw [← (hEL q κ).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun j => ENNReal.div_le_div_right (hmand j) _)

theorem tangentAxis_encode (q : ℚ) : tangentAxis (Encodable.encode q) = q := by
  simp [tangentAxis]

/-- **Tangent germs on a set of positive area.** -/
theorem positive_area {x : RawSurfaceData Ω} {ε : ℝ} {ω : Ω} {c C a : ℝ}
    (hsm : ω ∈ S15.smallMeasurements (rawPrototype x) ε)
    (hF : FlowData S15.roundArea (fun n => (rawChartReaders x 32).project (smallIndex x ε ω n) ω)
      (fun n => (rawChartReaders x 32).chartDomain (smallIndex x ε ω n) ω)
      (fun n => (rawPrototype x).quantile ε (smallIndex x ε ω n))
      (fun n => finiteRawFlow x (smallIndex x ε ω n) ω) c C a)
    (hEL : ∀ q k, Tendsto (fun j => (rawVariationalArray x ω).value j q k /
        ENNReal.ofReal ((rawPrototype x).quantile ε j)) atTop
      (𝓝 (liminf (fun j => (rawVariationalArray x ω).value j q k /
        ENNReal.ofReal ((rawPrototype x).quantile ε j)) atTop))) :
    0 < volume {z | z ∈ prototypeCompact ∧ ∃ i, S15.DirectionalGerm
      (rawDirectionalCost x ((rawPrototype x).quantile ε) 32 ω) z (tangentAxis i)} := by
  set S := {z | z ∈ prototypeCompact ∧ ∃ i, S15.DirectionalGerm
      (rawDirectionalCost x ((rawPrototype x).quantile ε) 32 ω) z (tangentAxis i)} with hS
  obtain ⟨r, Q, hr, hQ⟩ := cluster hF
  have hflow := flowIn_limit (fun j => flowIn_clocked hF (r j)) hQ
  have := hflow.1
  obtain ⟨-, -, -, -, hac, -, hrect⟩ := occupation hF hr hQ
  by_contra h0
  have h0' : volume S = 0 := by simpa using h0
  set T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : S15.traffic Q T = 0 := hac (by rw [measure_toMeasurable, h0'])
  have hm := P30.aemeasurable_arcMeasure Q hrect
  rw [S15.traffic, Measure.bind_apply hT hm,
    lintegral_eq_zero_iff' (f := fun γ => S15.arcMeasure γ T)
      ((Measure.measurable_coe hT).comp_aemeasurable hm)] at hT0
  have hset := (mem_ae_iff_prob_eq_one
    (P327.closed_flow_set (K := Metric.closedBall 10 3) Metric.isClosed_closedBall 1).measurableSet).2
    hflow.2
  have hsupp : ∀ᵐ γ ∂Q, γ ∈ Q.support := Measure.support_mem_ae
  obtain ⟨γ, ⟨hγ0, hγr⟩, hγs, hγK, hγd⟩ := ((hT0.and hrect).and (hsupp.and hset)).exists
  have hTc : S15.arcMeasure γ Tᶜ ≠ 0 := by
    intro h
    have h1 := measure_add_measure_compl hT (μ := S15.arcMeasure γ)
    rw [h, show S15.arcMeasure γ T = 0 from hγ0, add_zero, P30.arcMeasure_univ_eq] at h1
    have h2 := eVariationOn.edist_le γ (mem_univ (⟨0, by norm_num⟩ : S15.Time))
      (mem_univ (⟨1, by norm_num⟩ : S15.Time))
    rw [← h1, nonpos_iff_eq_zero, edist_eq_zero] at h2
    rw [h2, dist_self] at hγd
    exact absurd hγd (by norm_num)
  obtain ⟨Φ, f, u, v, hΦ, hγf, hu, hv, hd, hfu⟩ := tangent_point hγr hT.compl hTc
  obtain ⟨q, s₀, hs₀, hpass⟩ := passage hΦ hγf hu hv hd
  apply hfu
  refine subset_toMeasurable _ _ ⟨?_, Encodable.encode q, ?_⟩
  · obtain ⟨t, htu⟩ := Φ.surjective ⟨u, hu.1.le, hu.2.le⟩
    have : γ t = f u := by rw [hγf, htu]
    rw [← this]; exact hγK (mem_range_self t)
  · rw [tangentAxis_encode]
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hs₀ (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k₀, fun k hk => ?_⟩
    have e : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    obtain ⟨t₁, t₂, ht, h1, h2, h3⟩ := hpass ((2 : ℝ) ^ (-(k : ℤ))) (by positivity) (by
      rw [e]; exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hk₀)
    exact cost_finite hsm hF hEL hr hQ hγs hγK ht h1 h2 h3

theorem tangent_of (h2 : I01.D8_3_prototype_realized) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1/4) (hx : IsRecordExtraction x ε) (h : GoodFlows x ε) :
    S15.U8_5_tangent (rawPrototype x) ε prototypeCompact tangentAxis
      (rawDirectionalCost x ((rawPrototype x).quantile ε) 32) := by
  have hmeas := fun i => germ_measurable x hx.1.2.1 ((rawPrototype x).quantile ε) 32 (tangentAxis i)
  obtain ⟨c, C, a, h⟩ := h
  have hae : ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
      0 < volume {z | z ∈ prototypeCompact ∧ ∃ i, S15.DirectionalGerm
        (rawDirectionalCost x ((rawPrototype x).quantile ε) 32 ω) z (tangentAxis i)} := by
    filter_upwards [h, ae_restrict_of_ae ((law_ac x).ae_le hx.2.2.2.1.2)] with ω hω hE
    exact positive_area hω.1 hω.2 hE
  refine ⟨hmeas, hae, ?_⟩
  obtain ⟨hp, hZ, -⟩ := h2 Ω x hx.1
  have hpos : 0 < (rawPrototype x).law (S15.smallMeasurements (rawPrototype x) ε) := by
    have h4 := ((P345.D8_3_quantile_of Ω (rawPrototype x).law (rawPrototype x).measurement
      (fun j => (hZ j).1) (fun j => (hZ j).2)).2.2 ε hε hε1).2
    exact (ENNReal.ofReal_pos.2 (by linarith)).trans_le h4
  by_contra hno
  push Not at hno
  have h5 : ∀ᵐ ω ∂(rawPrototype x).law, ∀ i, (volume.restrict prototypeCompact)
      {z | S15.DirectionalGerm (rawDirectionalCost x ((rawPrototype x).quantile ε) 32 ω) z
        (tangentAxis i)} = 0 := by
    rw [ae_all_iff]
    intro i
    exact Measure.measure_ae_null_of_prod_null (le_antisymm (hno i) zero_le)
  have hne : (ae ((rawPrototype x).law.restrict
      (S15.smallMeasurements (rawPrototype x) ε))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]; exact hpos.ne'
  obtain ⟨ω, h6, h7⟩ := (hae.and (ae_restrict_of_ae h5)).exists
  refine h6.ne' ?_
  have h8 := measure_iUnion_null h7
  rw [Measure.restrict_apply' (show MeasurableSet prototypeCompact from
    Metric.isClosed_closedBall.measurableSet)] at h8
  refine measure_mono_null ?_ h8
  rintro z ⟨hz, i, hi⟩
  exact ⟨mem_iUnion.2 ⟨i, hi⟩, hz⟩

/-- **U8.5-tangent, p.147, at record scales.** -/
theorem U8_5_tangent_repaired_of (h1 : CriticalFK.I01.U8_5_advance_actual)
    (h2 : CriticalFK.I01.D8_3_prototype_realized) (h3 : CriticalFK.I01.RawFlowRealization) :
    CriticalFK.I01.U8_5_tangent_repaired := fun _ _ _ _ hy =>
  ⟨threshold h1 hy, threshold_pos h1 hy, threshold_lt h1 hy, fun n hn =>
    tangent_of h2 (hy.1.1 n) (hn.trans (threshold_lt h1 hy)) (hy.row n) (ae_flowData h1 h2 h3 hy hn)⟩

end CriticalFK.P571

example (h1 : CriticalFK.I01.U8_5_advance_actual) (h2 : CriticalFK.I01.D8_3_prototype_realized)
    (h3 : CriticalFK.I01.RawFlowRealization) : CriticalFK.I01.U8_5_tight_repaired ∧
    CriticalFK.I01.U8_5_occupation_repaired ∧ CriticalFK.I01.U8_5_tangent_repaired :=
  ⟨CriticalFK.P571.U8_5_tight_repaired_of h1 h2 h3,
    CriticalFK.P571.U8_5_occupation_repaired_of h1 h2 h3,
    CriticalFK.P571.U8_5_tangent_repaired_of h1 h2 h3⟩

#print axioms CriticalFK.P571.U8_5_tight_repaired_of
#print axioms CriticalFK.P571.U8_5_occupation_repaired_of
#print axioms CriticalFK.P571.U8_5_tangent_repaired_of
