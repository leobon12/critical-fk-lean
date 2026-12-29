import CriticalFK.P1433Polar
import CriticalFK.P1433Swap
import CriticalFK.P545Plan

/-! P1433: `P545.Gap2`, without hypotheses. A smooth change with compact support keeps the null sets of the field of
the sphere with its marks at 0, 1, ∞ and a Gaussian height; it may be nonzero at the marks 0 and 1. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1433
open S01 ST2 MoT.S03S2 P54

abbrev stateLaw : Measure (State × ℝ) := (Pcrit : Measure State).prod (gaussianReal 0 1)

/-- The field with its height and a change r. -/
def moved (r : ℂ → ℝ) (p : State × ℝ) : PlaneField := shift (localField 2 p.1.1) p.2 + regular ⊤ r

theorem measurable_plane_shift {P : Type*} [MeasurableSpace P] {f : P → PlaneField} {c : P → ℝ} (hf : Measurable f)
    (hc : Measurable c) : Measurable fun p => shift (f p) (c p) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [MoT.S03F1.shift_eval]
  exact (LQGMetric.measurable_distOn_iff.1 hf φ).add (hc.mul measurable_const)

theorem measurable_moved (r : ℂ → ℝ) : Measurable (moved r) :=
  (Lib.N25_2.measurable_add_fld _).comp (measurable_plane_shift
    ((P11.measurable_localField 2).comp (continuous_fst.measurable.comp measurable_fst)) measurable_snd)

theorem moved_zero (p : State × ℝ) : moved (fun _ => 0) p = shift (localField 2 p.1.1) p.2 := by
  unfold moved; rw [Lib.N25_2.regular_zero, add_zero]

/-- The field of the state is the charged field of the cylinder sample. -/
theorem sample_field : ∀ᵐ p ∂planeSampleLaw, restrictField deletedPlane (localField 2 (endMarkedState (p.1, pt p.2)).1) =
    chargedCylinder 2 (normalizedSampleField p) := by
  filter_upwards [planeSampleLaw_ae_shape P266.limit_law.1 critical_round_rep,
    planeSampleLaw_nonzero P266.limit_law.1 l22] with p hp hz
  rw [endMarked_localField hz hp, charged_mul hz, normalizedSampleField, mulField_eq _ hz]

theorem ends : S01.P2_6_ends := P46.compact_chart_end_law P266.limit_law.1

/-- Null sets on the plane and off 0 agree. -/
theorem plane_iff {N : Set PlaneField} (_hN : MeasurableSet N) {N' : Set CylinderField} (hN' : MeasurableSet N')
    (h : ∀ H : HMinusOne, restrictField deletedPlane (localField 2 H) ∈ N' ↔ localField 2 H ∈ N) {r : ℂ → ℝ}
    (hr : Continuous r) (hb : ∃ C : ℝ, ∀ z, |r z| ≤ C) :
    (∀ᵐ p ∂stateLaw, moved r p ∈ N) ↔ ∀ᵐ k ∂markedLaw, chargedCylinder 2 k + regular deletedPlane r ∈ N' := by
  let Z : State × ℝ → CylinderField := fun p => restrictField deletedPlane (moved r p)
  have hZ : Measurable Z := (Lib.N2_3R.measurable_restrictField le_top).comp (measurable_moved r)
  have e1 : ∀ p, moved r p ∈ N ↔ Z p ∈ N' := by
    intro p
    obtain ⟨K1, h1⟩ := P11.localField_shift 2 p.1.1 p.2
    obtain ⟨K, h2⟩ := localField_add K1 hr hb
    rw [h1] at h2
    change moved r p ∈ N ↔ restrictField deletedPlane (moved r p) ∈ N'
    rw [show moved r p = localField 2 K from h2.symm]
    exact (h K).symm
  have hZe : ∀ s c, Z (s, c) = shift (restrictField deletedPlane (localField 2 s.1)) c + regular deletedPlane r := by
    intro s c
    change restrictField deletedPlane (localField 2 s.1 + regular ⊤ (fun _ => c) + regular ⊤ r) = _
    rw [rest_add le_top, rest_add le_top, rest_reg le_top (continuous_const.locallyIntegrable.locallyIntegrableOn _),
      rest_reg le_top (hr.locallyIntegrable.locallyIntegrableOn _)]
    rfl
  have mZ : MeasurableSet {p | Z p ∈ N'} := hZ hN'
  let st : ShapeSample × ℂ → State := fun p => endMarkedState (p.1, pt p.2)
  have hlaw : planeSampleLaw.map st = (Pcrit : Measure State) := planeSample_state_law ends
  have hst : AEMeasurable st planeSampleLaw := (planeSampleLaw_map_sphere.symm ▸ ends.2.1).comp_measurable
    (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))
  have mm : MeasurableSet {s : State | ∀ᵐ c ∂gaussianReal 0 1, Z (s, c) ∈ N'} := measurableSet_ae (gaussianReal 0 1) mZ
  let Y : (ShapeSample × ℂ) × ℝ → CylinderField := fun p =>
    chargedCylinder 2 (shift (normalizedSampleField p.1) p.2) + regular deletedPlane r
  have hch : Measurable fun k : CylinderField => chargedCylinder 2 k + regular deletedPlane r := by
    have e : (fun k : CylinderField => chargedCylinder 2 k + regular deletedPlane r) =
        fun k => k + (-regular deletedPlane (fun z => 2 * Real.log ‖z‖) + regular deletedPlane r) := by
      funext k; rw [chargedCylinder, sub_eq_add_neg, add_assoc]
    rw [e]; exact Lib.N25_2.measurable_add_fld _
  have mY : MeasurableSet {p | Y p ∈ N'} := (hch.comp measurable_marked) hN'
  have e2 : (∀ᵐ k ∂markedLaw, chargedCylinder 2 k + regular deletedPlane r ∈ N') ↔
      ∀ᵐ p ∂planeSampleLaw, ∀ᵐ c ∂gaussianReal 0 1, Y (p, c) ∈ N' :=
    (ae_map_iff measurable_marked.aemeasurable (hch hN')).trans (Measure.ae_prod_iff_ae_ae mY)
  have e3 : (∀ᵐ p ∂stateLaw, moved r p ∈ N) ↔ ∀ᵐ s ∂(Pcrit : Measure State), ∀ᵐ c ∂gaussianReal 0 1, Z (s, c) ∈ N' :=
    (eventually_congr (ae_of_all _ e1)).trans (Measure.ae_prod_iff_ae_ae mZ)
  rw [e2, e3, ← hlaw, ae_map_iff hst mm]
  refine eventually_congr (sample_field.mono fun p hp => eventually_congr (ae_of_all _ fun c => ?_))
  have e4 : Z (st p, c) = Y (p, c) := by
    rw [hZe, show restrictField deletedPlane (localField 2 (st p).1) = _ from hp]
    change _ = chargedCylinder 2 (_ + regular deletedPlane fun _ => c) + _
    rw [charged_add]
    rfl
  rw [e4]

theorem bounded_of {f : ℂ → ℝ} (h1 : Continuous f) (h2 : HasCompactSupport f) : ∃ C : ℝ, ∀ z, |f z| ≤ C :=
  h2.exists_bound_of_continuous h1

/-- The shift is zero near 0. -/
theorem plane_off_zero {f : ℂ → ℝ} (hf : Smooth0 f) {N : Set PlaneField} (hN : MeasurableSet N)
    (h : ∀ᵐ p ∂stateLaw, moved (fun _ => 0) p ∈ N) : ∀ᵐ p ∂stateLaw, moved f p ∈ N := by
  obtain ⟨N', hN', hi⟩ := read_off_zero hN
  have hc : Measurable fun k : CylinderField => chargedCylinder 2 k := by
    have e : (fun k : CylinderField => chargedCylinder 2 k) = fun k => k + -regular deletedPlane fun z => 2 * Real.log ‖z‖ := by
      funext k; rw [chargedCylinder, sub_eq_add_neg]
    rw [e]; exact Lib.N25_2.measurable_add_fld _
  have h1 := (plane_iff hN hN' hi continuous_const ⟨0, by simp⟩).1 h
  rw [Lib.N25_2.regular_zero] at h1
  simp only [add_zero] at h1
  refine (plane_iff hN hN' hi hf.1.continuous (bounded_of hf.1.continuous hf.2.1)).2 ?_
  filter_upwards [off_zero hf (hc hN') h1] with k hk
  rw [← charged_add]; exact hk

theorem measurable_swapField : Measurable swapField := MoT.S03F1.measurable_comp swap_conf

/-- Null sets are the same after the exchange of 0 and 1. -/
theorem swap_iff {N : Set PlaneField} (hN : MeasurableSet N) {r : ℂ → ℝ} (hr : Continuous r) :
    (∀ᵐ p ∂stateLaw, moved r p ∈ N) ↔ ∀ᵐ p ∂stateLaw, moved (fun z => r (1 - z)) p ∈ swapField ⁻¹' N := by
  let σ : State → State := fun s => resampledState s swapMarks
  have hσ : Measurable σ := P46.measurable_resampledState.comp (measurable_id.prodMk measurable_const)
  have m1 : MeasurableSet {p | moved r p ∈ N} := measurable_moved r hN
  have m2 : MeasurableSet {p | moved (fun z => r (1 - z)) p ∈ swapField ⁻¹' N} := measurable_moved _ (measurable_swapField hN)
  refine (Measure.ae_prod_iff_ae_ae m1).trans (Iff.trans ?_ (Measure.ae_prod_iff_ae_ae m2).symm)
  conv_lhs => rw [← pcrit_swap]
  refine (ae_map_iff hσ.aemeasurable (measurableSet_ae (gaussianReal 0 1) m1)).trans ?_
  refine eventually_congr (ae_of_all _ fun s => eventually_congr (ae_of_all _ fun c => ?_))
  have e : swapField (moved (fun z => r (1 - z)) (s, c)) = moved r (σ s, c) := by
    unfold moved shift
    rw [swap_add (u := fun z => r (1 - z)) _ (hr.comp (continuous_const.sub continuous_id)), swap_add _ continuous_const]
    change _ = localField 2 (recoordinate 2 s.1 (normalizingMap swapMarks)) + _ + _
    rw [swap_localField]
    simp only [sub_sub_cancel]
  change moved r (σ s, c) ∈ N ↔ swapField (moved (fun z => r (1 - z)) (s, c)) ∈ N
  rw [e]

/-- The shift is zero near 1. -/
theorem plane_off_one {f : ℂ → ℝ} (hf : Smooth0 fun z => f (1 - z)) {N : Set PlaneField} (hN : MeasurableSet N)
    (h : ∀ᵐ p ∂stateLaw, moved (fun _ => 0) p ∈ N) : ∀ᵐ p ∂stateLaw, moved f p ∈ N := by
  have hc : Continuous f := by
    have : f = (fun z => f (1 - z)) ∘ fun z => 1 - z := by funext z; simp
    rw [this]; exact hf.1.continuous.comp (by fun_prop)
  exact (swap_iff hN hc).2 (plane_off_zero hf (measurable_swapField hN) ((swap_iff hN continuous_const).1 h))

theorem tsupport_sub {f : ℂ → ℝ} {K : Set ℂ} (hK : IsClosed K) (h : ∀ z ∉ K, f z = 0) : tsupport f ⊆ K :=
  closure_minimal (fun z hz => by_contra fun h' => hz (h z h')) hK

/-- **`P545.Gap2`**. -/
theorem Gap2_of : CriticalFK.P545.Gap2 := by
  intro f hf hfc real
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f1 : ℂ → ℝ := fun z => χ z * f z
  let f2 : ℂ → ℝ := fun z => (1 - χ z) * f z
  have h1 : ContDiff ℝ (⊤ : ℕ∞) f1 := χ.contDiff.mul hf
  have h2 : ContDiff ℝ (⊤ : ℕ∞) f2 := (contDiff_const.sub χ.contDiff).mul hf
  have s1 : Smooth0 fun z => f1 (1 - z) := by
    refine smooth0_of (K := Metric.closedBall 1 (1 / 2)) (h1.comp (contDiff_const.sub contDiff_id))
      (isCompact_closedBall _ _) (fun z hz => (P50.mem_deleted z).2 fun h0 => ?_) fun z hz => ?_
    · rw [h0, Metric.mem_closedBall, dist_eq_norm] at hz; norm_num at hz
    · have : χ (1 - z) = 0 := χ.zero_of_le_dist (by
        rw [Metric.mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hz
        change (1 / 2 : ℝ) ≤ dist (1 - z) 0
        rw [dist_zero_right]; exact hz.le)
      change χ (1 - z) * f (1 - z) = 0
      rw [this, zero_mul]
  have s2 : Smooth0 f2 := by
    refine smooth0_of (K := tsupport f \ Metric.ball 0 (1 / 4)) h2 (hfc.diff Metric.isOpen_ball)
      (fun z hz => (P50.mem_deleted z).2 fun h0 => hz.2 (by rw [h0]; exact Metric.mem_ball_self (by norm_num)))
      fun z hz => ?_
    change (1 - χ z) * f z = 0
    by_cases hb : z ∈ Metric.ball (0 : ℂ) (1 / 4)
    · rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hb), sub_self, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hz ⟨ht, hb⟩, mul_zero]
  have hF : Measurable fun p : State × ℝ => shift (localField 2 p.1.1) p.2 :=
    measurable_plane_shift ((P11.measurable_localField 2).comp (continuous_fst.measurable.comp measurable_fst)) measurable_snd
  have ha : Measurable fun h : PlaneField => h + regular ⊤ f := Lib.N25_2.measurable_add_fld _
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have b0 : ∀ᵐ p ∂stateLaw, moved (fun _ => 0) p ∈ Nᶜ := by
    have : ∀ᵐ h ∂real, h ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [ae_of_ae_map hF.aemeasurable this] with p hp
    rw [moved_zero]; exact hp
  have b1 := plane_off_zero s2 hN.compl b0
  have m2 : MeasurableSet ((fun h : PlaneField => h + regular ⊤ f2) ⁻¹' Nᶜ) := Lib.N25_2.measurable_add_fld _ hN.compl
  have b2 := plane_off_one s1 m2 (b1.mono fun p hp => by
    change moved (fun _ => 0) p + regular ⊤ f2 ∈ Nᶜ
    rw [moved_zero]; exact hp)
  have b3 : ∀ᵐ p ∂stateLaw, shift (localField 2 p.1.1) p.2 ∈ (fun h : PlaneField => h + regular ⊤ f) ⁻¹' Nᶜ := by
    filter_upwards [b2] with p hp
    have e : moved f1 p + regular ⊤ f2 = shift (localField 2 p.1.1) p.2 + regular ⊤ f := by
      unfold moved
      rw [add_assoc, ← reg_add (f := f1) (g := f2) (h1.continuous.locallyIntegrable.locallyIntegrableOn _)
        (h2.continuous.locallyIntegrable.locallyIntegrableOn _)]
      congr 2
      funext z
      change χ z * f z + (1 - χ z) * f z = f z
      ring
    change _ + _ ∈ Nᶜ
    rw [← e]; exact hp
  rw [Measure.map_apply ha hN]
  exact measure_eq_zero_iff_ae_notMem.2 ((ae_map_iff hF.aemeasurable (ha hN.compl)).2 b3)

end CriticalFK.P1433

#print axioms CriticalFK.P1433.Gap2_of
