import CriticalFK.P1746Shell
import CriticalFK.P1746Cutoffs
import CriticalFK.P513Ordinary
import CriticalFK.P546Plan

/-! P1746: `P546.Gap4`, the reference cutoffs (pp. 139, 158, 160), without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1746
open I01 P546 P02

/-- Almost sure statements about the samples hold under the extension by the companion field. -/
theorem extension_ae {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {p : Ω → Prop}
    (h : ∀ᵐ ω ∂x.law, p ω) : ∀ᵐ ω ∂ordinaryFieldLaw x, p ω.1 := by
  have hp : IsProbabilityMeasure x.law := hx.2.1
  have : IsFiniteKernel fieldCompanionKernel := by
    rcases P513.companion_cases with h | h
    · infer_instance
    · rw [h]; infer_instance
  rw [P513.fieldLaw_eq x hx.2.2.2.1]
  set N := toMeasurable x.law {ω | ¬ p ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : x.law N = 0 := (measure_toMeasurable _).trans h
  refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun ω hω => subset_toMeasurable _ _ hω) ?_
  rw [Measure.compProd_apply (measurable_fst hN)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  have e : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set S10.WallSample) := eq_empty_of_forall_notMem fun _ h => hω h
  rw [e, measure_empty]; rfl

variable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {c : S15.GridCode} {d : Distance prototypeChart.1}
  {f : S15.LocalPair trialWindow} {ρ a b : ℝ}

theorem clear_mem (hc : Clear prototypeChart.1 c) {U : Window} (hU : U ≤ trialWindow) :
    (placed c U : Set ℂ) ⊆ prototypeChart.1 := by
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, chart c w = z := ⟨_, chart_back c z⟩
  refine hc ?_
  have hw := (hU (mem_placed.1 hz)).2
  rw [Metric.mem_closedBall, chart_center]
  nlinarith [radius_pos c, hw.le]

/-- The metric inside the shell, read from the trial. -/
def Reads (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (c : S15.GridCode) (d : Distance prototypeChart.1)
    (f : S15.LocalPair trialWindow) (U : Window) (hO : (placed c U : Set ℂ) ⊆ prototypeChart.1) : Prop :=
  ∀ u v : U, internalDistance d {z | z.1 ∈ (placed c U : Set ℂ)}
      ⟨chart c u, hO (mem_placed.2 u.2)⟩ ⟨chart c v, hO (mem_placed.2 v.2)⟩ =
    ENNReal.ofReal (S18.weight ξ.val (actualShell c).label) *
      S02.localMetric ξ D U (restrictField U f.1) (u, v)

/-- Two points at distance ρ r, the first one in the compact annulus, are at least a w apart. -/
theorem far_apart (hc : Clear prototypeChart.1 c) (hd : IsLocalLengthMetric d)
    (hr : Reads ξ D c d f trialWindow (clear_mem hc le_rfl)) (hf : f ∈ cutoffSet ξ D ρ a b) (h0 : 0 < ρ) (h1 : ρ ≤ 1/10)
    {x y : prototypeChart.1} (hx1 : 13/20 * (actualShell c).radius ≤ dist x.1 (actualShell c).center)
    (hx2 : dist x.1 (actualShell c).center ≤ 4 * (actualShell c).radius)
    (hxy : ρ * (actualShell c).radius ≤ dist y.1 x.1) :
    ENNReal.ofReal (a * S18.weight ξ.val (actualShell c).label) ≤ d (x, y) := by
  have hr0 := radius_pos c
  obtain ⟨x, hxO⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u, chart c u = x := ⟨_, chart_back c x⟩
  simp only [chart_center] at hx1 hx2
  have hu1 : 13/20 ≤ ‖u‖ := le_of_mul_le_mul_left (by linarith) hr0
  have hu2 : ‖u‖ ≤ 4 := le_of_mul_le_mul_left (by linarith) hr0
  have near : ∀ w : ℂ, dist w u ≤ ρ → w ∈ (trialWindow : Set ℂ) := by
    intro w hw
    rw [dist_eq_norm] at hw
    have e1 := norm_sub_norm_le u w
    have e2 := norm_sub_norm_le w u
    rw [norm_sub_rev u w] at e1
    exact ⟨by linarith, by linarith⟩
  have hu : u ∈ (trialWindow : Set ℂ) := near u (by rw [dist_self]; exact h0.le)
  refine crossing d hd.length {z | z.1 ∈ (placed c trialWindow : Set ℂ)} (s := ρ * (actualShell c).radius) (by positivity)
    ?_ ?_ hxy
  · rintro ⟨z, hz⟩ hzu
    obtain ⟨w, rfl⟩ : ∃ w, chart c w = z := ⟨_, chart_back c z⟩
    rw [chart_dist] at hzu
    exact mem_placed.2 (near w (le_of_mul_le_mul_left (by linarith) hr0))
  · rintro ⟨z, hz⟩ hzu
    obtain ⟨w, rfl⟩ : ∃ w, chart c w = z := ⟨_, chart_back c z⟩
    rw [chart_dist] at hzu
    have hw : dist w u = ρ := mul_left_cancel₀ hr0.ne' (by linarith)
    refine le_of_le_of_eq ?_ (hr ⟨u, hu⟩ ⟨w, near w hw.le⟩).symm
    rw [Lib.N21_2.restrictField_self, mul_comm a, ENNReal.ofReal_mul (weight_pos _ _).le]
    gcongr
    exact hf.1 (⟨u, hu⟩, ⟨w, near w hw.le⟩) ⟨hu1, hu2, hw⟩

/-- Crossing the gap between hole and band of the wide geometry. -/
theorem charge (hc : Clear prototypeChart.1 c) (hd : IsLocalLengthMetric d)
    (hr : Reads ξ D c d f trialWindow (clear_mem hc le_rfl)) (hf : f ∈ cutoffSet ξ D ρ a b) (h0 : 0 < ρ) (h1 : ρ ≤ 1/10) :
    S17.ReferenceCharge d wideGeometry (actualShell c) a ξ.val := by
  intro x hx y hy
  have hr0 := radius_pos c
  have hx' : dist x.1 (actualShell c).center < 13/20 * (actualShell c).radius := by
    have h : dist x.1 (actualShell c).center < (9/10 - 1/4) * (actualShell c).radius := hx
    linarith
  have hy' : 9/10 * (actualShell c).radius ≤ dist y.1 (actualShell c).center := hy
  rw [← hd.length]
  refine le_iInf fun p => le_iInf fun e0 => le_iInf fun e1 => le_iInf fun _ => ?_
  have hcont : Continuous fun t : unitInterval => dist (p t).1 (actualShell c).center :=
    (continuous_subtype_val.comp p.continuous).dist continuous_const
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := unitInterval)) hcont.continuousOn
    (show 13/20 * (actualShell c).radius ∈ Icc (dist (p 0).1 (actualShell c).center) (dist (p 1).1 (actualShell c).center)
      from ⟨by rw [e0]; exact hx'.le, by rw [e1]; linarith⟩)
  refine le_trans ?_ (dist_end_le d p t)
  refine far_apart hc hd hr hf h0 h1 ht.ge (ht.le.trans (by linarith)) ?_
  have h3 := dist_triangle (p 1).1 (p t).1 (actualShell c).center
  have h4 : dist (p t).1 (actualShell c).center = 13/20 * (actualShell c).radius := ht
  rw [h4, e1] at h3
  rw [e1]
  nlinarith

/-- The attachment circle has bounded internal diameter: for every geometry with the numbers below. -/
theorem diameter (hc : Clear prototypeChart.1 c)
    (hr : Reads ξ D c d f ringWindow (clear_mem hc ring_le)) (hf : f ∈ cutoffSet ξ D ρ a b)
    (g : S15.ShellGeometry) (h1 : g.inner - g.clearance ≤ 3/4) (h2 : g.enlargement = 4)
    (h3 : 5/2 ≤ g.outer + 2 * g.clearance) (h4 : g.outer + 2 * g.clearance ≤ 13/5) :
    S17.ReferenceDiameter d g (actualShell c) b ξ.val := by
  have hr0 := radius_pos c
  rintro ⟨x, hxO⟩ hx ⟨y, hyO⟩ hy
  obtain ⟨u, rfl⟩ : ∃ u, chart c u = x := ⟨_, chart_back c x⟩
  obtain ⟨v, rfl⟩ : ∃ v, chart c v = y := ⟨_, chart_back c y⟩
  have hu : ‖u‖ = g.outer + 2 * g.clearance := by
    have h : dist (chart c u) (actualShell c).center = (g.outer + 2 * g.clearance) * (actualShell c).radius := hx
    rw [chart_center, mul_comm] at h
    exact mul_right_cancel₀ hr0.ne' h
  have hv : ‖v‖ = g.outer + 2 * g.clearance := by
    have h : dist (chart c v) (actualShell c).center = (g.outer + 2 * g.clearance) * (actualShell c).radius := hy
    rw [chart_center, mul_comm] at h
    exact mul_right_cancel₀ hr0.ne' h
  have hu' : u ∈ (ringWindow : Set ℂ) := ⟨by linarith, by linarith⟩
  have hv' : v ∈ (ringWindow : Set ℂ) := ⟨by linarith, by linarith⟩
  have hsub : {z : prototypeChart.1 | z.1 ∈ (placed c ringWindow : Set ℂ)} ⊆ S17.buffer g (actualShell c) := by
    rintro ⟨z, hz⟩ hzr
    obtain ⟨w, rfl⟩ : ∃ w, chart c w = z := ⟨_, chart_back c z⟩
    have hw := mem_placed.1 hzr
    change (g.inner - g.clearance) * (actualShell c).radius < dist (chart c w) (actualShell c).center ∧
      dist (chart c w) (actualShell c).center < g.enlargement * (actualShell c).radius
    rw [chart_center, h2]
    exact ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
  refine (internalDistance_anti d hsub _ _).trans ((hr ⟨u, hu'⟩ ⟨v, hv'⟩).le.trans ?_)
  rw [mul_comm b, ENNReal.ofReal_mul (weight_pos _ _).le]
  gcongr
  exact hf.2 (⟨u, hu'⟩, ⟨v, hv'⟩) ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem along_sub_le (R : S17.HalfRectangle) (z w : ℂ) : R.along z - R.along w ≤ dist z w := by
  have h1 := Complex.abs_re_le_norm (z - w)
  have h2 := Complex.abs_im_le_norm (z - w)
  rw [dist_eq_norm]
  rw [abs_le] at h1 h2
  simp only [Complex.sub_re, Complex.sub_im] at h1 h2
  unfold S17.HalfRectangle.along
  split_ifs <;> simp only [Complex.sub_re, Complex.sub_im] <;> linarith

/-- Opposite faces of a permitted square. -/
theorem faces (hc : Clear prototypeChart.1 c) (hd : IsLocalLengthMetric d)
    (hr : Reads ξ D c d f trialWindow (clear_mem hc le_rfl)) (hf : f ∈ cutoffSet ξ D ρ a b) (h0 : 0 < ρ) (h1 : ρ ≤ 1/10)
    {l δ : ℝ} (hl : ρ ≤ l) (hδ : 0 < δ) : S17.FaceCharge d shellGeometry (actualShell c) l δ a ξ.val := by
  intro R hR x y hx hy
  have hr0 := radius_pos c
  obtain ⟨hw, -, -, -, hb⟩ := hR
  obtain ⟨z, hz, hzx⟩ := hb x.1 hx.1 (Metric.mem_closedBall_self (by positivity))
  have hz' : (1 - 1/4) * (actualShell c).radius < dist z.1 (actualShell c).center ∧
    dist z.1 (actualShell c).center < 4 * (actualShell c).radius := hz
  rw [hzx] at hz'
  refine far_apart hc hd hr hf h0 h1 (by linarith [hz'.1]) hz'.2.le ?_
  have e1 : R.along x.1 = 0 := by simpa using hx.2
  have e2 : R.along y.1 = R.width := by simpa using hy.2
  have h := along_sub_le R y.1 x.1
  rw [e1, e2, hw, sub_zero] at h
  exact (mul_le_mul_of_nonneg_right hl hr0.le).trans h

/-- **`P546.Gap4`**, without hypotheses. -/
theorem Gap4_of : CriticalFK.P546.Gap4 := by
  intro ξ D hD l δ hl hδ _ ε hε
  have h0 : 0 < min l (1/10) := by positivity
  have h1 : min l (1/10) ≤ 1/10 := min_le_right _ _
  obtain ⟨a, b, ha, hb, hT⟩ := cutoffs hD h0 h1 hε
  refine ⟨a, b, cutoffSet ξ D (min l (1/10)) a b, ha, hb, cutoffSet_measurable hD _ _ _, hT, ?_⟩
  intro Ω _ x hx
  have hall : ∀ᵐ ω ∂x.law, ∀ c, ∀ hc : Clear prototypeChart.1 c, ∀ J : S10.AuxiliaryField,
      Reads ξ D c (x.metric ξ D ω) (trialPair c (x.field ω, J)) trialWindow (clear_mem hc le_rfl) ∧
      Reads ξ D c (x.metric ξ D ω) (trialPair c (x.field ω, J)) ringWindow (clear_mem hc ring_le) := by
    refine ae_all_iff.2 fun c => ?_
    by_cases hc : Clear prototypeChart.1 c
    · filter_upwards [shell_metric hD hx c le_rfl (clear_mem hc le_rfl),
        shell_metric hD hx c ring_le (clear_mem hc ring_le)] with ω h2 h3 _ J
      exact ⟨h2 J, h3 J⟩
    · exact ae_of_all _ fun ω h => (hc h).elim
  filter_upwards [extension_ae hx (hall.and (length_metric P1437.sphere_area_input hx hD))] with ω hω c hc hf
  obtain ⟨hr1, hr2⟩ := hω.1 c hc ω.2.1
  refine ⟨charge hc hω.2 hr1 hf h0 h1, diameter hc hr2 hf _ ?_ rfl ?_ ?_, diameter hc hr2 hf _ ?_ rfl ?_ ?_,
    faces hc hω.2 hr1 hf h0 h1 (min_le_left _ _) hδ⟩ <;> norm_num [wideGeometry, shellGeometry]

#print axioms Gap4_of
end CriticalFK.P1746
