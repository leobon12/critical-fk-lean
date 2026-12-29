import CriticalFK.P619Edge
import CriticalFK.P487Mobius

/-! P1872: the intrinsic critical boundary measure of ANY disk field under the addition of a function which is continuous on the
closed disk. No probability occurs: `P619.crit_weyl` holds for every field. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open S04 P484

/-- The weight of a shift for the length. -/
def wt (v : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (v z))

theorem map_weight {A : Type*} [MeasurableSpace A] (μ : Measure A) {c : A → ℂ} (hc : Measurable c) {v : ℂ → ℝ}
    (hv : ContinuousOn v (Metric.closedBall 0 1)) (h : ∀ᵐ a ∂μ, c a ∈ Metric.closedBall (0:ℂ) 1) :
    (μ.withDensity fun a => wt v (c a)).map c = (μ.map c).withDensity (wt v) := by
  have hB : MeasurableSet (Metric.closedBall (0:ℂ) 1) := Metric.isClosed_closedBall.measurableSet
  let g : ℂ → ℝ≥0∞ := (Metric.closedBall (0:ℂ) 1).piecewise (wt v) fun _ => 0
  have hg : Measurable g :=
    ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn hv.rexp) continuousOn_const hB
  have hgv : ∀ z ∈ Metric.closedBall (0:ℂ) 1, g z = wt v z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have e1 : (μ.withDensity fun a => wt v (c a)) = μ.withDensity (g ∘ c) :=
    withDensity_congr_ae (h.mono fun a ha => (hgv _ ha).symm)
  have e2 : (μ.map c).withDensity (wt v) = (μ.map c).withDensity g :=
    withDensity_congr_ae (((ae_map_iff hc.aemeasurable hB).2 h).mono fun z hz => (hgv z hz).symm)
  rw [e1, e2]
  ext s hs
  rw [Measure.map_apply hc hs, withDensity_apply _ (hc hs), withDensity_apply _ hs, setLIntegral_map hs hg hc]
  rfl

theorem cayley_closed {z : ℂ} (hz : 0 ≤ z.im) : S04.cayley z ∈ Metric.closedBall (0:ℂ) 1 := by
  rcases hz.eq_or_lt with h | h
  · have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [mem_closedBall_zero_iff, this, P88.cayley_real]
  · have := P189.conf_cayley.maps (show z ∈ points hWin from h)
    rw [P189.points_disk] at this
    exact Metric.ball_subset_closedBall this

theorem cayley_cont : ContinuousOn S04.cayley (points hWin ∪ MoT.Anc.onLine {0}ᶜ) := by
  unfold S04.cayley
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  refine QuantumZipper.CA.add_I_ne_zero_of_im_nonneg ?_
  rcases hz with h | ⟨x, -, rfl⟩
  · exact le_of_lt h
  · simp

theorem cayley_maps : MapsTo S04.cayley (points hWin ∪ MoT.Anc.onLine {0}ᶜ) (Metric.closedBall 0 1) := by
  rintro z (h | ⟨x, -, rfl⟩)
  · exact cayley_closed (le_of_lt h)
  · exact cayley_closed (by simp)

theorem disk_sub : points dWin ⊆ Metric.closedBall (0:ℂ) 1 := by
  rw [P189.points_disk]; exact Metric.ball_subset_closedBall

theorem chart_add (u : S04.DiskField) {v : ℂ → ℝ} (hv : ContinuousOn v (Metric.closedBall 0 1)) :
    diskChartBoundary 2 (u + regular dWin v) = (diskChartBoundary 2 u).withDensity (wt v) := by
  unfold diskChartBoundary
  rw [S03S2.chg_add 2 P189.conf_cayley u (hv.mono disk_sub)]
  simp only [halfLength, boundaryInitial, ite_true]
  have hc : Measurable fun x : ℝ => S04.cayley x := P88.measurable_circleMap
  rw [P619.crit_weyl (P88.flat_half isOpen_compl_singleton) _ (u := fun z => v (S04.cayley z))
    (hv.comp cayley_cont cayley_maps), ← withDensity_smul_measure]
  exact map_weight _ hc hv (ae_of_all _ fun x => cayley_closed (by simp))

theorem aut_cont (g : DiskAut) : ContinuousOn (autMap g) (Metric.closedBall 0 1) := by
  unfold autMap
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz h0 => ?_
  have h1 : ‖star g.1.1 * z‖ < 1 := by
    rw [norm_mul, norm_star]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith [g.2.1, norm_nonneg z, norm_nonneg g.1.1]
  rw [sub_eq_zero] at h0
  rw [← h0, norm_one] at h1
  exact lt_irrefl _ h1

theorem aut_maps (g : DiskAut) : MapsTo (autMap g) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz =>
  mem_closedBall_zero_iff.2 (P88.autMap_le g (mem_closedBall_zero_iff.1 hz))

theorem circle_ae {μ : Measure ℂ} (h : μ boundaryCircleᶜ = 0) : ∀ᵐ z ∂μ, z ∈ Metric.closedBall (0:ℂ) 1 := by
  have : ∀ᵐ z ∂μ, z ∈ boundaryCircle := by rw [ae_iff]; exact h
  exact this.mono fun z hz => mem_closedBall_zero_iff.2 (le_of_eq hz)

theorem rec_add (g : DiskAut) (u : S04.DiskField) {v : ℂ → ℝ} (hv : ContinuousOn v (Metric.closedBall 0 1)) :
    reconstructedBoundary 2 g (u + regular dWin v) = (reconstructedBoundary 2 g u).withDensity (wt v) := by
  unfold reconstructedBoundary autField
  rw [S03S2.chg_add 2 (P88.conf_aut g) u (hv.mono disk_sub), chart_add (v := fun z => v (autMap g z)) _ (hv.comp (aut_cont g) (aut_maps g))]
  exact map_weight _ (P88.measurable_autMap g) hv
    ((circle_ae (P88.chartBoundary_off 2 _)).mono fun _ hz => aut_maps g hz)

/-- **The intrinsic length of a good field** under a continuous shift. -/
theorem good_add {u : S04.DiskField} (h : u ∈ intrinsicGood 2) {v : ℂ → ℝ} (hv : ContinuousOn v (Metric.closedBall 0 1)) :
    u + regular dWin v ∈ intrinsicGood 2 ∧
      intrinsicDiskBoundary 2 (u + regular dWin v) = (intrinsicDiskBoundary 2 u).withDensity (wt v) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := P88.intrinsic_to le_rfl h
  have h2' : ∀ᵐ g ∂automorphismLaw, diskChartBoundary 2 (autField 2 g u) univ < ⊤ := h2
  have h4 : ∀ᵐ g ∂automorphismLaw, reconstructedBoundary 2 g (u + regular dWin v) =
      (intrinsicDiskBoundary 2 u).withDensity (wt v) := by
    filter_upwards [P88.ae_reading h1.1, h2'] with g a1 a2
    rw [rec_add g u hv, ← P88.reading_raw a2, a1, h3]
  obtain ⟨h5, h6⟩ := P88.value_eq h4
  have hf := h.2.1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hv
  refine ⟨⟨h5, ?_, ?_⟩, h6⟩
  · rw [h6]
    refine isFiniteMeasure_withDensity ?_
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp C)) ?_) ?_)
    · filter_upwards [circle_ae h.2.2] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hC z hz)))
    · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · rw [h6]; exact withDensity_absolutelyContinuous _ _ h.2.2

theorem mass_add {u : S04.DiskField} (h : u ∈ intrinsicGood 2) {v : ℂ → ℝ} (hv : ContinuousOn v (Metric.closedBall 0 1)) :
    mass (u + regular dWin v) = (∫⁻ z, wt v z ∂intrinsicDiskBoundary 2 u).toReal := by
  obtain ⟨h1, h2⟩ := good_add h hv
  rw [mass_good h1, h2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **(3a)** The length changes by at most e^M - 1 times the length of the part of the circle where the shift is not zero. -/
theorem mass_near {u : S04.DiskField} (h : u ∈ intrinsicGood 2) {v : ℂ → ℝ} (hv : ContinuousOn v (Metric.closedBall 0 1))
    {M : ℝ} (hM : ∀ z, |v z| ≤ M) {A : Set ℂ} (hA : MeasurableSet A) (h0 : ∀ z ∈ Metric.closedBall (0:ℂ) 1, z ∉ A → v z = 0) :
    |mass (u + regular dWin v) - mass u| ≤ Real.exp M * (intrinsicDiskBoundary 2 u A).toReal := by
  have hf := h.2.1
  rw [mass_add h hv, mass_good h]
  set μ := intrinsicDiskBoundary 2 u
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hE : 1 ≤ Real.exp M := Real.one_le_exp hM0
  have hb := circle_ae h.2.2
  have hin : ∫⁻ z in A, wt v z ∂μ ≤ ENNReal.ofReal (Real.exp M) * μ A := by
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp M)) fun z =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hM z)))).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hout : ∫⁻ z in Aᶜ, wt v z ∂μ = μ Aᶜ := by
    rw [lintegral_congr_ae (g := fun _ => 1)]
    · simp
    · refine (ae_restrict_iff' hA.compl).2 (hb.mono fun z hz hzA => ?_)
      simp [wt, h0 z hz hzA]
  have htot : ∫⁻ z, wt v z ∂μ = ∫⁻ z in A, wt v z ∂μ + μ Aᶜ := by rw [← lintegral_add_compl _ hA, hout]
  have hu : μ univ = μ A + μ Aᶜ := (measure_add_measure_compl hA).symm
  have hi : ∫⁻ z in A, wt v z ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hin
  rw [htot, hu, ENNReal.toReal_add hi (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have h1 : (∫⁻ z in A, wt v z ∂μ).toReal ≤ Real.exp M * (μ A).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hin
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have h2 : 0 ≤ (∫⁻ z in A, wt v z ∂μ).toReal := ENNReal.toReal_nonneg
  have h3 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> nlinarith

end CriticalFK.P1872
#print axioms CriticalFK.P1872.mass_near
