import CriticalFK.P464Head
import InteractingSLE.Spec.Supplement.BW1InIntGauss
import InteractingSLE.Spec.Sec5.Cond44Ref

/-! P464, `Q13_grid`, 5: at `κ = 4` the Borel mean is bounded by a constant of the word; the clipped mean `mc`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N4_5L InteractingSLE.WangWu
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5MeanObserveCorrect IGBlueprint.Lib.N4_5CompactMeanLimit
open IGBlueprint.Lib.N18_1Fin IGBlueprint.Lib.N4_5ClosingMean

/-- The bound. -/
def bw (w : Word) : ℝ := (Real.pi / Real.sqrt 4) * (1 + ∑ i, |w.ρL i| + ∑ i, |w.ρR i|)

theorem bw_nn (w : Word) : 0 ≤ bw w := by unfold bw; positivity

theorem force_le (w : Word) (vL : Fin _ → ℝ) (vR : Fin _ → ℝ) (x : ℝ) :
    |InteractingSLE.forceBoundaryData 4 w.ρL w.ρR vL vR x| ≤ bw w := by
  have h0 : (0 : ℝ) ≤ Real.pi / Real.sqrt 4 := by positivity
  have hL : ∀ s : Finset (Fin _), |∑ i ∈ s, w.ρL i| ≤ ∑ i, |w.ρL i| := fun s =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _)
  have hR : ∀ s : Finset (Fin _), |∑ i ∈ s, w.ρR i| ≤ ∑ i, |w.ρR i| := fun s =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _)
  have h1 : 0 ≤ ∑ i, |w.ρL i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : 0 ≤ ∑ i, |w.ρR i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold InteractingSLE.forceBoundaryData bw
  split_ifs
  · rw [abs_mul, abs_neg, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith [hL (Finset.univ.filter fun i => x < vL i)]
  · rw [abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith [hR (Finset.univ.filter fun i => vR i ≤ x)]

theorem ext_le (w : Word) (vL : Fin _ → ℝ) (vR : Fin _ → ℝ) {u : ℂ → ℝ}
    (hu : InteractingSLE.IsBoundedHarmonicExtension (InteractingSLE.forceBoundaryData 4 w.ρL w.ρR vL vR)
      (InteractingSLE.forceJumpSet vL vR) u) {z : ℂ} (hz : z ∈ H) : |u z| ≤ bw w := by
  have hb := InteractingSLE.Sec5.Cond44Ref.isPiecewiseConstant_forceData 4 w.ρL w.ρR vL vR 0
  simp only [add_zero] at hb
  refine InteractingSLE.Theorem14.BW1In.abs_le_of_isBoundedHarmonicExtension hb (bw_nn w) (fun y _ => force_le w vL vR y) ?_ z hz
  convert hu using 1
  ext x; simp [InteractingSLE.Sec5.Cond44Ref.forceJumpFinset, InteractingSLE.forceJumpSet]

variable {w : Word} {a : Stage}

theorem stage_le (hF : Facts w a) {s : ℝ≥0} {z : ℂ} (hz : z ∈ H) (hs : z ∉ QuantumZipper.fwdHull (drv a) s) :
    |N4_5W.stageMean 4 w a s z| ≤ bw w := by
  unfold N4_5W.stageMean InteractingSLE.couplingMean
  rw [chiC_four, zero_mul, sub_zero]
  exact ext_le w _ _ (N2_2Integrand.uExt_spec 4 w (fun _ : Unit => a) () s)
    (QuantumZipper.FwdHolo.mapsTo_fwdMap (cont_drv hF) s.2 ⟨hz, hs⟩)

/-- **The Borel mean is bounded.** -/
theorem obs_le (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ offTr a.path) : |meanObs 4 w (z, a)| ≤ bw w := by
  have h0 := closing_pos' hF hl hz.1
  have hstep : ∀ n, |meanStep 4 w n (z, a)| ≤ bw w := fun n => by
    have hlt := approach_lt h0 n
    have hl := hlt.trans_le (min_le_left _ _)
    have hm := mark_order hF.trans hl
    have hd := fun h => Set.disjoint_left.1
      (disjoint_hull hF.gen isPreconnected_singleton (singleton_subset_iff.2 hz) (mem_singleton z) hlt) (mem_singleton z) h
    rw [meanStep_eq, closeObs_eq hF.frozen.1 hz.1, stageMeanObs_eq hF.frozen.1 hl ⟨hz.1, hd⟩ hm.1 hm.2]
    exact stage_le hF hz.1 hd
  unfold meanObs
  refine abs_le.2 ⟨?_, ?_⟩
  · refine le_limsup_of_frequently_le (Frequently.of_forall fun n => (abs_le.1 (hstep n)).1) ?_
    exact isBoundedUnder_of ⟨_, fun n => (abs_le.1 (hstep n)).2⟩
  · refine limsup_le_of_le ?_ (Eventually.of_forall fun n => (abs_le.1 (hstep n)).2)
    exact (isBoundedUnder_of ⟨_, fun n => (abs_le.1 (hstep n)).1⟩).isCoboundedUnder_le

/-- The clipped mean. -/
def mc (w : Word) (c : Curve) (z : ℂ) : ℝ := max (-bw w) (min (bw w) (hm 4 w c z))

theorem mc_le (w : Word) (c : Curve) (z : ℂ) : |mc w c z| ≤ bw w := by
  have := bw_nn w
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem mc_eq {c : Curve} {z : ℂ} (h : |hm 4 w c z| ≤ bw w) : mc w c z = hm 4 w c z := by
  unfold mc; rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem meas_mc : Measurable fun p : ℂ × Curve => mc w p.2 p.1 := measurable_const.max (measurable_const.min meas_hm)

/-- On the head. -/
theorem mc_stop {T : ℝ≥0} (hF : Facts w a) (hl : a.life = ⊤) (h0 : 0 < T) {z : ℂ} (hz : z ∈ offTr (RootData.stopped a T).path) :
    mc w (RootData.stopped a T).path z = hm 4 w (RootData.stopped a T).path z := by
  have hT : (T : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  refine mc_eq ?_
  unfold hm; rw [stageOf_stop hF hT]
  exact obs_le (stop_facts hF hT) (ENNReal.coe_pos.2 h0) hz

end CriticalFK.P464
