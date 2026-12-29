import CriticalFK.P472Aut
import CriticalFK.P114Lines

/-! P472, part 20: adding a function which is continuous on the closed disk to the field of a good surface multiplies its boundary measure by the
exponential of the function. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S04 P291 MoT.Anc
open P88 (moved act autM autI)
open P104 (LM)

/-- The weight. -/
def wt (u : ℂ → ℝ) (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (u w))

theorem wt_meas {u : ℂ → ℝ} (hu : Continuous u) : Measurable (wt u) := (Real.continuous_exp.comp hu).measurable.ennreal_ofReal

theorem LM_lint (k : HField) {f : ℂ → ℝ≥0∞} (hf : Measurable f) {T : Set ℂ} (hT : MeasurableSet T) :
    ∫⁻ w in T, f w ∂LM 2 k = ENNReal.ofReal (boundaryScale 2) * ∫⁻ x in {x : ℝ | S04.cayley x ∈ T}, f (S04.cayley x) ∂cr k := by
  have e : LM 2 k = ENNReal.ofReal (boundaryScale 2) • (cr k).map fun x : ℝ => S04.cayley x := by
    ext S hS
    rw [LM_apply, Measure.smul_apply, P114.embed_cayley.map_apply]; rfl
  rw [e, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, setLIntegral_map hT hf P114.embed_cayley.measurable]; rfl

theorem moved_add {k : HField} {u : ℂ → ℝ} (hu : Continuous u) (g : DiskAut) :
    moved 2 g (k + regular hWin fun z => u (S04.cayley z)) = moved 2 g k + regular hWin fun z => u (autMap g (S04.cayley z)) := by
  have hc : ContinuousOn S04.cayley (points hWin) := (P88.conf_cayley).diff.continuousOn
  unfold P88.moved
  rw [S03S2.chg_add 2 (P88.conf_act g) _ (u := fun z => u (S04.cayley z)) (hu.comp_continuousOn hc)]
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  show u (S04.cayley (uncayley (autMap g (S04.cayley z)))) = _
  rw [P88.cayley_uncayley]
  intro h1
  have h2 : S04.cayley z ∈ points dWin := P88.conf_cayley.maps hz
  rw [P114.ball_disk, mem_ball_zero_iff] at h2
  have h3 := P88.autMap_lt g h2
  rw [h1, norm_one] at h3
  exact lt_irrefl _ h3

theorem moved_cont {u : ℂ → ℝ} (hu : Continuous u) (g : DiskAut) :
    ContinuousOn (fun z => u (autMap g (S04.cayley z))) (points hWin ∪ onLine ({0}ᶜ : Set ℝ)) := by
  refine hu.comp_continuousOn ((P88.autMap_cont g).comp (t := Metric.closedBall 0 1) ?_ ?_)
  · rintro z (hz | ⟨x, -, rfl⟩)
    · exact ((P88.conf_cayley.diff z hz).continuousWithinAt.continuousAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).continuousWithinAt
    · exact (P114.cayley_at x).continuousWithinAt
  · rintro z (hz | ⟨x, -, rfl⟩)
    · have h2 : S04.cayley z ∈ points dWin := P88.conf_cayley.maps hz
      rw [P114.ball_disk] at h2
      exact Metric.ball_subset_closedBall h2
    · exact mem_closedBall_zero_iff.2 (le_of_eq (P91.cayley_mem x))

/-- **The density.** -/
theorem dens {k : HField} {u : ℂ → ℝ} (hu : Continuous u) (H : Good4 k) (H' : Good4 (k + regular hWin fun z => u (S04.cayley z)))
    {T : Set ℂ} (hT : MeasurableSet T) :
    LM 2 (k + regular hWin fun z => u (S04.cayley z)) T = ∫⁻ w in T, wt u w ∂LM 2 k := by
  set k' := k + regular hWin fun z => u (S04.cayley z) with hk'
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  obtain ⟨g, ⟨g1, g2⟩, g3, g4⟩ := (H.cg.and H'.cg).exists
  have m := P88.measurable_autMap g
  have mi := P88.measurable_autMap (autI g)
  have a1 := aut_measure H.ne (LM_point H.atom) g1 g2
  have a2 := aut_measure H'.ne (LM_point H'.atom) g3 g4
  -- the two maps cancel on the circle
  have hc : ∀ w, ‖w‖ = 1 → autMap g (autMap (autI g) w) = w := fun w hw => P88.autMap_autI g hw.le
  have back : ∀ j : HField, ∀ᵐ w ∂LM 2 j, autMap g (autMap (autI g) w) = w := fun j => by
    have h0 : ∀ᵐ w ∂LM 2 j, w ∈ boundaryCircle := by rw [ae_iff]; exact LM_circle j
    exact h0.mono fun w hw => hc w hw
  have e1 : LM 2 k' T = LM 2 (moved 2 g k') (autMap g ⁻¹' T) := by
    rw [a2, Measure.map_apply mi (m hT)]
    refine measure_congr ?_
    filter_upwards [back k'] with w hw
    show (w ∈ T) = (autMap g (autMap (autI g) w) ∈ T)
    rw [hw]
  have e2 : LM 2 (moved 2 g k') (autMap g ⁻¹' T) = ∫⁻ w in autMap g ⁻¹' T, wt (fun w => u (autMap g w)) w ∂LM 2 (moved 2 g k) := by
    rw [LM_lint _ (f := wt fun w => u (autMap g w)) ((wt_meas hu).comp m) (m hT), LM_apply, hk', moved_add hu g]
    have h1 : cr (moved 2 g k + regular hWin fun z => u (autMap g (S04.cayley z))) =
        (cr (moved 2 g k)).withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (u (autMap g (S04.cayley x)))) := (cg_add flat g1 (moved_cont hu g)).2
    rw [h1]
    exact congrArg _ (withDensity_apply _ (P114.embed_cayley.measurable (m hT)))
  rw [e1, e2, a1, setLIntegral_map (m hT) (f := wt fun w => u (autMap g w)) ((wt_meas hu).comp m) mi]
  show ∫⁻ w in autMap (autI g) ⁻¹' (autMap g ⁻¹' T), wt u (autMap g (autMap (autI g) w)) ∂LM 2 k = _
  rw [← lintegral_indicator (mi (m hT)), ← lintegral_indicator hT]
  refine lintegral_congr_ae ?_
  filter_upwards [back k] with w hw
  have hi : (w ∈ autMap (autI g) ⁻¹' (autMap g ⁻¹' T)) ↔ w ∈ T := by
    show autMap g (autMap (autI g) w) ∈ T ↔ _
    rw [hw]
  by_cases h : w ∈ T
  · rw [indicator_of_mem h, indicator_of_mem (hi.2 h), hw]
  · rw [indicator_of_notMem h, indicator_of_notMem fun k => h (hi.1 k)]

/-- The same for a function on the closed disk. -/
theorem dens_on {k k' : HField} {u : ℂ → ℝ} (hu : ContinuousOn u (Metric.closedBall 0 1)) (hk : k' = k + regular hWin fun z => u (S04.cayley z))
    (H : Good4 k) (H' : Good4 k') {T : Set ℂ} (hT : MeasurableSet T) : LM 2 k' T = ∫⁻ w in T, wt u w ∂LM 2 k := by
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := 1)) ⟨_, continuousOn_iff_continuous_restrict.1 hu⟩
  have e : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, v w = u w := fun w hw => congrFun (congrArg DFunLike.coe hv) ⟨w, hw⟩
  have hk2 : k' = k + regular hWin fun z => v (S04.cayley z) := by
    rw [hk]; congr 1
    refine S03S2.reg_congr fun z hz => (e _ ?_).symm
    have h2 : S04.cayley z ∈ points dWin := P88.conf_cayley.maps hz
    rw [P114.ball_disk] at h2
    exact Metric.ball_subset_closedBall h2
  subst hk2
  rw [dens v.continuous H H' hT]
  have h0 : ∀ᵐ w ∂LM 2 k, w ∈ boundaryCircle := by rw [ae_iff]; exact LM_circle k
  refine lintegral_congr_ae (ae_restrict_of_ae (h0.mono fun w hw => ?_))
  unfold wt
  rw [e w (mem_closedBall_zero_iff.2 (le_of_eq hw))]

end CriticalFK.P472
