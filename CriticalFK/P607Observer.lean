import CriticalFK.P607Center
import CriticalFK.P91Split

/-! P607: integrating a test over an interior mark gives a rooted-surface observable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S49 P104
attribute [local irreducible] centered pointField

theorem measurable_finite_integral {X : Type*} [MeasurableSpace X]
    {m : X → FiniteMeasure ℂ} (hm : Measurable m) {f : X × ℂ → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun x => ∫⁻ z, f (x,z) ∂(m x : Measure ℂ) := by
  have he (x : X) : (m x : Measure ℂ) = (m x : Measure ℂ) univ • P91.lenKer (m x) := by
    ext B hB
    exact P91.len_smul _ _
  have e : (fun x => ∫⁻ z, f (x,z) ∂(m x : Measure ℂ)) =
      fun x => (m x : Measure ℂ) univ * ∫⁻ z, f (x,z) ∂P91.lenKer (m x) := by
    funext x
    conv_lhs => rw [he x]
    rw [lintegral_smul_measure, smul_eq_mul]
  rw [e]
  exact ((P91.measurable_mass.comp hm).mul
    (Measurable.lintegral_kernel_prod_right' (κ := P91.lenKer.comap m hm) hf))

def rootedTest (F : PField × ℝ → ℝ≥0∞) (b : ℝ) (d : S05.D) : ℝ≥0∞ :=
  if ‖d.2‖ = 1 then ∫⁻ z in Metric.ball 0 1,
    F (centered 2 (S05.unitField 2 d.1) z d.2, b) ∂(d.1.2.1 : Measure ℂ) else 0

theorem measurable_rootedTest {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : S05.D × ℝ => rootedTest F q.2 q.1 := by
  let f : (S05.D × ℝ) × ℂ → ℝ≥0∞ := fun q =>
    (Metric.ball (0 : ℂ) 1).indicator
      (fun z => F (centered 2 (S05.unitField 2 q.1.1.1) z q.1.1.2, q.1.2)) q.2
  have mf : Measurable f := by
    have m1 : Measurable fun q : (S05.D × ℝ) × ℂ =>
        centered 2 (S05.unitField 2 q.1.1.1) q.2 q.1.1.2 :=
      (measurable_centered 2).comp (((measurable_unitField 2).comp measurable_fst.fst.fst).prodMk
        (measurable_snd.prodMk measurable_fst.fst.snd))
    exact (hF.comp (m1.prodMk measurable_fst.snd)).indicator
      (measurable_snd Metric.isOpen_ball.measurableSet)
  have mI := measurable_finite_integral (m := fun q : S05.D × ℝ => q.1.1.2.1)
    measurable_fst.fst.snd.fst mf
  have hI : (fun q : S05.D × ℝ => rootedTest F q.2 q.1) = fun q =>
      if ‖q.1.2‖ = 1 then ∫⁻ z, f (q,z) ∂(q.1.1.2.1 : Measure ℂ) else 0 := by
    funext q
    simp only [rootedTest, f, lintegral_indicator Metric.isOpen_ball.measurableSet]
  rw [hI]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.snd.norm measurable_const) mI measurable_const

theorem rootedTest_invariant {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) (b : ℝ) :
    S05.RootInvariant 2 (rootedTest F b) := by
  intro d d' f _ hd' hf hc hs ha _
  obtain ⟨g, hg⟩ := exists_aut hf hc
  unfold S05.rootSurface Srf.pull at hs
  injection hs with _ hfield hmarks
  have hk := congrFun hmarks 0
  have hsup : ∀ᵐ z ∂(d'.1.2.1 : Measure ℂ), ‖z‖ ≤ 1 := by
    rw [ae_iff]
    convert hd'.1 using 2
    ext z
    simp
  have hm : (d.1.2.1 : Measure ℂ) = (d'.1.2.1 : Measure ℂ).map (autMap g) := by
    rw [ha]
    exact Measure.map_congr (hsup.mono fun z hz => hg (mem_closedBall_zero_iff.2 hz))
  have hr : ‖d.2‖ = 1 ↔ ‖d'.2‖ = 1 := by
    constructor
    · intro h
      obtain ⟨h2,h3⟩ := mark_map hf hc hk (Or.inl h.le)
      refine le_antisymm h2 (not_lt.1 fun h4 => ?_)
      rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
      have h5 := P88.autMap_lt g h4
      rw [← h3, h] at h5
      exact lt_irrefl _ h5
    · intro h
      obtain ⟨h2,h3⟩ := mark_map hf hc hk (Or.inr h.le)
      rw [h3, hg (mem_closedBall_zero_iff.2 h2)]
      exact P88.autMap_circle g h
  unfold rootedTest
  by_cases hd : ‖d'.2‖ = 1
  · rw [ite_eq_left (hr.2 hd), ite_eq_left hd]
    obtain ⟨h2,h3⟩ := mark_map hf hc hk (Or.inr hd.le)
    rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
    have hu : S05.unitField 2 d'.1 = autField 2 g (S05.unitField 2 d.1) := by
      rw [hfield]
      exact S03S2.chg_congr' 2
        (fun z hz => hg (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_indicator Metric.isOpen_ball.measurableSet, hm]
    have mI : Measurable ((Metric.ball (0 : ℂ) 1).indicator fun z =>
        F (centered 2 (S05.unitField 2 d.1) z d.2, b)) :=
      (hF.comp (((measurable_centered 2).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))).prodMk
          measurable_const)).indicator Metric.isOpen_ball.measurableSet
    rw [lintegral_map mI (P88.measurable_autMap g)]
    refine lintegral_congr_ae (hsup.mono fun z hz => ?_)
    dsimp only
    by_cases hz' : ‖z‖ < 1
    · rw [indicator_of_mem (mem_ball_zero_iff.2 (P88.autMap_lt g hz')),
        indicator_of_mem (mem_ball_zero_iff.2 hz'), hu,
        centered_aut 2 g _ hz' hd, ← h3]
    · rw [indicator_of_notMem (fun h => hz' ((aut_iff g hz).1 (mem_ball_zero_iff.1 h))),
        indicator_of_notMem (fun h => hz' (mem_ball_zero_iff.1 h))]
  · rw [ite_eq_right hd, ite_eq_right (mt hr.1 hd)]

end CriticalFK.P607
#print axioms CriticalFK.P607.rootedTest_invariant
