import CriticalFK.P96Pin
import CriticalFK.P40PlaneBridge
import CriticalFK.P40CircleBounds
import CriticalFK.P05ContinuousMeasurable
import IGBlueprint.Lib.N76_1ReflectionRead

/-! P96. Semicircle averages of the pinned field are `√2` times increments of the circle
averages of the whole-plane field, simultaneously for all centres and radii. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT MoT.S03F1
open LQGMetric (IsWholePlaneGFF circleAvg)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P96
open CriticalFK.S04

theorem evenTest_circle (x : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) (z : ℂ) :
    evenTest (V := ⊤) ⊤ (circleTest (U := ⊤) (x : ℂ) r n) z =
      √2 * circleTest (U := ⊤) (x : ℂ) r n z := by
  have h1 := IGBlueprint.Lib.N76_1Fin.circleTest_apply (U := ⊤) (z := (x : ℂ)) (n := n) hr
    (subset_univ _)
  have hs : circleTest (U := ⊤) (x : ℂ) r n (star z) = circleTest (U := ⊤) (x : ℂ) r n z := by
    rw [h1, h1]
    exact IGBlueprint.Lib.N76_1ReflectionRead.real_kernel_conj _ x r z
  change (√2)⁻¹ * (asTest ⊤ (circleTest (U := ⊤) (x : ℂ) r n) z +
    asTest ⊤ (fun z => circleTest (U := ⊤) (x : ℂ) r n (star z)) z) = _
  rw [asTest_apply le_rfl, exists_flip MoT.S03F2.top_star le_rfl, hs]
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -(circleTest (U := ⊤) (x : ℂ) r n z) * h2

theorem T4_circle (h : PlaneField) (x : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    T4 h (circleTest (U := ⊤) (x : ℂ) r n) =
      √2 * (h (circleTest (U := ⊤) (x : ℂ) r n) - circleAvg h 4 0) := by
  have he : evenTest (V := ⊤) ⊤ (circleTest (U := ⊤) (x : ℂ) r n) =
      √2 • circleTest (U := ⊤) (x : ℂ) r n := by
    ext z; exact evenTest_circle x hr n z
  unfold T4
  rw [evenFld_eval MoT.S03F2.top_star le_rfl, he, map_smul, shift_eval,
    (P40.circleTest_mass hr (subset_univ _)).2, smul_eq_mul]
  ring

/-- The deterministic reading. -/
theorem semicircle_T4 {h : PlaneField} (hh : P40.PlaneCircleGood h) (t x : ℝ) :
    semicircleAverage (T4 h) t x =
      √2 * (circleAvg h (Real.exp (-t)) (x : ℂ) - circleAvg h 4 0) := by
  have hr := Real.exp_pos (-t)
  refine IGBlueprint.Lib.N76_1CirclePatch.scalarLimit_eq ?_
  have hl := ((hh (x : ℂ) _ hr).1.sub_const (circleAvg h 4 0)).const_mul (√2)
  refine hl.congr fun n => ?_
  unfold circleTerm
  rw [ite_eq_left ⟨hr, subset_univ _⟩, T4_circle h x hr n]

/-- A version of the circle averages which is measurable and continuous for every field. -/
structure Version (H : ℝ → ℂ → PlaneField → ℝ) : Prop where
  ver : LQGMetric.DFGPS.IsCircleAvgVersion (id : PlaneField → PlaneField) S01.wholePlaneLaw H
  meas : ∀ r, 0 < r → ∀ z, Measurable (H r z)

theorem exists_version : ∃ H, Version H := by
  obtain ⟨H, h1, h2⟩ := P05.exists_measurable_circle_version P40.wholePlaneLaw_normalized.1
  exact ⟨H, h1, h2⟩

theorem Version.ae_all {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) :
    ∀ᵐ h ∂S01.wholePlaneLaw, ∀ r, 0 < r → ∀ z, H r z h = circleAvg h r z := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense P40.PositiveCircles
  have : Countable s := hs.to_subtype
  have he : ∀ᵐ h ∂S01.wholePlaneLaw, ∀ p : s,
      H p.val.val.2 p.val.val.1 h = circleAvg h p.val.val.2 p.val.val.1 :=
    ae_all_iff.mpr fun p => hH.ver.ae_eq _ p.val.property _
  filter_upwards [he, P40.plane_st2_good] with h he hg r hr z
  have hc : Continuous fun p : P40.PositiveCircles => H p.val.2 p.val.1 h :=
    ContinuousOn.comp_continuous (g := fun p : ℝ × ℂ => H p.1 p.2 h)
      (f := fun p : P40.PositiveCircles => (p.val.2, p.val.1)) (hH.ver.cont h)
      (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst)
      fun p => ⟨p.property, mem_univ _⟩
  exact congrFun (Continuous.ext_on hd hc (P40.circleAvg_continuous_positive hg.1)
    fun p hp => he ⟨p, hp⟩) ⟨(z, r), hr⟩

/-- Read off the version `H`, for every field. -/
def semi (H : ℝ → ℂ → PlaneField → ℝ) (t x : ℝ) (h : PlaneField) : ℝ :=
  √2 * (H (Real.exp (-t)) (x : ℂ) h - H 4 0 h)

theorem ae_semi {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) :
    ∀ᵐ h ∂S01.wholePlaneLaw, ∀ t x, semicircleAverage (T4 h) t x = semi H t x h := by
  filter_upwards [hH.ae_all, P40.ae_planeCircleGood] with h h1 h2 t x
  rw [semicircle_T4 h2, semi, h1 _ (Real.exp_pos _), h1 _ (by norm_num)]

theorem continuous_semi {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) (h : PlaneField) :
    Continuous fun p : ℝ × ℝ => semi H p.1 p.2 h := by
  have hg : Continuous fun p : ℝ × ℝ => (Real.exp (-p.1), (p.2 : ℂ)) := by fun_prop
  exact continuous_const.mul (((hH.ver.cont h).comp_continuous hg
    fun p => ⟨Real.exp_pos _, mem_univ _⟩).sub continuous_const)

theorem measurable_semi {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) (t x : ℝ) :
    Measurable (semi H t x) :=
  ((hH.meas _ (Real.exp_pos _) _).sub (hH.meas _ (by norm_num) _)).const_mul _

theorem measurable_semicircle (t x : ℝ) : Measurable fun h => semicircleAverage h t x :=
  (IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle ⊤).comp
    (measurable_id.prodMk (measurable_const (a := ((x : ℂ), Real.exp (-t)))))

end CriticalFK.P96
