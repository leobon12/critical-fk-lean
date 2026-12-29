import CriticalFK.P616Centre
import CriticalFK.P54CylinderGood

/-! P616, the area of the disk outside a neighbourhood of the mark, compared path by path with the area of the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P616
open MoT MoT.S03F1 MoT.S03S2 CriticalFK.S49

theorem area_eq {U : Window} (h : Fld U) : S41.area 2 h = S01.criticalChaos h := ite_eq_left rfl

/-- Adding a continuous function which is at most `c` on a set multiplies the area of the set at most by `e^{2c}`. -/
theorem area_add_le {U : Window} {h : Fld U} (H : P47.CriticalGood h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) {c : ℝ} {A : Set ℂ}
    (hA : MeasurableSet A) (hc : ∀ z ∈ A, u z ≤ c) :
    S01.criticalChaos (h + regular U u) A ≤ ENNReal.ofReal (Real.exp (2 * c)) * S01.criticalChaos h A := by
  rw [P47.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2.2 hu), withDensity_apply _ hA, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by have := hc z hz; linarith))

/-- `z ↦ e^{-T} z`, projected to the disk `‖u‖ ≤ e^{-1}`. -/
def clip (T : ℝ) (z : ℂ) : ℂ := ((min 1 (Real.exp (T - 1) / ‖z‖) : ℝ) : ℂ) * dil T z

theorem clip_eq {T : ℝ} {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ ≤ Real.exp (T - 1)) : clip T z = dil T z := by
  rw [clip, min_eq_left ((one_le_div (norm_pos_iff.2 hz)).2 h), Complex.ofReal_one, one_mul]

theorem exp_split (T : ℝ) : Real.exp (-T) * Real.exp (T - 1) = Real.exp (-1) := by
  rw [← Real.exp_add]; congr 1; ring

theorem norm_clip (T : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖clip T z‖ ≤ Real.exp (-1) := by
  have h := norm_pos_iff.2 hz
  rw [clip, norm_mul, Complex.norm_real, norm_dil, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
  calc min 1 (Real.exp (T - 1) / ‖z‖) * (Real.exp (-T) * ‖z‖) ≤ Real.exp (T - 1) / ‖z‖ * (Real.exp (-T) * ‖z‖) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = Real.exp (-T) * Real.exp (T - 1) := by field_simp
    _ = _ := exp_split T

theorem clip_cont (T : ℝ) : ContinuousOn (clip T) (points deletedPlane) := by
  have h : ContinuousOn (fun z : ℂ => min 1 (Real.exp (T - 1) / ‖z‖)) (points deletedPlane) :=
    (continuous_const.min continuous_id).comp_continuousOn
      (continuousOn_const.div continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (mem_del.1 hz))
  exact (Complex.continuous_ofReal.comp_continuousOn h).mul (dil_diff T).continuous.continuousOn

/-- **The part of the disk at the distance at least 1 from the circle**, in the chart centred at the maximum: its area is at most `e^{2S}` times the area
of the sphere with the same paths. `S` bounds the harmonic part on `‖u‖ ≤ e^{-1}`; its law does not depend on the perimeter. -/
theorem inner_area {w : Paths} (hw : Continuous (deficit w)) {a : Mode → ℝ} (ha : Fine a) (l M : ℝ) (Y : PlaneField) {S : ℝ}
    (hS : ∀ u : ℂ, ‖u‖ ≤ Real.exp (-1) → harm a u ≤ S) {X : S01.CylinderField}
    (hX : X = twoEndedAt (edgeValue l (latSum (Y, a)) + M, (w.1, w.2, dilY (lastTime w M) Y))) (hg : P47.CriticalGood X)
    {A : Set ℂ} (hA : MeasurableSet A) :
    S01.criticalChaos (chg 2 (coreWin (lastTime w M - 1)) (dil (lastTime w M)) (polarDisk l (w, latSum (Y, a), M))) A ≤
      ENNReal.ofReal (Real.exp (2 * S)) * S01.criticalChaos X A := by
  set T := lastTime w M
  have cu : ContinuousOn (fun z => harm a (clip T z)) (points deletedPlane) := ha.cont.comp (clip_cont T)
    fun z hz => mem_ball_zero_iff.2 ((norm_clip T (mem_del.1 hz)).trans_lt (by rw [Real.exp_lt_one_iff]; norm_num))
  have e : chg 2 (coreWin (T - 1)) (dil T) (polarDisk l (w, latSum (Y, a), M)) =
      restrictField (coreWin (T - 1)) (X + regular deletedPlane fun z => harm a (clip T z)) := by
    rw [centred hw ha l M Y (by linarith : T - 1 ≤ T), ← hX, rest_add (core_le _), rest_reg (core_le _) (loc_cont cu)]
    congr 1
    refine reg_congr fun z hz => ?_
    obtain ⟨h0, h1⟩ := mem_core.1 hz
    show harm a (dil T z) = harm a (clip T z)
    rw [clip_eq h0 h1.le]
  have hg2 := P47.criticalGood_add hg cu
  have hn : S01.criticalChaos (X + regular deletedPlane fun z => harm a (clip T z)) ≠ 0 := fun h => by
    have := hg2.2.1.2.2 (points deletedPlane) deletedPlane.isOpen subset_rfl ⟨1, mem_del.2 one_ne_zero⟩
    rw [h] at this; exact lt_irrefl _ this
  rw [e, P54.criticalChaos_restrict_nonzero (core_le _) hn]
  refine (Measure.restrict_apply_le _ _).trans ?_
  have h0 : S01.criticalChaos (X + regular deletedPlane fun z => harm a (clip T z)) A =
      S01.criticalChaos (X + regular deletedPlane fun z => harm a (clip T z)) (A ∩ points deletedPlane) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc _ ≤ _ := measure_mono (fun z hz => by
            by_cases h : z ∈ points deletedPlane
            · exact Or.inl ⟨hz, h⟩
            · exact Or.inr h : A ⊆ A ∩ points deletedPlane ∪ (points deletedPlane)ᶜ)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hg2.1.1.1, add_zero])
  rw [h0]
  refine (area_add_le hg cu (hA.inter deletedPlane.isOpen.measurableSet) fun z hz => hS _ (norm_clip T (mem_del.1 hz.2))).trans ?_
  gcongr
  exact inter_subset_left

end CriticalFK.P616
