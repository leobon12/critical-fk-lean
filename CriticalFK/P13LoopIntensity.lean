import CriticalFK.P13BridgeGeometry
import CriticalFK.P13TimeIntegral
import CriticalFK.P13PoissonCollection

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.P13
open ST3

abbrev RootData := ℂ × ℝ × WPath

def soupParam (p : RootData) : ParametrizedLoop := bridgeParam p.1 p.2.1 (complexPath p.2.2)
def soupBridge (p : RootData) : Loop := loopOf (soupParam p)
def disc (R : ℝ) : Set Sphere := OnePoint.some '' Metric.ball (0 : ℂ) R

def stays (R : ℝ) (p : RootData) : Prop := (soupBridge p).trace ⊆ disc R

lemma soupParam_measurable : @Measurable RootData ParametrizedLoop _ (borel ParametrizedLoop)
    soupParam := by
  let : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  change Measurable (fun p : RootData => AddCircle.liftIco (1 : ℝ) 0
    (fun u => (OnePoint.some (bridgeC p.1 p.2.1 (complexPath p.2.2) u) : Sphere)) s)
  unfold AddCircle.liftIco
  apply Continuous.measurable
  unfold bridgeC complexPath
  dsimp only [ContinuousMap.coe_mk, Function.comp_apply, Set.domRestrict]
  fun_prop

lemma soupBridge_measurable : Measurable soupBridge := by
  let : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
  exact loopOf_continuous.measurable.comp soupParam_measurable

lemma stays_measurable (R : ℝ) : MeasurableSet {p | stays R p} := by
  let : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
  have ho : IsOpen (disc R) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ : IsCompact (univ : Set LoopCircle)) ho).measurableSet
  convert soupParam_measurable h using 1
  ext p
  simp only [mem_preimage, mem_ofPred_eq, stays, soupBridge, trace_loopOf, range_subset_iff, MapsTo,
    mem_univ, forall_const]

def timeDensity (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (4 * Real.pi * t ^ 2))
def rootMeasure : Measure RootData :=
  volume.prod ((volume.restrict (Ioi 0)).prod (BouRabeeGwynne.euclideanWienerLaw 2))
def loopIntensity (R : ℝ) : Measure Loop :=
  (rootMeasure.withDensity (fun p => if stays R p then timeDensity p.2.1 else 0)).map soupBridge

lemma density_measurable : Measurable timeDensity := by unfold timeDensity; fun_prop
lemma rootWeight_measurable (R : ℝ) :
    Measurable (fun p : RootData => if stays R p then timeDensity p.2.1 else 0) :=
  Measurable.ite (stays_measurable R) (density_measurable.comp measurable_snd.fst) measurable_const

lemma loopIntensity_integral (R : ℝ) (f : Loop → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂loopIntensity R) =
      ∫⁻ z : ℂ, ∫⁻ t : ℝ in Ioi 0, timeDensity t *
        ∫⁻ W, if stays R (z, t, W) then f (soupBridge (z, t, W)) else 0
          ∂BouRabeeGwynne.euclideanWienerLaw 2 := by
  have hmf : Measurable (fun p => f (soupBridge p)) := hf.comp soupBridge_measurable
  rw [loopIntensity, lintegral_map hf soupBridge_measurable,
    lintegral_withDensity_eq_lintegral_mul _ (rootWeight_measurable R) hmf]
  have hm : Measurable (fun p : RootData =>
      (if stays R p then timeDensity p.2.1 else 0) * f (soupBridge p)) :=
    (rootWeight_measurable R).mul (hf.comp soupBridge_measurable)
  simp only [Pi.mul_apply]
  rw [rootMeasure, lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro z
  have hmz : Measurable (fun p : ℝ × WPath =>
      (if stays R (z, p.1, p.2) then timeDensity p.1 else 0) * f (soupBridge (z, p.1, p.2))) :=
    hm.comp measurable_prodMk_left
  rw [lintegral_prod _ hmz.aemeasurable]
  apply lintegral_congr
  intro t
  rw [← lintegral_const_mul' _ _ (show timeDensity t ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro W
  by_cases h : stays R (z, t, W) <;> simp [h]

lemma loopIntensity_zero (R : ℝ) : loopIntensity R {a | ¬ 0 < a.diameter} = 0 := by
  have hA : MeasurableSet {a : Loop | ¬ 0 < a.diameter} :=
    (measurableSet_lt measurable_const diameter_continuous.measurable).compl
  rw [← lintegral_indicator_one hA, loopIntensity_integral _ _ (measurable_one.indicator hA)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro z
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he : (∫⁻ W, if stays R (z, t, W) then
      ({a : Loop | ¬ 0 < a.diameter}).indicator 1 (soupBridge (z, t, W)) else 0
        ∂BouRabeeGwynne.euclideanWienerLaw 2) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [bridge_midpoint_nonzero] with W hW
    have hd := bridge_diameter_pos z t ht (complexPath W) hW
    change 0 < (soupBridge (z, t, W)).diameter at hd
    simp [hd]
  rw [he, mul_zero]
  rfl

lemma stays_root (R : ℝ) (z : ℂ) (t : ℝ) (W : WPath) (h : stays R (z, t, W)) :
    z ∈ Metric.ball (0 : ℂ) R := by
  have hz := h (bridge_root_mem z t (complexPath W))
  simpa [disc] using hz

lemma timeDensity_le (t : ℝ) (ht : 0 < t) :
    timeDensity t ≤ ENNReal.ofReal (1 / t ^ 2) := by
  apply ENNReal.ofReal_le_ofReal
  apply one_div_le_one_div_of_le (sq_pos_of_pos ht)
  nlinarith [Real.pi_gt_three, sq_pos_of_pos ht]

lemma loopIntensity_large_finite (R ε : ℝ) (hε : 0 < ε) :
    loopIntensity R {a | ε < a.diameter} < ⊤ := by
  let X : WPath → ℝ := fun W => 8 * Real.pi * (pathSize (complexPath W) + 1)
  have hXm : Measurable X :=
    ((pathSize_continuous.measurable.comp complexPath_measurable).add_const 1).const_mul _
  have hXpos (W : WPath) : 0 < X W := by dsimp [X]; positivity [pathSize_nonneg (complexPath W)]
  have hXi : Integrable (fun W => X W ^ 2) (BouRabeeGwynne.euclideanWienerLaw 2) := by
    have h1 := complexPath_moment 1
    have h2 := complexPath_moment 2
    simp only [pow_one] at h1
    convert ((h2.add (h1.const_mul 2)).add (integrable_const 1)).const_mul ((8 * Real.pi) ^ 2) using 1
    funext W
    dsimp [X]
    ring
  let C : ℝ≥0∞ := ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (1 / t ^ 2) *
    ∫⁻ W, if ε < Real.sqrt t * X W then (1 : ℝ≥0∞) else 0
      ∂BouRabeeGwynne.euclideanWienerLaw 2
  have hC : C < ⊤ := time_tail_finite X hXm hXpos hXi ε hε
  have hA : MeasurableSet {a : Loop | ε < a.diameter} :=
    measurableSet_lt measurable_const diameter_continuous.measurable
  rw [← lintegral_indicator_one hA, loopIntensity_integral _ _ (measurable_one.indicator hA)]
  have hbound : (∫⁻ z : ℂ, ∫⁻ t : ℝ in Ioi 0, timeDensity t *
      ∫⁻ W, if stays R (z, t, W) then
        ({a : Loop | ε < a.diameter}).indicator 1 (soupBridge (z, t, W)) else 0
          ∂BouRabeeGwynne.euclideanWienerLaw 2) ≤
        ∫⁻ z : ℂ, (Metric.ball (0 : ℂ) R).indicator (fun _ => C) z := by
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · rw [indicator_of_mem hz]
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      apply mul_le_mul' (timeDensity_le t ht)
      apply lintegral_mono
      intro W
      dsimp only
      by_cases hs : stays R (z, t, W)
      · rw [ite_eq_left hs]
        by_cases hd : ε < (soupBridge (z, t, W)).diameter
        · rw [indicator_of_mem (show soupBridge (z, t, W) ∈ {a : Loop | ε < a.diameter} from hd)]
          have hb := bridge_diameter_bound z t (complexPath W)
          have hx : (soupBridge (z, t, W)).diameter ≤ Real.sqrt t * X W := by
            apply hb.trans
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg t)
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
              (by positivity : 0 ≤ 8 * Real.pi)
          rw [ite_eq_left (hd.trans_le hx)]
          rfl
        · rw [indicator_of_notMem (show soupBridge (z, t, W) ∉ {a : Loop | ε < a.diameter} from hd)]
          exact bot_le
      · rw [ite_eq_right hs]
        exact bot_le
    · rw [indicator_of_notMem hz]
      have hs (t : ℝ) (W : WPath) : ¬ stays R (z, t, W) := fun h => hz (stays_root R z t W h)
      simp only [ite_eq_right (hs _ _), lintegral_zero, mul_zero]
      exact le_rfl
  apply lt_of_le_of_lt hbound
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const]
  apply ENNReal.mul_lt_top hC
  simpa using (measure_ball_lt_top : volume (Metric.ball (0 : ℂ) R) < ⊤)

end CriticalFK.P13
