import CriticalFK.P48ChartTransition
import AllChargeCovariance.StatementDiffeo

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def chartJacobian (f : Sphere → Sphere) (i j : Bool) (z : ℂ) : ℝ :=
  ground (chartRead f i j z) / ground z * (fderiv ℝ (chartRead f i j) z).toLinearMap.det

theorem smoothMap_chartAt {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j : Bool) {z : ℂ} (hz : f (chartPoint i z) ≠ chartPole j) :
    ContDiffAt ℝ (⊤ : ℕ∞) (chartRead f i j) z :=
  (hf.2 i j z hz).contDiffAt ((chartDomain_isOpen hf.1 i j).mem_nhds hz)

theorem chartRead_change (f : Sphere → Sphere) (i j k l : Bool) {z : ℂ}
    (hx : chartPoint i z ≠ chartPole k) (hy : f (chartPoint i z) ≠ chartPole l) :
    chartRead f i j z =
      chartTransition l j (chartRead f k l (chartTransition i k z)) := by
  rw [← chartCoordinate_chartPoint l j]
  unfold chartRead
  rw [← chartCoordinate_chartPoint i k, chartPoint_coordinate k hx,
    chartPoint_coordinate l hy]

theorem chartJacobian_change {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j k l : Bool) {z : ℂ} (hx : chartPoint i z ≠ chartPole k)
    (hy : f (chartPoint i z) ≠ chartPole j) (hy' : f (chartPoint i z) ≠ chartPole l) :
    chartJacobian f i j z = chartJacobian f k l (chartTransition i k z) := by
  let v := chartTransition i k z
  let w := chartRead f k l v
  have hv : chartPoint k v = chartPoint i z := by
    rw [show v = chartCoordinate k (chartPoint i z) from (chartCoordinate_chartPoint i k z).symm]
    exact chartPoint_coordinate k hx
  have hw : chartPoint l w = f (chartPoint i z) := by
    change chartPoint l (chartCoordinate l (f (chartPoint k v))) = _
    rw [hv, chartPoint_coordinate l hy']
  have hA := (chartTransition_smoothAt i k hx).differentiableAt (by simp)
  have hB := (smoothMap_chartAt hf k l (by rw [hv]; exact hy')).differentiableAt (by simp)
  have hC := (chartTransition_smoothAt l j (by rw [hw]; exact hy)).differentiableAt (by simp)
  have he : chartRead f i j =ᶠ[𝓝 z]
      fun a => chartTransition l j (chartRead f k l (chartTransition i k a)) := by
    filter_upwards [(isOpen_ne_fun (chartPoint_continuous i) continuous_const).mem_nhds hx,
      (chartDomain_isOpen hf.1 i l).mem_nhds hy'] with a ha hb
    exact chartRead_change f i j k l ha hb
  have hder := (hC.hasFDerivAt.comp z (hB.hasFDerivAt.comp z hA.hasFDerivAt)).congr_of_eventuallyEq he
  have hdet : (fderiv ℝ (chartRead f i j) z).toLinearMap.det =
      (fderiv ℝ (chartTransition l j) w).toLinearMap.det *
        ((fderiv ℝ (chartRead f k l) v).toLinearMap.det *
          (fderiv ℝ (chartTransition i k) z).toLinearMap.det) := by
    rw [hder.fderiv]
    change LinearMap.det (_ ∘ₗ (_ ∘ₗ _)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
  have hJ1 := chartTransition_jacobian i k hx
  have hJ2 := chartTransition_jacobian l j (by rw [hw]; exact hy)
  change ground v * _ = ground z at hJ1
  change ground (chartTransition l j w) * _ = ground w at hJ2
  have hD1 : (fderiv ℝ (chartTransition i k) z).toLinearMap.det = ground z / ground v :=
    (eq_div_iff (ne_of_gt (ground_pos v))).mpr (by nlinarith [hJ1])
  have hD2 : (fderiv ℝ (chartTransition l j) w).toLinearMap.det =
      ground w / ground (chartTransition l j w) :=
    (eq_div_iff (ne_of_gt (ground_pos _))).mpr (by nlinarith [hJ2])
  unfold chartJacobian
  rw [chartRead_change f i j k l hx hy', hdet]
  change ground (chartTransition l j w) / ground z * (_ * (_ * _)) =
    ground w / ground v * _
  rw [hD1, hD2]
  field_simp [ne_of_gt (ground_pos z), ne_of_gt (ground_pos v), ne_of_gt (ground_pos (chartTransition l j w))]
  rfl

theorem roundJacobian_chart {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j : Bool) {z : ℂ} (hz : f (chartPoint i z) ≠ chartPole j) :
    roundJacobian f (chartPoint i z) = chartJacobian f i j z := by
  let x := chartPoint i z
  have hx := ne_chartPole_chartIndex x
  have hy := ne_chartPole_chartIndex (f x)
  have h := chartJacobian_change hf i j (chartIndex x) (chartIndex (f x)) hx hz hy
  change chartJacobian f (chartIndex x) (chartIndex (f x))
    (chartCoordinate (chartIndex x) x) = _
  rw [chartCoordinate_chartPoint]
  exact h.symm

theorem chartJacobian_smoothAt {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j : Bool) {z : ℂ} (hz : f (chartPoint i z) ≠ chartPole j) :
    ContDiffAt ℝ (⊤ : ℕ∞) (chartJacobian f i j) z := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) ground := by
    unfold ground
    exact contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2)
      (fun z => by positivity)
  have hψ := smoothMap_chartAt hf i j hz
  exact ((hg.contDiffAt.comp z hψ).div hg.contDiffAt (ne_of_gt (ground_pos z))).mul
    (AllChargeCovariance.contDiff_det.contDiffAt.comp z (hψ.fderiv_right (by simp)))

end CriticalFK.P48
