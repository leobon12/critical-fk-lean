import CriticalFK.P905Outline
import CriticalFK.P601RootGeometry

/-! P905: length labels through the rooted disk coordinates of `SideOf`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P905
open S49 S04

/-- The root change and the rotation form one disk automorphism. -/
def sideAut (z p : ℂ) (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) : DiskAut :=
  P88.autM (P607.fromPoint z hz) (P88.autI (P625.rotation p hp))

theorem sideAut_map {z p : ℂ} (hz : ‖z‖ < 1) (hp : ‖p‖ = 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    autMap (sideAut z p hz hp) w = rootMap z (w / p) := by
  rw [sideAut, P88.autM_map _ _ hw, P625.rotation_inv, P607.fromPoint_map]

theorem sideAut_root {z p : ℂ} (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) :
    autMap (sideAut z p hz hp) p = -1 := by
  rw [sideAut_map hz hp hp.le, div_self (P91.circle_ne hp), rootMap_one hz]

theorem side_labels : SideLabels := by
  intro A I d Δ z u s hA H hs Hd t
  let k : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt A)⁻¹
  let ν : Measure ℂ := k • circleLen 2 I.1
  have hk0 : k ≠ 0 := by
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 (Real.sqrt_pos.2 hA))).ne'
  have hkT : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hν : ν boundaryCircleᶜ = 0 := by
    simp only [ν, Measure.smul_apply, P625.length_supported, smul_zero]
  have hp : ‖label 2 I.1 u‖ = 1 := P91.label_mem _ norm_one u
  let g := sideAut z (label 2 I.1 u) H.mem hp
  have hg (w : ℂ) (hw : ‖w‖ ≤ 1) :
      autMap g w = rootMap z (w / label 2 I.1 u) := sideAut_map H.mem hp hw
  have hf : Measurable (fun w : ℂ => rootMap z (w / label 2 I.1 u)) :=
    P601.measurable_rootMap.comp
      (measurable_const.prodMk (measurable_id.div_const _))
  have hmap : ν.map (autMap g) = (d.2.2 : Measure ℂ) := by
    rw [H.len, ← Measure.map_smul _ hf.aemeasurable]
    apply Measure.map_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with w hw
    exact hg w (show ‖w‖ ≤ 1 from (not_not.1 hw : ‖w‖ = 1).le)
  have Hν := P601.circle_pull g hν hmap Hd
  have hscale (x : ℂ) (v : ℝ) : boundaryLabel ν x v =
      boundaryLabel (circleLen 2 I.1) x v := P104.label_smul hk0 hkT _ _ _
  have he := P601.label_covariance hs Hν Hd g hmap
    (x := boundaryLabel ν 1 u) (P91.label_mem _ norm_one u) t
  rw [P114.label_add hs Hν norm_one, hscale, hscale] at he
  change autMap g (label 2 I.1 (u + t)) =
    boundaryLabel d.2.2 (autMap g (label 2 I.1 u)) t at he
  dsimp only [g] at he
  rw [sideAut_root H.mem hp] at he
  have hsum : ‖label 2 I.1 (u + t)‖ = 1 := P91.label_mem _ norm_one _
  rw [sideAut_map H.mem hp hsum.le] at he
  exact he

#print axioms side_labels
end CriticalFK.P905
