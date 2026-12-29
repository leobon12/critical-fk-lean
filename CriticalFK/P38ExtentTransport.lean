import CriticalFK.P38CellExtent
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-! Compact containment in the unit chart gives a uniform outer-size
quantile for a fresh point cell in any bounded simply connected domain. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal MoT.S05M2
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10

theorem containedPointCell_conformal_image {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {A : Layer} {z : ℂ} {r R : ℝ}
    (hb : MapsTo f (ball z r) (ball (f z) R))
    (hc : ContainedPointCell U (conformalPullLayer U V f A) z r) :
    ContainedPointCell V A (f z) R := by
  obtain ⟨i, hi, hsub⟩ := hc
  let n : {n : ℕ // CellIndex U (conformalPullLayer U V f A) n} :=
    ⟨i, P202.index_of_mem hi⟩
  refine ⟨conformalCellEquiv hf A n, conformalPullLayer_image_mem_cell hf A hi, ?_⟩
  rw [← conformalCellEquiv_domain hf A n]
  rintro _ ⟨w, hw, rfl⟩
  exact hb (hsub hw)

theorem normalized_chart_growth {ρ : ℝ} (hρ : ρ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ U : Window, S43.BoundedDisk U → ∀ z ∈ points U,
      MapsTo (rmap U z) (ball 0 ρ) (ball z (M * conformalRadius U z)) := by
  let K := QuantumZipper.CA.Koebe.koebeDistExp
  let D := (1 - ρ) ^ (-K)
  have hD : 0 < D := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨D + 1, by positivity, ?_⟩
  intro U hU z hz w hw
  have hd := boundedDisk_disky hU hz
  have hf := (rmap_norm hd).1
  have hwρ : ‖w‖ < ρ := by simpa only [mem_ball, dist_zero_right] using hw
  have hw1 : ‖w‖ < 1 := hwρ.trans hρ
  have hp : (1 - ‖w‖) ^ (-K) ≤ D := by
    apply Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
    exact neg_nonpos.2 QuantumZipper.CA.Koebe.koebeDistExp_pos.le
  have hg := QuantumZipper.CA.Koebe.norm_sub_le_growth_global hf.1 hf.2.injOn
    (show w ∈ ball (0 : ℂ) 1 by simpa only [mem_ball, dist_zero_right] using hw1)
  rw [(rmap_norm hd).2.1] at hg
  simp only [dist_zero_right, div_one] at hg
  have hr := conformalRadius_pos hd
  have hle : ‖rmap U z w - z‖ ≤ conformalRadius U z * D := by
    apply hg.trans
    calc
      ‖w‖ * (conformalRadius U z * (1 - ‖w‖) ^ (-K)) ≤
          1 * (conformalRadius U z * (1 - ‖w‖) ^ (-K)) :=
        mul_le_mul_of_nonneg_right hw1.le (by positivity)
      _ ≤ conformalRadius U z * D := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hp hr.le
  rw [mem_ball, dist_eq_norm]
  exact hle.trans_lt (by nlinarith)

theorem uniform_root_cell_extent (h : S43.U6_1a) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ U : Window, S43.BoundedDisk U → ∀ z ∈ points U, ∀ c : ℝ,
      (gffLaw U (fun _ => c))
        {k | ¬ ContainedPointCell U (rootLayer U c k) z (M * conformalRadius U z)}
        ≤ ENNReal.ofReal ε := by
  obtain ⟨ρ, _, hρ, hquant⟩ := exists_unit_containedPointCell_quantile h hε
  obtain ⟨M, hM, hgrowth⟩ := normalized_chart_growth hρ
  refine ⟨M, hM, ?_⟩
  intro U hU z hz c
  have hunit := roundWindow_boundedDisk (show (0 : ℝ) < 1 by norm_num)
  have hd := boundedDisk_disky hU hz
  have hf : IsConformalBijection (rmap U z) (points (roundWindow 1)) (points U) := by
    change IsConformalBijection (rmap U z) (ball 0 1) (points U)
    simpa only [boundedDisk_component hU hz] using (rmap_norm hd).1
  have hgap : 0 < 2 * heightGap := by unfold heightGap; positivity
  have he := s43_twoValued_conformal_plane h hunit hU hf c
    (2 * heightGap) (2 * heightGap) hgap hgap (by linarith)
  have hm : MeasurableSet {k : Fld (roundWindow 1) |
      ¬ ContainedPointCell (roundWindow 1) (rootLayer (roundWindow 1) c k) 0 ρ} :=
    ((measurable_const.prodMk (measurable_rootLayer h.1 (roundWindow 1) c))
      (measurableSet_containedPointCell 0 ρ)).compl
  have hmap := gff_map_distPullback_const (P202.admissible_of_dirichlet (Or.inl hunit))
    (P202.admissible_of_dirichlet (Or.inl hU)) hf c
  have hprob := (hquant c).le
  rw [← hmap, Measure.map_apply (measurable_distPullback hf) hm] at hprob
  apply le_trans (measure_mono_ae ?_) hprob
  filter_upwards [he] with k hk hbad hgood
  apply hbad
  have hc := (containedPointCell_congr hk.1 0 ρ).1 hgood
  have hg : MapsTo (rmap U z) (ball 0 ρ)
      (ball (rmap U z 0) (M * conformalRadius U z)) := by
    rw [(rmap_norm hd).2.1]
    exact hgrowth U hU z hz
  simpa only [(rmap_norm hd).2.1] using containedPointCell_conformal_image hf hg hc

#print axioms uniform_root_cell_extent
end CriticalFK.P38
