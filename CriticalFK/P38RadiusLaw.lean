import CriticalFK.P38RadiusTransport
import CriticalFK.P38RadiusTail
import CriticalFK.P38PlaneCoupling
import CriticalFK.P38ConformalIndices

/-! The distribution of the conformal-radius ratio in one point cell is
independent of the shape of the root domain. Charts need only be defined
on the open domains. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open S10

theorem smallPointCell_congr {U : Window} {A B : Layer}
    (he : A.trace = B.trace) (z : ℂ) (r : ℝ) :
    SmallPointCell U A z r ↔ SmallPointCell U B z r := by
  unfold SmallPointCell
  simp_rw [(P25.cell_congr he _).2]

theorem conformalPullLayer_cell_bijection {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer)
    (n : {n : ℕ // CellIndex U (conformalPullLayer U V f A) n}) :
    IsConformalBijection f (cell U (conformalPullLayer U V f A) n)
      (cell V A (conformalCellEquiv hf A n)) := by
  refine ⟨hf.1.mono (P202.cell_le' _ _ _), ?_,
    hf.2.injOn.mono (P202.cell_le' _ _ _), ?_⟩
  · intro z hz
    change f z ∈ points (cell V A (conformalCellEquiv hf A n))
    rw [← conformalCellEquiv_domain hf A n]
    exact ⟨z, hz, rfl⟩
  · intro z hz
    change z ∈ points (cell V A (conformalCellEquiv hf A n)) at hz
    rw [← conformalCellEquiv_domain hf A n] at hz
    exact hz

theorem smallPointCell_conformal {U V : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {A : Layer}
    (hA : ValidLayer V A) (hc : IsConnected (A.trace ∪ (points V)ᶜ))
    {z : ℂ} (hz : z ∈ points U) (δ : ℝ) :
    SmallPointCell U (conformalPullLayer U V f A) z (δ * conformalRadius U z) ↔
      SmallPointCell V A (f z) (δ * conformalRadius V (f z)) := by
  let B := conformalPullLayer U V f A
  have hB := conformalPullLayer_valid U V f A
  have hcB := conformalPullLayer_connected_plane hU hV hf hc
  have hp : 0 < ‖deriv f z‖ := norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hf.1 hf.2.injOn hz)
  have hroot := conformalRadius_conformal hU hV hf hz
  have hratio (i : ℕ) (hzi : z ∈ points (cell U B i)) :
      conformalRadius (cell U B i) z < δ * conformalRadius U z ↔
      conformalRadius (cell V A (conformalCellEquiv hf A ⟨i, P202.index_of_mem hzi⟩)) (f z) <
        δ * conformalRadius V (f z) := by
    let n : {n : ℕ // CellIndex U B n} := ⟨i, P202.index_of_mem hzi⟩
    have he := conformalRadius_conformal
      (boundedDisk_cell hU hB hcB n.property)
      (boundedDisk_cell hV hA hc (conformalCellEquiv hf A n).property)
      (conformalPullLayer_cell_bijection hf A n) hzi
    rw [he, hroot, show δ * (‖deriv f z‖ * conformalRadius U z) =
      ‖deriv f z‖ * (δ * conformalRadius U z) by ring]
    exact (mul_lt_mul_iff_right₀ hp).symm
  constructor
  · rintro ⟨i, hzi, hi⟩
    exact ⟨_, conformalPullLayer_image_mem_cell hf A hzi, (hratio i hzi).1 hi⟩
  · rintro ⟨j, hzj, hj⟩
    have hzoff : f z ∈ points (P201.off V A) :=
      (P201.mem_cel.1 (P201.mem_cell.1 hzj)).1
    have hzB : z ∈ points (P201.off U B) := by
      rw [conformalPullLayer_off hf]
      exact ⟨hz, hzoff⟩
    obtain ⟨i, hi⟩ := P202.exists_cell hzB
    have hzi := conformalPullLayer_image_mem_cell hf A hi
    have hij := P202.cell_unique hzi hzj
    refine ⟨i, hi, (hratio i hi).2 ?_⟩
    change conformalRadius (cell V A (P201.ix (P201.off V A) (f (rationalPoint i)))) (f z) < _
    rwa [hij]

theorem root_smallPointCell_probability_conformal (h : S43.U6_1a)
    {U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {z : ℂ} (hz : z ∈ points U) (c δ : ℝ) :
    (gffLaw U (fun _ => c)) {k | SmallPointCell U (rootLayer U c k) z
      (δ * conformalRadius U z)} =
    (gffLaw V (fun _ => c)) {k | SmallPointCell V (rootLayer V c k) (f z)
      (δ * conformalRadius V (f z))} := by
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  have he := s43_twoValued_conformal_plane h hU hV hf c
    (2 * heightGap) (2 * heightGap) hg hg (by linarith)
  have hP := (rootLayer_map h.1 hV c).2
  have hr := ae_of_ae_map (measurable_id.prodMk (measurable_rootLayer h.1 V c)).aemeasurable
    hP.2.2.1
  have hmap := gff_map_distPullback_const (P202.admissible_of_dirichlet (Or.inl hU))
    (P202.admissible_of_dirichlet (Or.inl hV)) hf c
  have hm : MeasurableSet {k : Fld U | SmallPointCell U (rootLayer U c k) z
      (δ * conformalRadius U z)} :=
    (measurable_const.prodMk (measurable_rootLayer h.1 U c))
      (measurableSet_smallPointCell z (δ * conformalRadius U z))
  rw [← hmap, Measure.map_apply (measurable_distPullback hf) hm]
  apply measure_congr
  filter_upwards [he, hr] with k hk hkr
  apply propext
  change SmallPointCell U (rootLayer U c (distPullback hf k)) z _ ↔ _
  exact (smallPointCell_congr hk.1 z _).trans
    (smallPointCell_conformal hU hV hf hkr.1 hkr.2.2.1 hz δ)

#print axioms smallPointCell_conformal
#print axioms root_smallPointCell_probability_conformal

end CriticalFK.P38
