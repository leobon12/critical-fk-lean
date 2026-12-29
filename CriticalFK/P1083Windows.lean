import CriticalFK.P1024MomentLimit
import CriticalFK.P39Surrounding
import CriticalFK.P38PlaneExhaustion
import CriticalFK.P38PointBranch
import CriticalFK.P38ConformalRadius

/-! Concrete shape windows and their point-branch occupation counts. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1083
open S10 P203

abbrev WindowIndex := ℕ × ℚ × ℚ × ℕ

def branchRadius (U : Window) (c : ℝ) (z : ℂ) (n : ℕ) (k : Fld U) : ℝ :=
  P38.conformalRadius (P38.pointState U c k z n).1 z

def shapeWindow (q : ℝ) (i : WindowIndex) : Set S10.Wall :=
  {W | 0 < (i.2.1 : ℝ) ∧ q * (i.2.2.1 : ℝ) ≤ (i.2.1 : ℝ) ∧
    W.loop.trace ⊆ S43.disk ((i.2.2.2 : ℝ) + 1) ∧
    rationalPoint i.1 ∈ InteractingSLE.WangWu.jordanIn (P39.planeTrace W.loop) ∧
    (i.2.1 : ℝ) ≤ P39.conformalRadius W.loop (rationalPoint i.1) ∧
    P39.conformalRadius W.loop (rationalPoint i.1) < (i.2.2.1 : ℝ)}

def occupation (U : Window) (c : ℝ) (z : ℂ) (a b : ℝ) (k : Fld U) : ℝ≥0∞ :=
  if z ∈ points U then
    ∑' n : ℕ, if a ≤ branchRadius U c z n k ∧
      branchRadius U c z n k < b then (1 : ℝ≥0∞) else 0
  else 0

theorem measurableSet_shapeWindow (q : ℝ) (i : WindowIndex) :
    MeasurableSet (shapeWindow q i) := by
  have hm : Measurable (fun W : S10.Wall => (W.loop, rationalPoint i.1)) :=
    P206.measurable_wallCode.fst.prodMk measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_wallTrace_subset_open
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)).inter
      ((hm P39.plane_inside_membership_measurable).inter
        ((measurableSet_le measurable_const (P39.conformalRadius_measurable.comp hm)).inter
          (measurableSet_lt (P39.conformalRadius_measurable.comp hm) measurable_const)))))

theorem shapeWindow_spatial (q : ℝ) (i : WindowIndex) :
    ∀ W ∈ shapeWindow q i, W.loop.trace ⊆ S43.disk ((i.2.2.2 : ℝ) + 1) :=
  fun _ h => h.2.2.1

theorem shapeWindow_cover {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (W : S10.Wall) (hW : W.Valid) (hp : pole ∉ W.loop.trace) :
    ∃ i : WindowIndex, W ∈ shapeWindow q i := by
  have hj := P39.planeTrace_jordan hW.1 hp
  have hs := InteractingSLE.WangWu.JordanSides hj
  obtain ⟨j, hjz⟩ := P202.denseRange_rationalPoint.exists_mem_open hs.1 hs.2.2.2.1
  let r := P39.conformalRadius W.loop (rationalPoint j)
  have hr : 0 < r := P38.conformalRadius_pos (P39.jordan_disky hj hjz)
  have hqr : q * r < r := by nlinarith
  obtain ⟨b, hrb, hbr⟩ := exists_rat_btwn ((lt_div_iff₀ hq0).2 (by nlinarith : r * q < r))
  have hqb : q * (b : ℝ) < r := by
    have := (lt_div_iff₀ hq0).1 hbr
    nlinarith
  obtain ⟨a, hqa, har⟩ := exists_rat_btwn hqb
  have ha : 0 < (a : ℝ) := (mul_pos hq0 (hr.trans hrb)).trans hqa
  obtain ⟨R, hR⟩ := P38.loop_trace_bounded_in_plane hp
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨(j, a, b, N), ha, hqa.le, ?_, hjz, har.le, hrb⟩
  exact hR.trans (P38.disk_mono (by linarith))

end CriticalFK.P1083
