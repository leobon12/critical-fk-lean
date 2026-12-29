import CriticalFK.S07DefsCanonical
import CriticalFK.P142Main

/-! The target generator, including the zero-label convention and degenerate
boundary measures. No diffuse-measure assumption is needed at label zero. -/

noncomputable section
open Set MeasureTheory
namespace CriticalFK.P149
open S07

theorem boundaryLabel_zero (ν : Measure ℂ) (x : ℂ) :
    S04.boundaryLabel ν x 0 = x := by
  have he : {u : ℝ | u ∈ Icc 0 1 ∧
      ENNReal.ofReal (Int.fract (0 : ℝ)) * ν univ ≤ ν (S04.initialArc x u)} = Icc 0 1 := by
    ext u
    simp
  rw [S04.boundaryLabel, he, csInf_Icc (by norm_num : (0 : ℝ) ≤ 1)]
  simp [S04.circleFrom]

theorem parentComponent_point_zero (d : S05.MarkedD) (a : Side) :
    (parentComponent d).point (toBool a) 0 = d.2 := by
  simp only [S05.Component.point, parentComponent]
  cases a <;> simp [S07.toBool, boundaryLabel_zero]

theorem occurrenceImage_target {D : Type} (b : Branch D)
    (hEnd : ∀ a, 1 < contourEnd (branchPath b) a)
    (hzero : ∀ a, b.parent.point (toBool a) 0 = b.parent.chart b.parent.target)
    (u : Occurrence (branchPath b)) (hu : IsTargetCopy (branchPath b) u) :
    occurrenceImage b u = b.parent.chart b.parent.target := by
  rcases hu with hu | hu
  · simp [occurrenceImage, hu, contourHeight, hzero]
  · simp [occurrenceImage, hu, not_le.mpr (hEnd u.val.1)]

/-- Every target copy in an actual readout has the prescribed target image.
This is simultaneous over both side endpoints. -/
theorem cutReadout_target_image (γ : ℝ) (p : CutSample)
    (hreg : CornerRegular (branchPath (cutReadout γ p)))
    (u : Occurrence (branchPath (cutReadout γ p)))
    (hu : IsTargetCopy (branchPath (cutReadout γ p)) u) :
    occurrenceImage (cutReadout γ p) u = p.1.2 := by
  apply occurrenceImage_target (cutReadout γ p)
    (fun a => (P142.D5_2_of.1.2.2.2 _ hreg a).1) _ u hu
  exact fun a => parentComponent_point_zero p.1 a

end CriticalFK.P149
