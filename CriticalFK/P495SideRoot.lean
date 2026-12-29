import CriticalFK.P495BoundaryUniform
import CriticalFK.P104Law
import CriticalFK.P91Marking

/-! P495: the root of a normalized pair disk is a boundary-label shift. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S04

theorem scaleDisk_length_label {A : ℝ} (hA : 0 < A) (d : DiskState) (x : ℂ) (t : ℝ) :
    boundaryLabel (S08.scaleDisk A d).2.2 x t = boundaryLabel d.2.2 x t := by
  change boundaryLabel (finiteVersion (ENNReal.ofReal (Real.sqrt A) • (d.2.2 : Measure ℂ))) x t = _
  haveI : IsFiniteMeasure (ENNReal.ofReal (Real.sqrt A) • (d.2.2 : Measure ℂ)) :=
    ⟨by simp only [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [P91.finiteVersion_coe]
  exact P104.label_smul (ENNReal.ofReal_ne_zero_iff.2 (Real.sqrt_pos.2 hA)) ENNReal.ofReal_ne_top _ _ _

theorem sideDisk_zero_root (z : PairSample) (side : Bool) : (sideDisk z side 0).1.2 = -1 :=
  P114.label_zero _ _

theorem sideDisk_eq_reroot {z : PairSample} (hs : 0 < z.1.1.1) (side : Bool) (t : ℝ) :
    sideDisk z side t = rerootDisk (sideDisk z side 0) t := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change boundaryLabel (pairDisk z side).2.2 (-1) t =
        boundaryLabel (S08.scaleDisk (z.1.1.1 ^ 2)⁻¹ (pairDisk z side)).2.2
          (boundaryLabel (pairDisk z side).2.2 (-1) 0) t
      rw [P114.label_zero, scaleDisk_length_label (by positivity)]
  · rfl

theorem sideDisk_label {z : PairSample} (hs : 0 < z.1.1.1) (side : Bool) (t u : ℝ) :
    (sideDisk z side t).label u =
      boundaryLabel (pairDisk z side).2.2 (boundaryLabel (pairDisk z side).2.2 (-1) t) u :=
  scaleDisk_length_label (by positivity) _ _ _

theorem boundaryOrientation_sideDisk (hO : CriticalFK.S48.BoundaryOrientation)
    {z : PairSample} (hs : 0 < z.1.1.1) (side : Bool) (hy : RegularDisk (sideDisk z side 0)) :
    ∃ ε > 0, ∃ K : ℕ, ∀ t (D : S08.Filling) (F : Frame D), K ≤ D.1 →
      BoundaryNear ε F (sideDisk z side t) → PositivePlacement (capSample F.cap) F.place := by
  obtain ⟨ε, hε, K, hK⟩ := boundaryOrientation_roots hO hy
  refine ⟨ε, hε, K, fun t D F hk hn => hK t D F hk ?_⟩
  rwa [← sideDisk_eq_reroot hs]

#print axioms boundaryOrientation_sideDisk
end CriticalFK.P495
