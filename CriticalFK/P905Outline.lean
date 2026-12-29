import CriticalFK.P622Plan
import CriticalFK.P114Shift

/-! P905: two obligations for the boundary matching in P622. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P905
open S49 P622

/-- Length covariance for one normalized side. Scale the source measure,
pull its regularity back from the disk, and use disk-automorphism covariance
and `P114.label_add`. -/
def SideLabels : Prop := ∀ (A : ℝ) (I : Core) (d : S04.DiskState)
  (Δ : ST3.LoopCollection) (z : ℂ) (u s : ℝ),
  0 < A → SideOf A I d Δ z u → 0 < s → S04.CircleLength d.2.2 s →
  ∀ t, rootMap z (label 2 I.1 (u + t) / label 2 I.1 u) =
    S04.boundaryLabel d.2.2 (-1) t

/-- The prescribed punctured-chart identities extend to the circle.
Use continuity of the closed disk maps and of the ring charts, and density
of the punctured disk in its outer boundary. -/
def BoundaryValues : Prop := ∀ (v : ValidInput) (c : ClosedCharts v),
  (∀ w ∈ S04.boundaryCircle, S08.closureExtension (c.e false)
    (rootMap c.z₁ (w / label 2 v.r.core.1 c.u₁)) = v.M.symm (pt (c.b w))) ∧
  (∀ w ∈ S04.boundaryCircle, S08.closureExtension (c.e true)
    (rootMap c.z₂ (w / label 2 v.r.rim.core.1 c.u₂)) = v.M.symm (pt (c.c w)))

theorem Gap4_plan (hl : SideLabels) (hb : BoundaryValues) : P622.Gap4 := by
  intro v c t
  have hA : 0 < areaOf v.r :=
    ENNReal.toReal_pos v.state.2.1.ne' v.state.2.2.1.ne
  have hs := (valid_parameters v).1
  rw [← hl _ _ _ _ _ _ _ hA c.first hs v.lenFirst t,
    ← hl _ _ _ _ _ _ _ hA c.second hs v.lenSecond (v.q.2.2 - t)]
  have hm (I : Core) (u : ℝ) : label 2 I.1 u ∈ S04.boundaryCircle :=
    P91.label_mem _ (by show ‖(1 : ℂ)‖ = 1; simp) _
  rw [(hb v c).1 _ (hm _ _), (hb v c).2 _ (hm _ _)]
  apply congrArg (fun w => v.M.symm (pt w))
  have hr : ‖v.r.rim.1‖ ≤ radius 0 := by rw [c.radiusZero]; simp [radius]
  have ho := c.outer
  rw [← show ‖v.r.rim.1‖ = 0 by rw [c.radiusZero, norm_zero]] at ho
  have he := (v.hole.match_len 0 hr).2 c.c c.b ho c.inner (c.u₁ + t)
  change c.b (label 2 v.r.core.1 (c.u₁ + t)) =
    c.c (label 2 v.r.rim.core.1 (-(c.u₁ + t))) at he
  rw [he]
  congr 1
  rw [c.phase]
  have hp : c.u₂ + (Int.fract (-(c.u₁ + c.u₂)) - t) =
      -(c.u₁ + t) + (-⌊-(c.u₁ + c.u₂)⌋ : ℤ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [hp]
  exact (P114.label_int _ _ _ _).symm

#print axioms Gap4_plan
end CriticalFK.P905
