import CriticalFK.P775Turns
import CriticalFK.P619Link
import CriticalFK.P619Shape
import CriticalFK.P612CutUnique

/-! P775: the perimeter of the inside of a cut is the one in the chart of the Riemann map. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P775
open S49 S08 P619
open ST3 (Loop)
open S04 (boundaryCircle)

abbrev Hole (r : Rec deletedPlane) : Prop := LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core

theorem ring_closed : ring 0 ∪ boundaryCircle ⊆ closedBall (0 : ℂ) 1 := fun u hu => by
  rcases hu with hu | hu
  · exact ball_subset_closedBall (ring_ball hu)
  · rw [mem_closedBall_zero_iff]; exact (show ‖u‖ = 1 from hu).le

/-- The Riemann map of a good loop, with its boundary values, is a ring chart of the inside. -/
theorem loop_ring {L : Loop} (h : Fine L) : ∃ ψ : ℂ → ℂ, RingChart 0 (inside L) (flat L.trace) (ψ 1) ψ ∧
    ∀ a : ChainShape, a.1 = normalizedMap L → EqOn (S49.seamChart (logRadius L) a) ψ (ring 0) := by
  obtain ⟨ψ, hc, hi, hd, hz, hb, hS, he, hr⟩ := loop_chart h
  refine ⟨ψ, ⟨by norm_num, hd.mono ring_ball, hc.mono ring_closed, hi.mono ring_closed, ?_, ?_, rfl⟩, fun a ha u hu => ?_⟩
  · rw [P615.ring_zero, (hi.mono ball_subset_closedBall).image_sdiff_subset (by simp), hb, image_singleton, hz]; rfl
  · rw [P615.circle_eq, hS]
  · rw [seam_eq hr ha, he (ring_ball hu)]

theorem inside_sub (L : Loop) : inside L ⊆ points deletedPlane := fun _ hz => MoT.S08K.mem_del.2 hz.2

/-- **The perimeter of the inside**, read through the Riemann map which fixes 0. -/
theorem core_perim {r : Rec deletedPlane} (H : Hole r) (hT : Turns r.core.1) :
    perim 2 r.core.1 = ell (logRadius r.1.2) (readCut r.1).2.2 r.1.1.1 := by
  have hF := hole_fine H
  obtain ⟨ψ, hR, he⟩ := loop_ring hF
  obtain ⟨b, hb, hI, -, -⟩ := H.inner
  -- compare from the side of `b`: the Riemann map is `b` turned by `c`
  obtain ⟨c, hc, hcb⟩ := P612.inner_chart_rotation hF.1 hF.2.2 hF.2.1 hb hR
  have h1 : chg 2 pWin (S49.seamChart (logRadius r.1.2) (readCut r.1).2.2) r.1.1.1 =
      chg 2 pWin (fun z => c * z) r.core.1 := by
    rw [hI, ← P612.inner_field_rotation (p' := 0) (h := r.1.1.1) hb (inside_sub _) hc hcb]
    refine S03S2.chg_congr' 2 ?_ _
    rw [P625.points_ring]
    exact fun u hu => he (readCut r.1).2.2 rfl hu
  rw [ell, h1, hT c hc]

/-- The perimeter of a valid cut does not depend on the root, for almost every cut. -/
theorem ae_turns (hT : E3_transfer) (h2 : E1_twoEnded) {J : Measure (Rec deletedPlane)}
    (hJ : SphereCut J) : ∀ᵐ r ∂J, Turns r.core.1 := by
  obtain ⟨J', hJ', hF⟩ := hT
  have he : J = J' := P612.Cut_unique_of deletedPlane pole (Or.inr ⟨rfl, rfl⟩) twoEnded whole around
    J J' h2.2.1 inferInstance hJ hJ'
  subst he
  exact ae_core hJ hF

end CriticalFK.P775
