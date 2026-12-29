import CriticalFK.P2083Gap2
import CriticalFK.P2026Red
import CriticalFK.P1897
import CriticalFK.P1991Roots
import CriticalFK.P1899Rel
import CriticalFK.P1899Plan

/-! P2026, part 7: **two explorations with paired bases are alike** (`base_alike : BaseAlike`). Deterministic; `Ready` lists what is used of one exploration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2026
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11
open CriticalFK.P1602 hiding Full SliceAlike SharedSlices PooledShells
open K13 (Data Input IsExploration IsRoot rootCaller caller)
open P1868 (Full)

open P1899 (BaseAlike Pairs Off ForShellLaws ratio size disk fieldsAt)

/-- The exploration without the added field. -/
abbrev tour (r : Full) : P1832.Tour := (r.1.1,r.2)

/-- What is used of one exploration, for the similarity w ↦ z + a w. -/
structure Ready (z a : ℂ) (ha : a ≠ 0) (r : Full) : Prop where
  sound : P1992.Sound (tour r)
  draw : P1889.GoodDraw (tour r)
  bit : r.1.1.2.1.1.2.2 = false
  walls : P1897.SameW (P1917.aff z a ha) (comparisonWalls r.2.1.1.1) (comparisonWalls (P1915.pull z a r.2.1.1.1))
  sys : S10.SameSystem (P1018.mapSystem (P1991.move z a ha).symm (S10.walls false r.2.1.1.1)) (S10.walls false (P1915.pull z a r.2.1.1.1))

theorem moved_base {z a : ℂ} {r r' : Full} (h : P1990.Paired z a r.2.1.1 r'.2.1.1) : P1991.MovedBase z a r.2 r'.2 := by
  refine ⟨h.field,?_⟩
  have h1 := h.root
  split_ifs at h1 with h0
  · obtain ⟨rfl,rfl⟩ := h0
    have e : r'.2.1.1.1 = r.2.1.1.1 := h.field.trans (P2083.zoom_one _)
    have e2 : affineSphere 0 1 = id := by
      funext w
      cases w with
      | none => rfl
      | some w => exact congrArg OnePoint.some (by ring)
    rw [e, h1, e2]; rfl
  · exact h1

theorem ratio_log (i : ℕ) : -Real.log (ratio i) = i * Real.log 2 := by rw [Real.log_inv, neg_neg, Real.log_pow]

/-- The central loop in the chart. -/
theorem centre_trace {r : Full} (h : K13.Realizes r.1.1 r.2) : (rootView r.1).2.trace = wallTrace (comparisonWalls r.2.1.1.1) r.2.1.1.2.2.1 := by
  obtain ⟨W,h1,-,h3⟩ := h.central
  unfold wallTrace
  rw [h1]
  refine Eq.trans ?_ h3.symm
  change (r.1.1.2.1.1.2.1.map _).trace = _
  rw [P38.loop_map_trace, P705.gaugeMap_marks]; rfl

/-- **Two paired bases are alike.** -/
theorem base_alike {c : GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} (hS : Off S ρ) {r r' : Full} (h : Ready (shellShift c) (size c) (P1897.rad_ne c) r)
    (h' : Ready (shellShift c) (size c) (P1897.rad_ne c) r') (hF : BallChange S ρ (shellShift c) (size c) (ratio i) (fieldsAt r) (fieldsAt r'))
    (hp : P1990.Paired (shellShift c) (size c) r.2.1.1 r'.2.1.1) : BaseAlike c i S ρ r r' := by
  have ha : size c ≠ 0 := P1897.rad_ne c
  have E := moved_base hp
  have e : r'.2.1.1.1 = P1915.pull (shellShift c) (size c) r.2.1.1.1 := E.field
  have hM := P1991.matched_base ha (r := tour r) (r' := tour r') E h.sys
  obtain ⟨V,hV,-⟩ := h.draw.shown.tour
  obtain ⟨V',hV',-⟩ := h'.draw.shown.tour
  have n := hV.roots true
  have n' := hV'.roots true
  have ea : shellSphere c = P1917.aff (shellShift c) (size c) ha := P1897.shell_aff c
  have hR := P1992.root_match h.sound h'.sound hM n n'
  -- the domains of the blue roots
  have dom : (points (caller r.2.1 (rootCaller r.2.1 true)).node.domain : Set ℂ) =
      (fun w => shellShift c + size c * w) '' points (caller r'.2.1 (rootCaller r'.2.1 true)).node.domain := by
    have v := fun u : ℂ => P1864.mem_region (z := u) (h.draw.shown.charts _ n.1)
    have v' := fun u : ℂ => P1864.mem_region (z := u) (h'.draw.shown.charts _ n'.1)
    have key : ∀ w : ℂ, w ∈ points (caller r'.2.1 (rootCaller r'.2.1 true)).node.domain ↔
        shellShift c + size c * w ∈ points (caller r.2.1 (rootCaller r.2.1 true)).node.domain := fun w => by
      have h1 : S11.callerRegion (K13.alone r'.2.1) 0 (rootCaller r'.2.1 true) =
        affineSphere (shellShift c) (size c) ⁻¹' S11.callerRegion (K13.alone r.2.1) 0 (rootCaller r.2.1 true) := by
        rw [Homeomorph.image_symm, P1991.move_coe] at hR; exact hR
      exact (v' w).symm.trans ((by rw [h1]; rfl : _ ↔ pt (shellShift c + size c * w) ∈ S11.callerRegion (K13.alone r.2.1) 0 (rootCaller r.2.1 true)).trans (v _))
    ext u
    constructor
    · intro hu
      have e1 : shellShift c + size c * ((size c)⁻¹ * (u - shellShift c)) = u := by rw [mul_inv_cancel_left₀ ha]; ring
      exact ⟨(size c)⁻¹ * (u - shellShift c),(key _).2 (by rw [e1]; exact hu),e1⟩
    · rintro ⟨w,hw,rfl⟩; exact (key w).1 hw
  refine ⟨hF,⟨?_,?_,?_⟩,?_,⟨dom,n.2.1.trans n'.2.1.symm,(P1991.coin_match h.sound h'.sound hM n n').symm⟩,fun hr => ?_⟩
  · -- the fields near the ring
    have hW : ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (protoWindow : Set ℂ) := fun s hs => (hS.2 s hs).mono_right fun w hw => by
      have h2 : 1/2 < ‖w - 10‖ ∧ ‖w - 10‖ < 3 := hw
      show w ∈ Metric.ball (10:ℂ) 4
      rw [mem_ball_iff_norm]; linarith [h2.2]
    have h1 := hF.2 protoWindow hW
    rw [ratio_log] at h1
    exact Prod.ext h1 (congrArg (S10.localField protoWindow) hF.1)
  · exact hF.1
  · rw [centre_trace h.draw.shown, centre_trace h'.draw.shown, E.root, ea]
    have e2 : affineSphere (shellShift c) (size c) = P1917.aff (shellShift c) (size c) ha := ea
    rw [e2]
    exact image_preimage_eq _ (P1917.aff _ _ ha).surjective
  · have := h.walls
    rw [← e] at this
    unfold SameWalls
    rw [ea]; exact this
  · refine (red_iff (r := tour r') h'.draw h'.bit n').2 ?_
    have h1 := (red_iff (r := tour r) h.draw h.bit n).1 hr
    change Bornology.IsBounded (points (caller r.2.1 (rootCaller r.2.1 true)).node.domain) at h1
    rw [dom] at h1
    have e3 : (fun u : ℂ => (size c)⁻¹ * (u - shellShift c)) '' ((fun w => shellShift c + size c * w) '' points (caller r'.2.1 (rootCaller r'.2.1 true)).node.domain) =
        points (caller r'.2.1 (rootCaller r'.2.1 true)).node.domain := by
      rw [image_image]
      refine (image_congr fun w _ => ?_).trans (image_id _)
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha]; rfl
    change Bornology.IsBounded (points (caller r'.2.1 (rootCaller r'.2.1 true)).node.domain)
    rw [← e3]
    have hl : LipschitzWith ‖(size c)⁻¹‖₊ fun u : ℂ => (size c)⁻¹ * (u - shellShift c) := LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, sub_sub_sub_cancel_right]; rfl
    exact hl.isBounded_image h1

end CriticalFK.P2026
#print axioms CriticalFK.P2026.base_alike
