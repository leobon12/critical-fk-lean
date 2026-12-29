import CriticalFK.P613Collar
import CriticalFK.P613Order
import IGBlueprint.Lib.N48_1FinSmall
import IGBlueprint.Lib.N64_8FinJor

/-! P613: a disk chart carries the region between the two loops to the region between their images. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3 InteractingSLE.WangWu

theorem flat_inner_eq {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    flat (loopInterior L) = jordanIn (flat L.trace) := P615.flat_interior hs hp

theorem flat_outer_eq {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    flat (outer L) = jordanOut (flat L.trace) := P615.flat_outer hs hp

theorem jordanOut_compl {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) :
    jordanOut J = (closure (jordanIn J))ᶜ := by
  rw [closure_jordanIn hJ]
  ext z
  simp only [mem_compl_iff, mem_union, jordanIn, jordanOut, mem_setOf_eq]
  tauto

theorem disk_closure_inside {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) :
    closure (jordanIn (flat L.trace)) ⊆ ball (0 : ℂ) 1 := by
  have hp := disk_trace_pole hsub
  have hK : IsCompact (flat L.trace) := (P611.pole_compact hs).1 hp
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn (P611.flat_nonempty hs) continuous_norm.continuousOn
  have hb : flat L.trace ⊆ closedBall (0 : ℂ) ‖z‖ := by
    intro w hw; rw [mem_closedBall_zero_iff]; exact hmax hw
  obtain ⟨w, hw, he⟩ := hsub hz
  have he' := OnePoint.coe_injective he
  rw [he', P615.points_ringWin] at hw
  exact (closure_minimal (Lib.N48_1Fin.jordanIn_ball (norm_nonneg z) hb)
    isClosed_closedBall).trans (closedBall_subset_ball hw.2)

theorem inner_full_image {L : Loop} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hc : ContinuousOn a (P615.cring 0)) (hi : InjOn a (P615.cring 0)) :
    a '' ball (0 : ℂ) 1 = jordanIn (flat L.trace) := by
  have he : P615.cring 0 = closedBall (0 : ℂ) 1 := by
    ext z; simp [P615.cring, norm_nonneg]
  rw [he] at hc hi
  rw [P615.cell_eq hc hi, ← P615.circle_eq, ha.edge]

theorem inner_zero {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hc : ContinuousOn a (P615.cring 0)) (hi : InjOn a (P615.cring 0)) : a 0 = 0 := by
  have hz : (0 : ℂ) ∈ jordanIn (flat L.trace) := by
    change (0 : ℂ) ∈ jordanIn (P39.planeTrace L)
    rw [← P615.flat_interior hs hp]; exact h0
  obtain ⟨z, hz, he⟩ := (inner_full_image ha hc hi).symm ▸ hz
  by_cases h : z = 0
  · simpa only [h] using he
  · have hr : z ∈ ring 0 := by rw [P615.ring_zero]; exact ⟨hz, h⟩
    have hm : a z ∈ inside L := ha.image ▸ mem_image_of_mem a hr
    exact (hm.2 he).elim

theorem nested_image_inside {M M₁ : Loop} (hs : M.IsSimple)
    (hsub : M.trace ⊆ pt '' points pWin) (hs₁ : M₁.IsSimple) (hp₁ : pole ∉ M₁.trace)
    {a : ℂ → ℂ} (hc : ContinuousOn a (P615.cring 0)) (hi : InjOn a (P615.cring 0))
    (he : M₁.trace = pt '' (a '' flat M.trace)) :
    a '' jordanIn (flat M.trace) = jordanIn (flat M₁.trace) := by
  have hJ : LQGMetric.JordanMap.IsJordanCurve (flat M.trace) :=
    P39.planeTrace_jordan hs (disk_trace_pole hsub)
  have hJ₁ : LQGMetric.JordanMap.IsJordanCurve (flat M₁.trace) :=
    P39.planeTrace_jordan hs₁ hp₁
  have hf : flat M₁.trace = a '' flat M.trace := by
    change pt ⁻¹' M₁.trace = _
    rw [he]
    exact preimage_image_eq _ (show Function.Injective pt from OnePoint.coe_injective)
  have hball := disk_closure_inside hs hsub
  have hcl : closure (jordanIn (flat M.trace)) ⊆ P615.cring 0 := by
    intro z hz
    exact ⟨norm_nonneg z, (mem_ball_zero_iff.1 (hball hz)).le⟩
  rw [hf] at hJ₁ ⊢
  apply Lib.N64_8Fin.image_in hJ hJ₁ (hc.mono hcl)
  · exact Lib.N11_4Tfr.isOpen_image (isOpen_jordanIn hJ)
      (hc.mono (subset_closure.trans hcl)) (hi.mono (subset_closure.trans hcl))
  · apply disjoint_left.2
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hwcl := mem_closure_jordanIn hJ hw
    exact hz.1 (hi (hcl hwcl) (hcl (subset_closure hz)) he ▸ hw)

theorem nested_image_closure {M M₁ : Loop} (hs : M.IsSimple)
    (hsub : M.trace ⊆ pt '' points pWin) (hs₁ : M₁.IsSimple) (hp₁ : pole ∉ M₁.trace)
    {a : ℂ → ℂ} (hc : ContinuousOn a (P615.cring 0)) (hi : InjOn a (P615.cring 0))
    (he : M₁.trace = pt '' (a '' flat M.trace)) :
    a '' closure (jordanIn (flat M.trace)) = closure (jordanIn (flat M₁.trace)) := by
  have hJ : LQGMetric.JordanMap.IsJordanCurve (flat M.trace) :=
    P39.planeTrace_jordan hs (disk_trace_pole hsub)
  have hJ₁ : LQGMetric.JordanMap.IsJordanCurve (flat M₁.trace) :=
    P39.planeTrace_jordan hs₁ hp₁
  have hf : flat M₁.trace = a '' flat M.trace := by
    change pt ⁻¹' M₁.trace = _
    rw [he]
    exact preimage_image_eq _ (show Function.Injective pt from OnePoint.coe_injective)
  rw [closure_jordanIn hJ, closure_jordanIn hJ₁, image_union,
    nested_image_inside hs hsub hs₁ hp₁ hc hi he, hf]

theorem outside_disk_eq {M : Loop} (hs : M.IsSimple) (hp : pole ∉ M.trace)
    (h0 : S08.surroundsZero M) :
    outside pWin M = ball (0 : ℂ) 1 \ closure (jordanIn (flat M.trace)) := by
  have hJ : LQGMetric.JordanMap.IsJordanCurve (flat M.trace) := P39.planeTrace_jordan hs hp
  have hz : (0 : ℂ) ∈ jordanIn (flat M.trace) := (flat_inner_eq hs hp) ▸ h0
  rw [outside, P615.points_ringWin, P615.ring_zero, flat_outer_eq hs hp, jordanOut_compl hJ]
  ext z
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hball, hn⟩
    exact ⟨⟨hball, fun he => hn (he ▸ subset_closure hz)⟩, hn⟩

theorem nested_image_outside {L M M₁ : Loop}
    (hL : L.IsSimple) (hpL : pole ∉ L.trace)
    (hM : M.IsSimple) (hsub : M.trace ⊆ pt '' points pWin) (hM0 : S08.surroundsZero M)
    (hM₁ : M₁.IsSimple) (hp₁ : pole ∉ M₁.trace) (hM₁0 : S08.surroundsZero M₁)
    {p : ℂ} {a : ℂ → ℂ} (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hc : ContinuousOn a (P615.cring 0)) (hi : InjOn a (P615.cring 0))
    (he : M₁.trace = pt '' (a '' flat M.trace)) :
    a '' outside pWin M = inside L ∩ flat (outer M₁) := by
  have hball := disk_closure_inside hM hsub
  have hbc : ball (0 : ℂ) 1 ⊆ P615.cring 0 :=
    fun z hz => ⟨norm_nonneg z, (mem_ball_zero_iff.1 hz).le⟩
  rw [outside_disk_eq hM (disk_trace_pole hsub) hM0,
    (hi.mono hbc).image_sdiff_subset hball, inner_full_image ha hc hi,
    nested_image_closure hM hsub hM₁ hp₁ hc hi he,
    inside, flat_inner_eq hL hpL, flat_outer_eq hM₁ hp₁,
    jordanOut_compl (show LQGMetric.JordanMap.IsJordanCurve (flat M₁.trace) from
      P39.planeTrace_jordan hM₁ hp₁)]
  have hz : (0 : ℂ) ∈ jordanIn (flat M₁.trace) := (flat_inner_eq hM₁ hp₁) ▸ hM₁0
  ext z
  constructor
  · rintro ⟨hi, hn⟩
    exact ⟨⟨hi, fun he => hn (he ▸ subset_closure hz)⟩, hn⟩
  · exact fun h => ⟨h.1.1, h.2⟩

#print axioms nested_image_inside
#print axioms nested_image_outside
end CriticalFK.P613
