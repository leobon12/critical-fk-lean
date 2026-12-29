import CriticalFK.P613Glue

/-! P613: the two-loop geometry supplies the domains for pasting. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3 InteractingSLE.WangWu

theorem trace_in_window {W : Window} {L : Loop} (hsub : L.trace ⊆ pt '' points W) :
    flat L.trace ⊆ points W := by
  intro z hz
  obtain ⟨w, hw, he⟩ := hsub hz
  exact (OnePoint.coe_injective he) ▸ hw

theorem inner_in_window {W : Window} (hW : W = pWin ∨ W = deletedPlane)
    {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points W) :
    inside L ⊆ points W := by
  rcases hW with rfl | rfl
  · have hp := disk_trace_pole hsub
    rw [inside, flat_inner_eq hs hp, P615.points_ringWin, P615.ring_zero]
    exact fun z hz => ⟨disk_closure_inside hs hsub (subset_closure hz.1), hz.2⟩
  · intro z hz
    show z ∈ interior (({0} : Set ℂ)ᶜ)
    rw [isOpen_compl_singleton.interior_eq]
    exact hz.2

theorem outside_open {W : Window} {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    IsOpen (outside W L) := by
  rw [outside, flat_outer_eq hs hp]
  exact W.isOpen.inter (isOpen_jordanOut (P39.planeTrace_jordan hs hp))

theorem nested_closure_inside {L M M₁ : Loop} {p : ℂ} {a : ℂ → ℂ}
    (hM : M.IsSimple) (hsub : M.trace ⊆ pt '' points pWin)
    (hM₁ : M₁.IsSimple) (hp₁ : pole ∉ M₁.trace)
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hc : ContinuousOn a (P615.cring 0)) (hi : InjOn a (P615.cring 0))
    (he : M₁.trace = pt '' (a '' flat M.trace)) :
    closure (jordanIn (flat M₁.trace)) ⊆ jordanIn (flat L.trace) := by
  rw [← nested_image_closure hM hsub hM₁ hp₁ hc hi he, ← inner_full_image ha hc hi]
  exact image_mono (disk_closure_inside hM hsub)

theorem nested_split {W : Window} (hW : W = pWin ∨ W = deletedPlane)
    {L M M₁ : Loop} (hL : L.IsSimple) (hLs : L.trace ⊆ pt '' points W)
    (hM : M.IsSimple) (hMs : M.trace ⊆ pt '' points pWin) (hM0 : S08.surroundsZero M)
    (hM₁ : M₁.IsSimple) (hp₁ : pole ∉ M₁.trace) (hM₁0 : S08.surroundsZero M₁)
    {p : ℂ} {a : ℂ → ℂ} (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hc : ContinuousOn a (P615.cring 0)) (hi : InjOn a (P615.cring 0))
    (he : M₁.trace = pt '' (a '' flat M.trace)) :
    SplitDomain (outside W M₁) (jordanIn (flat L.trace)) (outside W L)
      (flat L.trace) (a '' outside pWin M) (flat M₁.trace) := by
  have hpL : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, hz⟩ := hLs h
    exact OnePoint.coe_ne_infty z hz
  have hJL : LQGMetric.JordanMap.IsJordanCurve (flat L.trace) := P39.planeTrace_jordan hL hpL
  have hJM : LQGMetric.JordanMap.IsJordanCurve (flat M₁.trace) := P39.planeTrace_jordan hM₁ hp₁
  have hb := nested_image_outside hL hpL hM hMs hM0 hM₁ hp₁ hM₁0 ha hc hi he
  have hn := nested_closure_inside hM hMs hM₁ hp₁ ha hc hi he
  have hz0 : (0 : ℂ) ∈ jordanIn (flat M₁.trace) := (flat_inner_eq hM₁ hp₁) ▸ hM₁0
  have hWinside := inner_in_window hW hL hLs
  have hWedge := trace_in_window hLs
  have hnot0 : ∀ z ∈ flat (outer M₁), z ≠ 0 := by
    rw [flat_outer_eq hM₁ hp₁]
    intro z hz he
    exact hz.2 (he ▸ hz0.2)
  refine ⟨outside_open hM₁ hp₁, isOpen_jordanIn hJL, outside_open hL hpL, ?_,
    frontier_jordanIn hJL, ?_, ?_, ?_⟩
  · rw [hb, inside, flat_inner_eq hL hpL, flat_outer_eq hM₁ hp₁]
    exact ((isOpen_jordanIn hJL).sdiff isClosed_singleton).inter (isOpen_jordanOut hJM)
  · rw [outside, outside, flat_outer_eq hM₁ hp₁, flat_outer_eq hL hpL, jordanOut_compl hJM]
    ext z
    constructor
    · rintro ⟨⟨hzW, hzM⟩, hzL⟩
      by_cases hzK : z ∈ flat L.trace
      · exact Or.inr hzK
      · exact Or.inl ⟨hzW, hzK, fun hb => hzL ⟨hzK, hb⟩⟩
    · rintro (⟨hzW, hzL⟩ | hzK)
      · have hnL : z ∉ jordanIn (flat L.trace) := fun hi => hzL.2 hi.2
        exact ⟨⟨hzW, fun h => hnL (hn h)⟩, hnL⟩
      · have hnL : z ∉ jordanIn (flat L.trace) := fun hi => hi.1 hzK
        exact ⟨⟨hWedge hzK, fun h => hnL (hn h)⟩, hnL⟩
  · rw [hb]
    ext z
    constructor
    · rintro ⟨⟨hzW, hzM⟩, hzL⟩
      exact ⟨⟨(flat_inner_eq hL hpL).symm ▸ hzL, hnot0 z hzM⟩, hzM⟩
    · rintro ⟨hzL, hzM⟩
      exact ⟨⟨hWinside hzL, hzM⟩, (flat_inner_eq hL hpL) ▸ hzL.1⟩
  · exact fun z hz => hn (mem_closure_jordanIn hJM hz)

#print axioms nested_split
end CriticalFK.P613
