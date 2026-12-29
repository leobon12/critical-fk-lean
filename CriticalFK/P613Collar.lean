import CriticalFK.P613Transport
import CriticalFK.P613Orientation
import CriticalFK.P611Loop
import IGBlueprint.Lib.N30_1EarlyLoopReduction

/-! P613: the change between the two ring charts is a conformal collar. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

theorem disk_trace_pole {L : Loop} (hs : L.trace ⊆ pt '' points pWin) :
    pole ∉ L.trace := by
  rintro hp
  obtain ⟨z, -, hz⟩ := hs hp
  exact OnePoint.coe_ne_infty z hz

theorem outside_collar {L : Loop} (hL : L.IsSimple)
    (hs : L.trace ⊆ pt '' points pWin) :
    ∃ R, 0 ≤ R ∧ R < 1 ∧ ring R ⊆ outside pWin L := by
  have hp := disk_trace_pole hs
  have hK : IsCompact (flat L.trace) := (P611.pole_compact hL).1 hp
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn (P611.flat_nonempty hL) continuous_norm.continuousOn
  obtain ⟨w, hw, he⟩ := hs hz
  have he' : w = z := OnePoint.coe_injective he
  rw [he', P615.points_ringWin] at hw
  refine ⟨‖z‖, norm_nonneg z, hw.2, ?_⟩
  intro u hu
  refine ⟨?_, ?_⟩
  · rw [P615.points_ringWin]
    exact ⟨(norm_nonneg z).trans_lt hu.1, hu.2⟩
  · rw [P615.flat_outer hL hp]
    apply Lib.N30_1EarlyLoopReduction.mem_jordanOut_of_far
    · intro v hv
      rw [mem_closedBall_zero_iff]
      exact hmax hv
    · simpa only [sub_zero] using hu.1
    · exact norm_pos_iff.1 ((norm_nonneg z).trans_lt hu.1)

theorem annularChange_collar {L L' : Loop} {r : ℝ} {p p' q : ℂ} {a b : ℂ → ℂ}
    (hL : L.IsSimple) (hs : L.trace ⊆ pt '' points pWin)
    (ha : P615.FullChart r (outside pWin L) (flat L.trace) p a)
    (hb : P615.FullChart r (outside pWin L') (flat L'.trace) p' b)
    (hi : InjOn a (P615.cring r)) (hi' : InjOn b (P615.cring r))
    (hq : ‖q‖ = r) (haq : a q = 1) (hbq : b q = 1) :
    ∃ R, Collar R (annularChange r a b) ∧ ring R ⊆ outside pWin L := by
  obtain ⟨R, hR, hR1, hsub⟩ := outside_collar hL hs
  have hsphere : sphere (0 : ℂ) r ⊆ P615.cring r := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    exact ⟨hn.ge, hn.le.trans ha.radius.2.le⟩
  have hcsub : S04.boundaryCircle ⊆ a '' P615.cring r := by
    rw [P615.circle_eq, ← ha.low.image_eq]
    exact image_mono hsphere
  have hrsub : outside pWin L ⊆ a '' P615.cring r := by
    rw [← ha.image]
    exact image_mono fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have hedges : ring R ∪ S04.boundaryCircle ⊆ a '' P615.cring r :=
    union_subset (hsub.trans hrsub) hcsub
  have hm : MapsTo (annularChange r a b) (outside pWin L) (outside pWin L') := by
    intro z hz
    have hza : z ∈ a '' ring r := ha.image.symm ▸ hz
    have he := annularChange_image (b := b) hi
      (show ring r ⊆ P615.cring r from fun _ hu => ⟨hu.1.le, hu.2.le⟩)
    have him := he ▸ mem_image_of_mem (annularChange r a b) hza
    exact hb.image ▸ him
  refine ⟨R, ⟨⟨hR, hR1⟩, ?_,
    (annularChange_cont ha.full hb.full hi).mono hedges,
    (annularChange_inj hi hi').mono hedges, ?_, ?_, ?_⟩, hsub⟩
  · have hd := annularChange_hol ha.hol hb.hol hi
    rw [ha.image] at hd
    exact hd.mono hsub
  · intro z hz
    have h := (hm (hsub hz)).1
    simpa only [P615.points_ringWin] using h
  · exact fun z hz => annularChange_circle ha hb hi ▸ mem_image_of_mem _ hz
  · exact annularChange_root hi ⟨hq.ge, hq.le.trans ha.radius.2.le⟩ haq hbq

#print axioms annularChange_collar
end CriticalFK.P613
