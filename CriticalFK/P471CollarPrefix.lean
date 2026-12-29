import CriticalFK.P471CriticalCollar
import CriticalFK.P229Frontier

/-! A collar untouched by a finite prefix is away from all earlier source accesses. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 P114

variable {d : MarkedD} {g : Geometry} {O : Set ℂ} {S r : ℝ≥0}

theorem collar_sub_domain (hd : P112.Marks d) (hg : P106.Gen g)
    (h : Rel (tch d g S) O d.2 (tgt d g S)) :
    O ∩ Metric.ball 0 1 ⊆ targetComponent d g S := by
  rw [← (tch_cht hd hg.tame hg.full0 S).bij.image_eq]
  exact h.sub

theorem collar_before (hd : P112.Marks d) (hg : P106.Gen g)
    (h : Rel (tch d g S) O d.2 (tgt d g S)) (hr : r ≤ S) :
    Rel (tch d g r) O d.2 (tgt d g r) := by
  obtain ⟨ht, he⟩ := tgt_spec hd hg.tame hg.full0 r
  refine ⟨conf_tch hd hg.tame hg.full0 r, (tch_cht hd hg.tame hg.full0 r).cont,
    h.opn, ?_, hd.2.1, ht, he, h.mem⟩
  rw [(tch_cht hd hg.tame hg.full0 r).bij.image_eq]
  exact (collar_sub_domain hd hg h).trans (P229.target_anti hd hg hr)

theorem source_outside_collar (hd : P112.Marks d) (hg : P106.Gen g)
    (h : Rel (tch d g S) O d.2 (tgt d g S)) (hr : r < S) :
    tch d g r (stateAt 2 d g r).source ∉ O := by
  intro hsrc
  have hnorm : ‖(stateAt 2 d g r).source‖ = 1 :=
    (P229.state_marks hd hg r).2.2.2.1
  have hcont := (tch_cht hd hg.tame hg.full0 r).cont _
    (mem_closedBall_zero_iff.2 hnorm.le)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin (h.opn.mem_nhds hsrc))
  obtain ⟨δ, hδ, hclose⟩ := P229.source_limit hd hg r hε
  obtain ⟨t, hrt, ht⟩ := exists_between (lt_min hr (lt_add_of_pos_right r hδ))
  have htS : t < S := ht.trans_le (min_le_left _ _)
  have htr : t < r + δ := ht.trans_le (min_le_right _ _)
  have hnot : ¬ targetComponent d g r ⊆ targetComponent d g t := fun hsub =>
    hrt.ne (P229.target_inj hd hg (hsub.antisymm (P229.target_anti hd hg hrt.le)))
  obtain ⟨p, hp, hpn⟩ := not_subset.1 hnot
  obtain ⟨z, hz, rfl⟩ := (tch_cht hd hg.tame hg.full0 r).bij.surjOn hp
  have hnear := hclose t hrt.le htr z hz hpn
  change ‖z - (stateAt 2 d g r).source‖ < ε at hnear
  have hin : tch d g r z ∈ O := hεsub
    ⟨Metric.mem_ball.2 (by simpa only [dist_eq_norm] using hnear),
      Metric.ball_subset_closedBall hz⟩
  apply hpn
  apply P229.target_anti hd hg htS.le
  apply collar_sub_domain hd hg h
  exact ⟨hin, (collar_before hd hg h hr.le).maps hz⟩

#print axioms source_outside_collar
end CriticalFK.P471
