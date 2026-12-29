import CriticalFK.P939Plane
import CriticalFK.P613Exterior

/-! P939, 8: fields and loops in the common window; the insides are equal. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint MoT
namespace CriticalFK.P939
open S49 P616 P613
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem points_core (K : ℝ) : points (coreWin K) = {z | z ≠ 0 ∧ ‖z‖ < Real.exp K} :=
  ((isOpen_ne).inter (isOpen_lt continuous_norm continuous_const)).interior_eq

theorem core_le (K : ℝ) : coreWin K ≤ deletedPlane := interior_mono fun _ hz => hz.1

/-- A chart into the window reads the same field in the disk and on the sphere. -/
theorem read_same {K : ℝ} {c : ℂ} {x : Core} {y : Ball} (S : Seen K c x y) {V : Window} {f : ℂ → ℂ} (hf : Conf f V (coreWin K)) :
    chg 2 V (fun z => c * f z) x.1 = chg 2 V f y.1 := by
  have hc : Conf (fun z => c * z) (coreWin K) pWin := by
    refine ⟨(differentiable_id.const_mul c).differentiableOn, fun z _ w _ h => mul_left_cancel₀ S.scale.1 h, fun z hz => ?_⟩
    rw [points_core] at hz
    rw [P615.points_ringWin]
    refine ⟨norm_pos_iff.2 (mul_ne_zero S.scale.1 hz.1), ?_⟩
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hz.2.le (norm_nonneg c)).trans_lt S.scale.2
  have h1 := chg_comp 2 hc hf x.1
  rw [← S.field, S03S2.chg_rest 2 hf (core_le K)] at h1
  exact h1.symm

/-- The loops in a part of the window. -/
theorem loops_same {K : ℝ} {c : ℂ} {x : Core} {y : Ball} (S : Seen K c x y) {V : Set Sph} (hV : V ⊆ S43.disk (Real.exp K)) :
    LoopMatching y.2 x.2 V (turn c '' V) (turn c) := by
  have h : LoopMatching y.2 x.2 (S43.disk (Real.exp K)) (S43.disk (‖c‖ * Real.exp K)) (turn c) := S.loops
  exact matching_sub h (turn_inj S.scale.1) (fun z hz => turn_disk S.scale.1 _ ▸ mem_image_of_mem _ hz) hV

/-- **The insides are equal.** -/
theorem inside_same {y : Ball} {x : Core} {L M : Loop} {c p : ℂ} {K : ℝ} {O O' : Rim} {I I' : Core}
    (H : LoopHole deletedPlane pole y.1 y.2 L p O I) (H' : LoopHole pWin (pt 1) x.1 x.2 M (c * p) O' I') (S : Seen K c x y)
    (hM : M.trace = turn c '' L.trace) (hL : L.trace ⊆ S43.disk (Real.exp K)) : I' = I := by
  have hc := S.scale.1
  have hpM : pole ∉ M.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H'.sub hp
    exact OnePoint.coe_ne_infty z he
  obtain ⟨b, hb, hI, hl, -⟩ := H.inner
  obtain ⟨b', hb', hI', hl', -⟩ := H'.inner
  have hin : pt '' inside L ⊆ S43.disk (Real.exp K) := by
    rintro _ ⟨z, hz, rfl⟩
    exact interior_sub_disk (Real.exp_pos K) hL hz.1
  have him : inside M = (fun z => c * z) '' inside L := by
    rw [inside, inside, interior_turn hc hM, flat_turn, image_sdiff (mul_right_injective₀ hc), image_singleton, mul_zero]
  have hinj : Function.Injective fun z : ℂ => c * z := mul_right_injective₀ hc
  have hcb : RingChart 0 (inside M) (flat M.trace) (c * p) (fun z => c * b z) :=
    ⟨hb.radius, hb.hol.const_mul c, hb.cont.const_mul c, fun u hu v hv e => hb.inj hu hv (hinj e),
      by rw [him, ← hb.image, image_image], by rw [hM, flat_turn, ← hb.edge, image_image], by rw [hb.root]⟩
  have he := P612.inner_chart_unique H'.simple hpM H'.around hb' hcb
  have he0 : EqOn b' (fun z => c * b z) (ring 0) := he.mono subset_union_left
  apply Prod.ext
  · rw [hI', hI, S03S2.chg_congr' (V := pWin) 2 (by rw [P615.points_ringWin]; exact he0)]
    refine read_same S ⟨by rw [P615.points_ringWin]; exact hb.hol, by rw [P615.points_ringWin]; exact hb.inj.mono subset_union_left, ?_⟩
    rw [P615.points_ringWin, points_core]
    intro z hz
    have h1 : b z ∈ inside L := hb.image ▸ mem_image_of_mem b hz
    exact ⟨h1.2, mem_disk.1 (hin ⟨_, h1, rfl⟩)⟩
  · have hm := loops_same S hin
    rw [turn_image_pt, ← him] at hm
    have h2 := loopsBy_push hm hl
    exact P612.loopsBy_unique (P612.atInfinity_injOn (hb'.inj.mono subset_union_left)) hl'
      (P612.loopsBy_congr (F := turn c ∘ atInfinity b) (by
        rintro _ ⟨z, hz, rfl⟩
        exact congrArg pt (he0 hz).symm) h2)

end CriticalFK.P939
