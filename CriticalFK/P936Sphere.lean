import CriticalFK.P936Length
import CriticalFK.P616Defs
import CriticalFK.P626PlanDefs
import CriticalFK.P612Pull

/-! P936: a cut of the sphere from equal lengths of the two sides. The outer chart is the inner chart of the flipped loop, inverted. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P936
open S49 ST3 S04 Lib.SphereTopology P626

theorem root_edge {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r U K p a) : p ∈ K := by
  rw [← ha.edge, ← ha.root]; exact mem_image_of_mem a norm_one

/-- The inside of the flipped loop, inverted, is the outside. -/
theorem invert_chart {L L' : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L)
    (hL : L'.trace = invertHomeo '' L.trace) {p : ℂ} {b : ℂ → ℂ} (hb : RingChart 0 (inside L') (flat L'.trace) p b) :
    RingChart 0 (outside deletedPlane L) (flat L.trace) p⁻¹ (fun z => (b z)⁻¹) := by
  have ht : L'.trace = (inverseLoop L).trace := hL.trans (inverseLoop_trace L).symm
  have hi : inside L' = inside (inverseLoop L) := by unfold inside loopInterior; rw [ht]
  rw [hi, ht] at hb
  have hT : (inverseLoop (inverseLoop L)).trace = L.trace := by
    rw [inverseLoop_trace, inverseLoop_trace]
    ext z
    rw [mem_invert_image, mem_invert_image, show invertHomeo (invertHomeo z) = z from invert_invert z]
  have ho : outside deletedPlane (inverseLoop (inverseLoop L)) = outside deletedPlane L := by
    unfold outside outer; rw [hT]
  have h := inverse_inner_chart (inverseLoop_simple hs) (inverseLoop_pole h0) (inverseLoop_around hs hp h0) hb
  rwa [ho, hT] at h

/-- Chart, mark and loops of the outside. -/
theorem outer_data {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ} (hpL : p ∈ flat L.trace)
    {Γ : LoopCollection} (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ a Δ, RingChart 0 (outside deletedPlane L) (flat L.trace) p a ∧ Tendsto (fun u => pt (a u)) (𝓝[ring 0] 0) (𝓝 pole) ∧
      LoopsThrough a (ring 0) (pt '' outside deletedPlane L) Γ Δ := by
  have hs' := inverseLoop_simple hs
  have hp' := inverseLoop_pole h0
  have h0' := inverseLoop_around hs hp h0
  have hpL' : p⁻¹ ∈ flat (inverseLoop L).trace := by
    rw [inverseLoop_flat hp h0]; simpa using hpL
  obtain ⟨b, hb, hc, hi⟩ := P612.exists_closed_inner hs' hp' h0' hpL'
  have hz : ∀ z ∈ ring 0, b z ≠ 0 := fun z hz h => (hb.image ▸ mem_image_of_mem b hz : b z ∈ inside (inverseLoop L)).2 h
  have ha := invert_chart hs hp h0 (inverseLoop_trace L) hb
  rw [inv_inv] at ha
  obtain ⟨e, he⟩ := mapCollection_spec invertHomeo Γ
  obtain ⟨Δ, hΔ⟩ := inner_loopsThrough hs' hp' h0' hb (Γ := mapCollection invertHomeo Γ) (fun i => by
    rw [← e.apply_symm_apply i, he]; exact P38.loop_map_simple _ (hΓ _))
  have hside (x : Sph) : invertHomeo x ∈ pt '' inside (inverseLoop L) ↔ x ∈ pt '' outside deletedPlane L := by
    have hz : ∀ z ∈ outside deletedPlane L, z ≠ 0 := fun z hz => by
      have := hz.1; rw [points_deleted] at this; exact this
    rw [inverseLoop_inside hs hp h0]
    constructor
    · rintro ⟨z, hz', hx⟩
      have h1 : z ≠ 0 := fun h => hz _ hz' (by simp [h])
      refine ⟨z⁻¹, hz', ?_⟩
      rw [← invert_pt_of_ne h1, ← show invertHomeo (invertHomeo x) = x from invert_invert x, ← hx]; rfl
    · rintro ⟨z, hz', rfl⟩
      exact ⟨z⁻¹, by simpa using hz', (invert_pt_of_ne (hz z hz')).symm⟩
  have hm : P613.LoopMatching (mapCollection invertHomeo Γ) Γ (pt '' inside (inverseLoop L)) (pt '' outside deletedPlane L) invertHomeo := by
    have ht (i : Occurrence (mapCollection invertHomeo Γ)) :
        (occurrenceLoop i).trace = invertHomeo '' (occurrenceLoop (e.symm i)).trace := by
      conv_lhs => rw [← e.apply_symm_apply i, he]
      exact P38.loop_map_trace _ _
    refine ⟨e.symm.subtypeEquiv (fun i => ?_), fun i => ?_⟩
    · rw [ht i, image_subset_iff]
      exact forall₂_congr fun x _ => hside x
    · change (occurrenceLoop (e.symm i.1)).trace = _
      rw [ht i.1, ← image_comp]
      rw [show (invertHomeo ∘ invertHomeo : Sph → Sph) = id from funext invert_invert, image_id]
  refine ⟨_, Δ, ha, ?_, P612.loopsBy_congr ?_ (P612.loopsBy_transport hΔ hm)⟩
  · have h1 : Tendsto b (𝓝[ring 0] 0) (𝓝 0) := by
      have h := hc 0 ⟨by simp, by simp⟩
      rw [ContinuousWithinAt, P613.inner_zero hs' hp' h0' hb hc hi] at h
      exact h.mono_left (nhdsWithin_mono _ fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have h2 := (invertHomeo.continuous.tendsto (pt 0)).comp ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp h1)
    rw [show invertHomeo (pt 0) = pole from invert_pt_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz'
    exact invert_pt_of_ne (hz z hz')
  · rintro _ ⟨z, hz', rfl⟩
    exact invert_pt_of_ne (hz z hz')

theorem sphere_reverse_order {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart 0 (outside deletedPlane L) (flat L.trace) p a) (hb : RingChart 0 (inside L) (flat L.trace) p b) :
    ∀ z ∈ boundaryCircle, z ≠ 1 → ∀ w ∈ boundaryCircle, w ≠ 1 →
      (S04.turn 1 (Function.invFunOn a boundaryCircle (b z)) <
        S04.turn 1 (Function.invFunOn a boundaryCircle (b w)) ↔ S04.turn 1 w < S04.turn 1 z) := by
  apply boundary_reverse_of_winding (ha.cont.mono subset_union_right)
    (hb.cont.mono subset_union_right) (ha.inj.mono subset_union_right)
    (hb.inj.mono subset_union_right) (ha.edge.trans hb.edge.symm)
    (hb.root.trans ha.root.symm) (w := 0)
  · intro z hz he
    exact zero_not_trace h0 (he ▸ (ha.edge ▸ mem_image_of_mem a hz : a z ∈ flat L.trace))
  · rw [inner_chart_winding hs hp h0 hb, exterior_chart_winding hs hp h0 ha]
    norm_num

/-- **The cut of the sphere at the root `p`** when the lengths of the two sides are one measure on the loop. -/
theorem sphere_hole {h : Fld deletedPlane} {Γ : LoopCollection} {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points deletedPlane)
    (h0 : S08.surroundsZero L) (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) (hg : P47.CriticalGood h) (hfin : mass 2 h < ⊤)
    {p : ℂ} (hpL : p ∈ flat L.trace)
    (hlen : ∀ b, RingChart 0 (inside L) (flat L.trace) p b → (0 < perim 2 (chg 2 pWin b h) ∧ perim 2 (chg 2 pWin b h) < ⊤) ∧
      CircleLength (circleLen 2 (chg 2 pWin b h)) (perim 2 (chg 2 pWin b h)).toReal)
    (hmatch : ∀ a b, RingChart 0 (outside deletedPlane L) (flat L.trace) p a → RingChart 0 (inside L) (flat L.trace) p b → ∀ n,
      (circleLen 2 (chg 2 pWin b h)).map b = (circleLen 2 (chg 2 (ringWin (radius n)) a h)).map a) :
    ∃ O I, LoopHole deletedPlane pole h Γ L p O I := by
  have hp : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, he⟩ := hsub h
    exact OnePoint.coe_ne_infty z he
  obtain ⟨b, hb⟩ := P615.exists_inner hs hp h0 hpL
  obtain ⟨a, Ξ, ha, hlim, hΞ⟩ := outer_data hs hp h0 hpL hΓ
  obtain ⟨Δ, hΔ⟩ := inner_loopsThrough hs hp h0 hb hΓ
  have hinside := inner_subset_deleted L
  obtain ⟨hl, hcircle⟩ := hlen b hb
  have hmass : mass 2 (chg 2 pWin b h) < ⊤ := by
    unfold S49.mass
    rw [critical_area_total (P626.ringChart_conf hb hinside) hg, P615.points_ringWin, hb.image]
    exact (measure_mono (subset_univ _)).trans_lt hfin
  have hn : ‖(0 : ℂ)‖ = 0 := norm_zero
  have ha' : RingChart ‖(0 : ℂ)‖ (outside deletedPlane L) (flat L.trace) p a := hn.symm ▸ ha
  refine ⟨(0, rimFields a 0 h, Ξ), (chg 2 pWin b h, Δ), hs, h0, hsub, ⟨b, hb, rfl, hΔ, inner_area_map hb hinside hg⟩,
    ⟨a, ha', hn.symm ▸ hlim, rfl, hn.symm ▸ hΞ, rim_area_map ha' hg⟩, ?_, ⟨⟨hl.1, hl.2, hmass⟩, hcircle⟩⟩
  intro n hr
  dsimp only at hr ⊢
  rw [rimFields, if_pos hr]
  obtain ⟨H, hm⟩ := boundary_labels_match (ENNReal.toReal_pos hl.1.ne' hl.2.ne) hcircle
    (P625.length_supported (chg 2 (ringWin (radius n)) a h))
    (ha.cont.mono subset_union_right) (hb.cont.mono subset_union_right)
    (ha.inj.mono subset_union_right) (hb.inj.mono subset_union_right)
    (ha.edge.trans hb.edge.symm) (hmatch a b ha hb n) (hb.root.trans ha.root.symm) (sphere_reverse_order hs hp h0 ha hb)
  refine ⟨H.2.1.trans (ENNReal.ofReal_toReal hl.2.ne), ?_⟩
  intro a₁ b₁ ha₁ hb₁ t
  have hbb := P612.inner_chart_unique hs hp h0 hb₁ hb
  have haa := (P613.outer_chart_unique (Or.inr rfl) hs hsub h0 ha₁ ha).2
  exact (hbb (Or.inr (P91.label_mem _ norm_one t))).trans
    ((hm t).trans (haa (Or.inr (P91.label_mem _ norm_one (-t)))).symm)

end CriticalFK.P936
