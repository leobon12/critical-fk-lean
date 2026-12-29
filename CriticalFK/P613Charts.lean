import CriticalFK.P612Rims
import CriticalFK.P612Charts

/-! P613: closed annular charts and their boundary marks. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

/-- A disk cut may be represented by the chart continuous on both edges. -/
theorem closed_outer {h : PField} {Γ : LoopCollection} {L : Loop} {p : ℂ}
    {O : Rim} {I : Core} (H : LoopHole pWin (pt 1) h Γ L p O I) :
    ∃ a, P615.FullChart ‖O.1‖ (outside pWin L) (flat L.trace) p a ∧
      InjOn a (P615.cring ‖O.1‖) ∧ a O.1 = 1 ∧
      O.2.1 = rimFields a O.1 h ∧
      LoopsThrough a (ring ‖O.1‖) (pt '' outside pWin L) Γ O.2.2 := by
  obtain ⟨b, hb, hlim, hfields, hloops, -⟩ := H.outer
  have hp : p ∈ flat L.trace := by
    rw [← hb.edge, ← hb.root]
    exact mem_image_of_mem b (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨r, a, ha⟩ := P615.exists_outer H.simple H.sub H.around hp
  have hai := P612.full_outer_inj H.sub ha
  obtain ⟨hr, he⟩ := P615.chart_unique ha.toRingChart ha.full hai hb
  have hq : a O.1 = 1 := by
    haveI : (𝓝[ring ‖O.1‖] O.1).NeBot := by
      rw [hr]
      exact mem_closure_iff_nhdsWithin_neBot.1
        (P612.inner_edge_closure ha.pos ha.radius.2 hr)
    have ht : Tendsto a (𝓝[ring ‖O.1‖] O.1) (𝓝 (a O.1)) := by
      exact (ha.full O.1 ⟨hr.ge, hr.le.trans ha.radius.2.le⟩).mono (by
        intro z hz; rw [hr] at hz; exact ⟨hz.1.le, hz.2.le⟩)
    apply OnePoint.coe_injective
    exact tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto _).comp ht)
      (hlim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact congrArg pt (he (Or.inl hz))))
  refine ⟨a, hr.symm ▸ ha, hr.symm ▸ hai, hq, ?_, ?_⟩
  · rw [hfields]
    funext n
    unfold rimFields
    split_ifs with hn
    · apply S03S2.chg_congr'
      rw [P615.points_ringWin]
      exact fun z hz => he (Or.inl ⟨hn.trans_lt hz.1, hz.2⟩)
    · rfl
  · exact P612.loopsBy_congr
      (P612.atInfinity_eqOn (he.mono subset_union_left)) hloops

/-- Covariance includes invariance under restriction to a smaller collar. -/
theorem charted_restrict {h : PField} (H : Charted h) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    circleLen 2 (chg 2 (ringWin r) id h) = circleLen 2 h := by
  have he := H r id hr hr1 differentiableOn_id continuousOn_id (injOn_id _)
    (by rw [image_id]; exact fun z hz => ⟨hr.trans_lt hz.1, hz.2⟩) (image_id _)
  simpa only [MeasureTheory.Measure.map_id] using he

#print axioms closed_outer
#print axioms charted_restrict
end CriticalFK.P613
