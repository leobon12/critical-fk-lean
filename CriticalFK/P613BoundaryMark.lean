import CriticalFK.P613RimTransport

/-! P613: the marked inner end of an exterior chart is preserved. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3 InteractingSLE.WangWu

theorem disk_outside_nhds {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L) :
    outside pWin L ∈ 𝓝[points pWin] (1 : ℂ) := by
  have h1 : (1 : ℂ) ∉ closure (jordanIn (flat L.trace)) := by
    intro h
    have hh := disk_closure_inside hs hsub h
    simpa using hh
  have hn := isClosed_closure.isOpen_compl.mem_nhds h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with z hz hz'
  rw [outside_disk_eq hs (pole_not_trace hsub) h0]
  exact ⟨(P615.ring_zero ▸ (P615.points_ringWin 0 ▸ hz)).1, hz'⟩

theorem edgeChange_closed_eq {L L' : Loop} {p p' : ℂ} {q : ℂ} {c c' b b' : ℂ → ℂ}
    (hc : RingChart ‖q‖ (outside pWin L) (flat L.trace) p c)
    (hc' : RingChart ‖q‖ (outside pWin L') (flat L'.trace) p' c')
    (hb : P615.FullChart ‖q‖ (outside pWin L) (flat L.trace) p b)
    (hb' : P615.FullChart ‖q‖ (outside pWin L') (flat L'.trace) p' b')
    (hbi : InjOn b (P615.cring ‖q‖)) (hbi' : InjOn b' (P615.cring ‖q‖)) :
    EqOn (edgeChange ‖q‖ c c') (annularChange ‖q‖ b b') (outside pWin L) := by
  have he := (P615.chart_unique hb.toRingChart hb.full hbi hc).2
  have he' := (P615.chart_unique hb'.toRingChart hb'.full hbi' hc').2
  intro z hz
  obtain ⟨u, hu, rfl⟩ := hb.image.symm ▸ hz
  rw [← he (Or.inl hu), edgeChange_apply hc.inj (Or.inl hu), he' (Or.inl hu),
    he (Or.inl hu)]
  exact (annularChange_apply hbi ⟨hu.1.le, hu.2.le⟩).symm

theorem comparison_tendsto_one {h h' : PField} {Γ Γ' : LoopCollection}
    {L L' : Loop} {p p' : ℂ} {O : Rim} {I I' : Core}
    (H : LoopHole pWin (pt 1) h Γ L p O I)
    (H' : LoopHole pWin (pt 1) h' Γ' L' p' O I')
    {c c' T : ℂ → ℂ}
    (hc : RingChart ‖O.1‖ (outside pWin L) (flat L.trace) p c)
    (hc' : RingChart ‖O.1‖ (outside pWin L') (flat L'.trace) p' c')
    (he : EqOn T (edgeChange ‖O.1‖ c c') (outside pWin L)) :
    Tendsto T (𝓝[points pWin] (1 : ℂ)) (𝓝 1) := by
  obtain ⟨b, hb, hbi, hbq, -⟩ := closed_outer H
  obtain ⟨b', hb', hbi', hbq', -⟩ := closed_outer H'
  have hq : O.1 ∈ P615.cring ‖O.1‖ := ⟨le_rfl, hb.radius.2.le⟩
  have h1 : (1 : ℂ) ∈ b '' P615.cring ‖O.1‖ := ⟨O.1, hq, hbq⟩
  have hcont := annularChange_cont hb.full hb'.full hbi 1 h1
  have hm : ∀ᶠ z in 𝓝[points pWin] (1 : ℂ), z ∈ b '' P615.cring ‖O.1‖ := by
    filter_upwards [disk_outside_nhds H.simple H.sub H.around] with z hz
    obtain ⟨u, hu, rfl⟩ := hb.image.symm ▸ hz
    exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
  have hid : Tendsto (id : ℂ → ℂ) (𝓝[points pWin] (1 : ℂ)) (𝓝[b '' P615.cring ‖O.1‖] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, hm⟩
  have ht := Filter.Tendsto.comp hcont hid
  rw [annularChange_root hbi hq hbq hbq'] at ht
  apply ht.congr'
  filter_upwards [disk_outside_nhds H.simple H.sub H.around] with z hz
  exact ((he hz).trans (edgeChange_closed_eq hc hc' hb hb' hbi hbi' hz)).symm

theorem disk_mark_eq {h h' : PField} {Γ Γ' : LoopCollection}
    {L L' : Loop} {p p' : ℂ} {O O' : Rim} {I I' : Core}
    (H : LoopHole pWin (pt 1) h Γ L p O I)
    (H' : LoopHole pWin (pt 1) h' Γ' L' p' O' I')
    {K K' : Set ℂ} {T : ℂ → ℂ}
    (hT : BandMap (outside pWin L) K (flat L.trace)
      (outside pWin L') K' (flat L'.trace) T)
    (hp : T p = p') (ht : Tendsto T (𝓝[points pWin] (1 : ℂ)) (𝓝 1)) : O.1 = O'.1 := by
  obtain ⟨a, ha, hai, haq, -⟩ := closed_outer H
  obtain ⟨b, hb, hbi, hbq, -⟩ := closed_outer H'
  obtain ⟨hr, he⟩ := outer_chart_unique (Or.inl rfl) H'.simple H'.sub H'.around
    (ringChart_comp ha.toRingChart hT hp) hb.toRingChart
  have hqa : O.1 ∈ P615.cring ‖O.1‖ := ⟨le_rfl, ha.radius.2.le⟩
  have hqb : O.1 ∈ P615.cring ‖O'.1‖ := hr ▸ hqa
  have hqb' : O'.1 ∈ P615.cring ‖O'.1‖ := ⟨le_rfl, hb.radius.2.le⟩
  haveI : (𝓝[ring ‖O.1‖] O.1).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (P612.inner_edge_closure ha.pos ha.radius.2 rfl)
  have hat : Tendsto a (𝓝[ring ‖O.1‖] O.1) (𝓝 1) := by
    rw [← haq]
    exact (ha.full O.1 hqa).mono (fun z hz => ⟨hz.1.le, hz.2.le⟩)
  have hat' : Tendsto a (𝓝[ring ‖O.1‖] O.1) (𝓝[points pWin] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hat, by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (show a z ∈ outside pWin L from ha.image ▸ mem_image_of_mem a hz).1⟩
  have hTa : Tendsto (T ∘ a) (𝓝[ring ‖O.1‖] O.1) (𝓝 1) := ht.comp hat'
  have hbt : Tendsto b (𝓝[ring ‖O.1‖] O.1) (𝓝 (b O.1)) :=
    (hb.full O.1 hqb).mono (fun z hz => ⟨hr ▸ hz.1.le, hz.2.le⟩)
  have hb1 : b O.1 = 1 := tendsto_nhds_unique hbt (hTa.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact he (Or.inl hz)))
  exact hbi hqb hqb' (hb1.trans hbq.symm)

#print axioms comparison_tendsto_one
#print axioms disk_mark_eq
end CriticalFK.P613
