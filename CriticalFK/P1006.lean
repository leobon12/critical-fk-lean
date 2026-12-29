import CriticalFK.P892Plan

/-! Transport of a welded atlas through a disk embedding. The patches are
pushed forward by the embedding, and a regular inner chart of the parent
loop is pulled back by the inverse of the embedding on the punctured disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1006
open S49 ST3 P626 P721

theorem flat_trace_sub {M : Loop} (hsub : M.trace ⊆ pt '' points pWin) :
    flat M.trace ⊆ points pWin := by
  intro z hz
  obtain ⟨w, hw, he⟩ := hsub hz
  exact OnePoint.coe_injective he ▸ hw

theorem flat_trace_measurable (M : Loop) : MeasurableSet (flat M.trace) :=
  ((P612.loop_trace_compact M).isClosed.preimage OnePoint.continuous_coe).measurableSet

/-- The embedding maps the outside of the child loop to the outside of
the parent loop: it avoids the parent's trace, its inside, and zero. -/
theorem maps_outside {f : ℂ → ℂ} (hf : Conf f pWin pWin) {L M : Loop}
    (hM : M.IsSimple) (hsub : M.trace ⊆ pt '' points pWin)
    (himage : f '' inside M = inside L)
    (htrace : L.trace = pt '' (f '' flat M.trace)) :
    MapsTo f (outside pWin M) (outside pWin L) := by
  rintro z ⟨hz, ho⟩
  have hfz := hf.maps hz
  have hzt : pt z ∉ M.trace := connectedComponentIn_subset _ _ ho
  have hzi : z ∉ inside M := fun h => h.1 (Or.inr ho)
  have hft : pt (f z) ∉ L.trace := by
    intro h
    have h' : f z ∈ flat L.trace := h
    rw [P889.flat_trace_image htrace] at h'
    obtain ⟨w, hw, he⟩ := h'
    exact hzt (hf.inj (flat_trace_sub hsub hw) hz he ▸ hw)
  have hfi : f z ∉ inside L := by
    rw [← himage]
    rintro ⟨w, hw, he⟩
    exact hzi (hf.inj (disk_inside_subset hM hsub hw) hz he ▸ hw)
  have hf0 : f z ≠ 0 := by
    intro h
    rw [h, P615.points_ringWin] at hfz
    exact absurd hfz.1 (by simp)
  refine ⟨hfz, ?_⟩
  by_contra hn
  exact hfi ⟨fun h => h.elim hft hn, hf0⟩

theorem side_maps {k : PField} {D A : Set ℂ} (hA : A ⊆ points pWin)
    (v : FlatSide k D A) :
    MapsTo v.f (points v.W ∪ MoT.Anc.onLine v.I) (points pWin) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact v.conf.maps hz
  · exact hA (v.image.subset (mem_image_of_mem (fun x : ℝ => v.f x) hx))

/-- Compose a flat side with the embedding. -/
def push {h k : PField} {f : ℂ → ℂ} (hf : Conf f pWin pWin)
    (hk : k = chg 2 pWin f h) {D D' A : Set ℂ} (hD : MapsTo f D D')
    (hA : A ⊆ points pWin) (v : FlatSide k D A) : FlatSide h D' (f '' A) where
  W := v.W
  I := v.I
  edge := v.edge
  f := f ∘ v.f
  conf := hf.comp v.conf
  maps := hD.comp v.maps
  cont := hf.diff.continuousOn.comp v.cont (side_maps hA v)
  inj := hf.inj.comp v.inj (side_maps hA v)
  image := (image_image f (fun x : ℝ => v.f x) v.I).symm.trans
    (congrArg (image f) v.image)
  good := by
    rw [← chg_comp 2 hf v.conf, ← hk]
    exact v.good

theorem push_length {h k : PField} {f : ℂ → ℂ} (hf : Conf f pWin pWin)
    (hk : k = chg 2 pWin f h) {D D' A : Set ℂ} (hD : MapsTo f D D')
    (hA : A ⊆ points pWin) (v : FlatSide k D A) :
    (push hf hk hD hA v).length = v.length.map f := by
  let μ := S04.boundaryCritical v.W v.I (chg 2 v.W v.f k)
  have mv : AEMeasurable (fun x : ℝ => v.f x) μ := P892.flat_aemeasurable v
  have hn : (μ.map (fun x : ℝ => v.f x)) (points pWin)ᶜ = 0 := by
    have mO : MeasurableSet (points pWin) := pWin.isOpen.measurableSet
    rw [Measure.map_apply_of_aemeasurable mv mO.compl]
    apply measure_mono_null _ (v.good.spec v.edge.1).1
    intro x hx hI
    exact hx (hA (v.image.subset (mem_image_of_mem (fun x : ℝ => v.f x) hI)))
  have mf : AEMeasurable f (μ.map (fun x : ℝ => v.f x)) :=
    P625.aem_supported pWin.isOpen.measurableSet hn hf.diff.continuousOn
  change ENNReal.ofReal (S04.boundaryScale 2) •
    (S04.boundaryCritical v.W v.I (chg 2 v.W (f ∘ v.f) h)).map
      (fun x : ℝ => f (v.f x)) =
    (ENNReal.ofReal (S04.boundaryScale 2) • μ.map (fun x : ℝ => v.f x)).map f
  rw [Measure.map_smul _ mf, AEMeasurable.map_map_of_aemeasurable mf mv,
    ← chg_comp 2 hf v.conf, ← hk]
  rfl

theorem weldArc_push {h k : PField} {f : ℂ → ℂ} (hf : Conf f pWin pWin)
    (hk : k = chg 2 pWin f h) {L M : Loop} (hM : M.IsSimple)
    (hsub : M.trace ⊆ pt '' points pWin) (himage : f '' inside M = inside L)
    (htrace : L.trace = pt '' (f '' flat M.trace)) {A : Set ℂ}
    (H : WeldArc k M A) : WeldArc h L (f '' A) := by
  rcases H with rfl | ⟨hA, u, v, huv⟩
  · exact Or.inl (image_empty f)
  · have hAp := hA.trans (flat_trace_sub hsub)
    refine Or.inr ⟨?_, push hf hk (himage ▸ mapsTo_image f _) hAp u,
      push hf hk (maps_outside hf hM hsub himage htrace) hAp v, ?_⟩
    · rw [P889.flat_trace_image htrace]
      exact image_mono hA
    · rw [push_length, push_length, huv]

/-- Pull a parent inner chart back through the embedding. -/
theorem ringChart_pull {f : ℂ → ℂ} (hf : Conf f pWin pWin) {L M : Loop}
    (hM : M.IsSimple) (hsub : M.trace ⊆ pt '' points pWin)
    (himage : f '' inside M = inside L)
    (htrace : L.trace = pt '' (f '' flat M.trace)) {p : ℂ} {b : ℂ → ℂ}
    (hb : RingChart 0 (inside L) (flat L.trace) p b) :
    ∃ (q : ℂ) (a : ℂ → ℂ), RingChart 0 (inside M) (flat M.trace) q a ∧
      EqOn (f ∘ a) b (ring 0 ∪ S04.boundaryCircle) := by
  let O := points pWin
  let g := Function.invFunOn f O
  have hO : IsOpen O := pWin.isOpen
  have hg : DifferentiableOn ℂ g (f '' O) :=
    Lib.N78_RingMap.differentiableOn_invFunOn hO hf.diff hf.inj
  have hgf : ∀ z ∈ O, g (f z) = z := fun z hz =>
    hf.inj (Function.invFunOn_mem (mem_image_of_mem f hz)) hz
      (Function.invFunOn_eq (mem_image_of_mem f hz))
  have hfg : ∀ w ∈ f '' O, f (g w) = w := fun w hw => Function.invFunOn_eq hw
  have hI : inside M ⊆ O := disk_inside_subset hM hsub
  have hT : flat M.trace ⊆ O := flat_trace_sub hsub
  have back : ∀ S ⊆ O, g '' (f '' S) = S := by
    intro S hS
    rw [image_image]
    exact (image_congr fun z hz => hgf z (hS hz)).trans (image_id' S)
  have hbR : MapsTo b (ring 0) (f '' O) := fun z hz =>
    image_mono hI (himage ▸ hb.image ▸ mem_image_of_mem b hz)
  have hbC : MapsTo b (ring 0 ∪ S04.boundaryCircle) (f '' O) := by
    rintro z (hz | hz)
    · exact hbR hz
    · exact image_mono hT
        (P889.flat_trace_image htrace ▸ hb.edge ▸ mem_image_of_mem b hz)
  have he : EqOn (f ∘ (g ∘ b)) b (ring 0 ∪ S04.boundaryCircle) :=
    fun z hz => hfg _ (hbC hz)
  refine ⟨g (b 1), g ∘ b, ⟨hb.radius, hg.comp hb.hol hbR,
    hg.continuousOn.comp hb.cont hbC, ?_, ?_, ?_, rfl⟩, he⟩
  · intro x hx y hy hxy
    exact hb.inj hx hy ((he hx).symm.trans ((congrArg f hxy).trans (he hy)))
  · rw [image_comp, hb.image, ← himage, back _ hI]
  · rw [image_comp, hb.edge, P889.flat_trace_image htrace, back _ hT]

/-- Nullness of the complement of a cover, for an arbitrary (possibly
non-Borel) cover, passes through a map injective on the Borel carrier. -/
theorem null_push {ν : Measure ℂ} {f : ℂ → ℂ} {K S : Set ℂ}
    (mK : MeasurableSet K) (hK : ν Kᶜ = 0) (cf : ContinuousOn f K)
    (hi : InjOn f K) (hS : ν Sᶜ = 0) : (ν.map f) (f '' S)ᶜ = 0 := by
  let T := toMeasurable ν Sᶜ
  have hT : ν T = 0 := (measure_toMeasurable _).trans hS
  have mE : MeasurableSet (f '' (K \ T)) :=
    (MeasurableSet.diff mK (measurableSet_toMeasurable _ _)).image_of_continuousOn_injOn
      (cf.mono sdiff_subset) (hi.mono sdiff_subset)
  have hsub : f '' (K \ T) ⊆ f '' S := image_mono fun z hz => by
    by_contra hn
    exact hz.2 (subset_toMeasurable ν Sᶜ hn)
  apply measure_mono_null (compl_subset_compl.2 hsub)
  rw [Measure.map_apply_of_aemeasurable (P625.aem_supported mK hK cf) mE.compl]
  apply measure_mono_null (t := Kᶜ ∪ T) _ (measure_union_null hK hT)
  intro z hz
  by_contra hn
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
  exact hz (mem_image_of_mem f ⟨hn.1, hn.2⟩)

theorem GapTransport_of : CriticalFK.P892.GapTransport := by
  intro h k f hd hk L M _hL _hLs _hL0 hM hsub _hM0 himage htrace H
  have hf := hd.conf
  obtain ⟨A, hA, hcover⟩ := H
  refine ⟨fun j => f '' A j,
    fun j => weldArc_push hf hk hM hsub himage htrace (hA j), ?_⟩
  intro p b hb Hb
  obtain ⟨q, a, ha, he⟩ := ringChart_pull hf hM hsub himage htrace hb
  have hac : Conf a pWin pWin := ringChart_conf ha (disk_inside_subset hM hsub)
  have hfield : chg 2 pWin a k = chg 2 pWin b h := by
    rw [hk, chg_comp 2 hf hac]
    apply SRO5.chg_congr 2
    rw [P615.points_ringWin]
    exact he.mono subset_union_left
  have Ha : RegularLength (chg 2 pWin a k) := hfield ▸ Hb
  have hn := hcover q a ha Ha
  rw [hfield] at hn
  let μ := circleLen 2 (chg 2 pWin b h)
  have hμ : μ S04.boundaryCircleᶜ = 0 := Hb.2.2.2.1
  have ma : AEMeasurable a μ := P625.aem_supported P88.meas_circle hμ
    (ha.cont.mono subset_union_right)
  have mT := flat_trace_measurable M
  have hK : (μ.map a) (flat M.trace)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable ma mT.compl]
    apply measure_mono_null _ hμ
    intro z hz hc
    exact hz (ha.edge ▸ mem_image_of_mem a hc)
  have cf : ContinuousOn f (flat M.trace) :=
    hf.diff.continuousOn.mono (flat_trace_sub hsub)
  have hmap : μ.map b = (μ.map a).map f := by
    rw [AEMeasurable.map_map_of_aemeasurable (P625.aem_supported mT hK cf) ma]
    apply Measure.map_congr
    filter_upwards [ae_iff.2 hμ] with z hz
    exact (he (Or.inr hz)).symm
  change (μ.map b) (⋃ j, f '' A j)ᶜ = 0
  rw [hmap, ← image_iUnion]
  exact null_push mT hK cf (hf.inj.mono (flat_trace_sub hsub)) hn

end CriticalFK.P1006

#print axioms CriticalFK.P1006.GapTransport_of
