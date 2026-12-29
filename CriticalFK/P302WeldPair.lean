import CriticalFK.P302WeldMean
import CriticalFK.P295Lines
import CriticalFK.P296Pair

/-!
# P302, welding without H1: two chords with `Count` are a removable pair
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint CriticalFK.S45
open scoped ENNReal

namespace CriticalFK.P302

theorem Count.mono {Ω Ω' c c' : Set ℂ} (h : Count Ω c) (hΩ : Ω' ⊆ Ω) (hc : c' ∩ Ω' ⊆ c) : Count Ω' c' := by
  intro K hK hKc
  obtain ⟨p, hp, C, D₀, hD₀, h1⟩ := h K (hK.trans hΩ) hKc
  exact ⟨p, hp, C, D₀, hD₀, fun D hD 𝒜 h𝒜 => h1 D hD 𝒜 fun a ha =>
    ⟨(h𝒜 a ha).1, fun x hx => ⟨hc ⟨((h𝒜 a ha).2.1 hx).1, hK ((h𝒜 a ha).2.1 hx).2⟩, ((h𝒜 a ha).2.1 hx).2⟩, (h𝒜 a ha).2.2⟩⟩

/-- **The welding theorem with `Count`.** -/
theorem Fit.differentiableOn {Ω c : Set ℂ} {S : ℂ → ℂ} (h : Fit Ω c S) : DifferentiableOn ℂ S Ω :=
  P295.U1_lines_of Ω c S h.isOpen h.cont h.inj h.arcs.closed h.hol h.area fun _ hK hKc => meanSmall h hK hKc

/-- What is asked of the trace of a chord. -/
structure Nice (t : Set ℂ) : Prop where
  ex : ∃ c : Curve, c.Simple ∧ halfChord c ∧ c.finiteTrace = t
  area : volume (t ∩ IGBlueprint.H) = 0
  count : Count IGBlueprint.H t

theorem Nice.arcs {t : Set ℂ} (h : Nice t) : Arcs IGBlueprint.H t := by
  obtain ⟨c, h1, h2, rfl⟩ := h.ex
  exact P296.ArcsChord_of c h1 h2

theorem diffAt {U c c' : Set ℂ} {S : ℂ → ℂ} (hc : Nice c) (hc' : Nice c') (hU : U ⊆ IGBlueprint.H)
    (ho : IsOpen U) (hS : ContinuousOn S U) (hi : InjOn S U) (hm : MapsTo S (U ∩ c) c')
    (hd : DifferentiableOn ℂ S (U \ c)) {x : ℂ} (hx : x ∈ c ∩ U) (hxS : S x ∈ IGBlueprint.H) : DifferentiableAt ℂ S x := by
  obtain ⟨V, hV, hoV, hxV, hVS, e⟩ := P296.patch (P296.arcs_mono hc.arcs hU ho) hc'.arcs hS hi hm ho hx hxS
  have hs : Fit V c S := by
    refine ⟨hoV, hS.mono hV, hi.mono hV, hd.mono (sdiff_subset_sdiff_left hV), P296.arcs_mono hc.arcs (hV.trans hU) hoV,
      measure_mono_null (inter_subset_inter_right _ (hV.trans hU)) hc.area,
      hc.count.mono (hV.trans hU) inter_subset_left, ?_⟩
    rw [e]
    exact hc'.count.mono hVS (inter_subset_left.trans inter_subset_left)
  exact hs.differentiableOn.differentiableAt (hoV.mem_nhds hxV)

/-- **The class of nice traces is removable.** -/
theorem remClass : S41.RemClass {t | Nice t} := by
  intro c hc c' hc' U hU ho S hS hi hm hd
  refine P296.real_values ho hS hi fun y hy him => ?_
  by_cases hyc : y ∈ c
  · have h0 : 0 ≤ (S y).im := by
      obtain ⟨d, -, h2, rfl⟩ := hc'.ex
      exact P296.im_nonneg h2 (hm ⟨hy, hyc⟩)
    exact diffAt hc hc' hU ho hS hi hm hd ⟨hyc, hy⟩ (P296.mem_H.2 (lt_of_le_of_ne h0 (Ne.symm him)))
  · exact hd.differentiableAt (((P296.arcs_mono hc.arcs hU ho).closed).mem_nhds ⟨hy, hyc⟩)

end CriticalFK.P302
