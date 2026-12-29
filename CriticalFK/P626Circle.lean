import CriticalFK.P626Labels
import CriticalFK.P30Box
import CriticalFK.P625Flat

/-! Full circle measures and the transition between two boundary charts. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped Classical ENNReal

namespace CriticalFK.P626
open S04

theorem circleLength_map {ν : Measure ℂ} {s : ℝ} {f : ℂ → ℂ}
    (H : CircleLength ν s) (hc : ContinuousOn f boundaryCircle)
    (hb : BijOn f boundaryCircle boundaryCircle) : CircleLength (ν.map f) s := by
  have mf := P613.circle_aemeasurable H.1 hc
  have hν : ∀ᵐ z ∂ν, z ∈ boundaryCircle := by rw [ae_iff]; exact H.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.map_apply_of_aemeasurable mf P91.measurableSet_circle.compl]
    exact measure_mono_null (fun z hz => fun h => hz (hb.mapsTo h)) H.1
  · rw [Measure.map_apply_of_aemeasurable mf MeasurableSet.univ, preimage_univ]
    exact H.2.1
  · intro z
    rw [Measure.map_apply_of_aemeasurable mf (measurableSet_singleton z),
      ← measure_inter_conull H.1]
    by_cases hz : z ∈ boundaryCircle
    · obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
      exact measure_mono_null (fun v hv => hb.injOn hv.2 hw hv.1) (H.2.2.1 w)
    · exact measure_mono_null (fun v hv => (hz (hv.1 ▸ hb.mapsTo hv.2)).elim)
        (measure_empty (μ := ν))
  · intro O hO hO'
    obtain ⟨y, hyO, hyC⟩ := hO'
    obtain ⟨x, hx, hxy⟩ := hb.surjOn hyC
    have hn : f ⁻¹' O ∈ 𝓝[boundaryCircle] x :=
      (hc x hx) (hO.mem_nhds (hxy ▸ hyO))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hn
    rw [Measure.map_apply_of_aemeasurable mf hO.measurableSet]
    have hp := H.2.2.2 (ball x ε) isOpen_ball ⟨x, mem_ball_self hε, hx⟩
    have he : ν (ball x ε ∩ boundaryCircle) = ν (ball x ε) := measure_inter_conull H.1
    exact (he.symm ▸ hp).trans_le (measure_mono hsub)

theorem circle_compact : IsCompact boundaryCircle := by
  have he : boundaryCircle = sphere (0 : ℂ) 1 := by
    ext z
    simp [boundaryCircle, mem_sphere_iff_norm]
  rw [he]
  exact isCompact_sphere _ _

/-- The inverse of one boundary chart composed with another is a continuous
bijection of the circle. Their values away from the circle are irrelevant. -/
theorem boundary_transition {a b : ℂ → ℂ}
    (ha : ContinuousOn a boundaryCircle) (hb : ContinuousOn b boundaryCircle)
    (hia : InjOn a boundaryCircle) (hib : InjOn b boundaryCircle)
    (he : a '' boundaryCircle = b '' boundaryCircle) :
    let f := Function.invFunOn a boundaryCircle ∘ b
    ContinuousOn f boundaryCircle ∧ BijOn f boundaryCircle boundaryCircle ∧
      EqOn (a ∘ f) b boundaryCircle := by
  dsimp only
  have hm : MapsTo b boundaryCircle (a '' boundaryCircle) := by
    rw [he]
    exact mapsTo_image b boundaryCircle
  have hmaps : MapsTo (Function.invFunOn a boundaryCircle ∘ b)
      boundaryCircle boundaryCircle := by
    intro z hz
    exact Function.invFunOn_mem (hm hz)
  have hright : EqOn (a ∘ (Function.invFunOn a boundaryCircle ∘ b)) b
      boundaryCircle := fun z hz => Function.invFunOn_eq (hm hz)
  refine ⟨(P30.continuousOn_inv_compact circle_compact ha hia).comp hb hm,
    ⟨hmaps, ?_, ?_⟩, hright⟩
  · intro z hz w hw heq
    apply hib hz hw
    rw [← hright hz, ← hright hw]
    exact congrArg a heq
  · intro z hz
    have haz : a z ∈ b '' boundaryCircle := he ▸ mem_image_of_mem a hz
    obtain ⟨w, hw, hew⟩ := haz
    refine ⟨w, hw, ?_⟩
    change Function.invFunOn a boundaryCircle (b w) = z
    rw [hew, hia.leftInvOn_invFunOn hz]

/-- Equal measures on the physical boundary induce the corresponding measure
on the source circle, even for charts with nonmeasurable values elsewhere. -/
theorem boundary_measure_transition {μ ν : Measure ℂ} {a b : ℂ → ℂ}
    (hμ : μ boundaryCircleᶜ = 0) (hν : ν boundaryCircleᶜ = 0)
    (ha : ContinuousOn a boundaryCircle) (hb : ContinuousOn b boundaryCircle)
    (hia : InjOn a boundaryCircle)
    (he : μ.map b = ν.map a) :
    μ.map (Function.invFunOn a boundaryCircle ∘ b) = ν := by
  have ma := P613.circle_aemeasurable hν ha
  have mb := P613.circle_aemeasurable hμ hb
  have hK := circle_compact.image_of_continuousOn ha
  have hKa : (ν.map a) (a '' boundaryCircle)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable ma hK.measurableSet.compl]
    exact measure_mono_null
      (fun z hz hc => hz (mem_image_of_mem a hc)) hν
  have mka := P625.aem_supported hK.measurableSet hKa
    (P30.continuousOn_inv_compact circle_compact ha hia)
  have mkb : AEMeasurable (Function.invFunOn a boundaryCircle) (μ.map b) :=
    he.symm ▸ mka
  calc
    _ = (μ.map b).map (Function.invFunOn a boundaryCircle) :=
      (AEMeasurable.map_map_of_aemeasurable mkb mb).symm
    _ = (ν.map a).map (Function.invFunOn a boundaryCircle) := by rw [he]
    _ = ν.map (Function.invFunOn a boundaryCircle ∘ a) :=
      AEMeasurable.map_map_of_aemeasurable mka ma
    _ = ν.map id := by
      apply Measure.map_congr
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with z hz
      exact hia.leftInvOn_invFunOn (not_not.1 hz)
    _ = ν := Measure.map_id

theorem boundary_labels_match {μ ν : Measure ℂ} {s : ℝ} {a b : ℂ → ℂ}
    (hs : 0 < s) (H : CircleLength μ s) (hν : ν boundaryCircleᶜ = 0)
    (ha : ContinuousOn a boundaryCircle) (hb : ContinuousOn b boundaryCircle)
    (hia : InjOn a boundaryCircle) (hib : InjOn b boundaryCircle)
    (he : a '' boundaryCircle = b '' boundaryCircle)
    (hm : μ.map b = ν.map a) (hr : b 1 = a 1)
    (ho : ∀ z ∈ boundaryCircle, z ≠ 1 → ∀ w ∈ boundaryCircle, w ≠ 1 →
      (turn 1 (Function.invFunOn a boundaryCircle (b z)) <
        turn 1 (Function.invFunOn a boundaryCircle (b w)) ↔
        turn 1 w < turn 1 z)) :
    CircleLength ν s ∧ ∀ t : ℝ, b (boundaryLabel μ 1 t) =
      a (boundaryLabel ν 1 (-t)) := by
  let f := Function.invFunOn a boundaryCircle ∘ b
  obtain ⟨hc, hbij, hab⟩ := boundary_transition ha hb hia hib he
  have hmap := boundary_measure_transition H.1 hν ha hb hia hm
  have H' : CircleLength ν s := hmap ▸ circleLength_map H hc hbij
  have hf1 : f 1 = 1 := by
    dsimp only [f, Function.comp_apply]
    rw [hr]
    exact hia.leftInvOn_invFunOn norm_one
  refine ⟨H', fun t => ?_⟩
  have heq := label_reverse hs H H' hc hbij.mapsTo hmap hf1 ho t
  rw [← hab (P91.label_mem μ norm_one t)]
  exact congrArg a heq

end CriticalFK.P626

#print axioms CriticalFK.P626.circleLength_map
#print axioms CriticalFK.P626.boundary_transition
#print axioms CriticalFK.P626.boundary_measure_transition
#print axioms CriticalFK.P626.boundary_labels_match
