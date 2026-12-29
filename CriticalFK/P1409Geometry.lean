import CriticalFK.P1409Outline

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1409

/-- Internal distances between sufficiently nearby points of an open domain
are finite, in both directions. -/
theorem internal_finite_locally {O : Window} (d : P02.Distance O)
    (hd : P02.IsLocalLengthMetric d) {U : Set O} (hU : IsOpen U)
    (y : O) (hy : y ∈ U) :
    ∀ᶠ z in 𝓝 y, P02.internalDistance d U y z < ∞ ∧
      P02.internalDistance d U z y < ∞ := by
  obtain ⟨N, hN, _, he⟩ := P02.internalDistance_locally_eq d hd U hU y hy
  have hyN : y ∈ N := mem_of_mem_nhds hN
  have hfin : ∀ᶠ z in 𝓝 y, d (y, z) < ∞ := by
    have hc : Continuous (fun z => d (y, z)) :=
      d.continuous.comp (continuous_const.prodMk continuous_id)
    apply (isOpen_lt hc continuous_const).mem_nhds
    change d (y, y) < ∞
    rw [hd.metric.1]
    exact ENNReal.zero_lt_top
  filter_upwards [hN, hfin] with z hz hf
  rw [he y hyN z hz, he z hz y hyN, hd.metric.2.2.1 z y]
  exact ⟨hf, hf⟩

/-- The finite-distance class is clopen in the open domain. -/
theorem finite_class_clopen {O : Window} (d : P02.Distance O)
    (hd : P02.IsLocalLengthMetric d) {U : Set O} (hU : IsOpen U) (x : O) :
    IsClopen {y : U | P02.internalDistance d U x y < ∞} := by
  let S : Set U := {y | P02.internalDistance d U x y < ∞}
  have hloc (y : U) : ∀ᶠ z in 𝓝 y, z ∈ S ↔ y ∈ S := by
    have hf := (continuous_subtype_val.tendsto y).eventually
      (internal_finite_locally d hd hU y y.property)
    filter_upwards [hf] with z hz
    constructor
    · intro h
      exact (P46.internalDistance_triangle d hd U x z y).trans_lt
        (ENNReal.add_lt_top.2 ⟨h, hz.2⟩)
    · intro h
      exact (P46.internalDistance_triangle d hd U x y z).trans_lt
        (ENNReal.add_lt_top.2 ⟨h, hz.1⟩)
  refine ⟨isOpen_compl_iff.1 ?_, ?_⟩
  · apply isOpen_iff_mem_nhds.2
    intro y hy
    filter_upwards [hloc y] with z hz
    exact fun h => hy (hz.1 h)
  · apply isOpen_iff_mem_nhds.2
    intro y hy
    filter_upwards [hloc y] with z hz
    exact hz.2 hy

/-- Connected-component membership propagates the local finite-distance class. -/
theorem finiteInternal_of : FiniteInternal := by
  intro O d hd U hU x y hxy
  obtain ⟨hx, hy⟩ := hxy
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  apply (finite_class_clopen d hd hU x).connectedComponent_subset (x := ⟨x, hx⟩) _ hz
  change P02.internalDistance d U x x < ∞
  rw [P46.internalDistance_self d hd hx]
  exact ENNReal.zero_lt_top

end CriticalFK.P1409
