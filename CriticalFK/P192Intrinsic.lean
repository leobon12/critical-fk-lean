import CriticalFK.P192Count
import CriticalFK.P84Area
import CriticalFK.P191AreaMarks

/-! P192: the two side areas of a loop of a finite map, without a placement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09 InteractingSLE.WangWu

abbrev srcTrace (x : FiniteSample) (i : SourceLoop x) : Set (Source x) :=
  ST1.interfaceTrace (ST1.representative x.2.1).1.val (ST1.representative x.2.1).2 i

/-- Every complementary component of the loop has area above the cutoff. -/
def BothSides (x : FiniteSample) (i : SourceLoop x) (δ : ℝ) : Prop :=
  ∀ z ∈ (srcTrace x i)ᶜ, ENNReal.ofReal δ <
    ST1.area (ST1.representative x.2.1).1.val (connectedComponentIn (srcTrace x i)ᶜ z)

/-- Perimeter on the side with the given colour, as in `markedDegree`. -/
def colourDegree (x : FiniteSample) (c : Bool) (i : SourceLoop x) : ℕ :=
  if c then S03.redPerimeter (ST1.representative x.2.1) i
  else S03.bluePerimeter (ST1.representative x.2.1) i

def finLoops (x : FiniteSample) (a b δ : ℝ) (c : Bool) : Set (SourceLoop x) :=
  {i | a ≤ colourDegree x c i / S03.B x.1 ∧ colourDegree x c i / S03.B x.1 ≤ b ∧ BothSides x i δ}

theorem inner_connected {η : Loop} (hj : Jordan η) : IsPreconnected (loopInterior η) := by
  rw [← P39.inside_eq_loopInterior hj.1 hj.2]
  exact (isPreconnected_jordanIn (P39.planeTrace_jordan hj.1 hj.2)).image _
    OnePoint.continuous_coe.continuousOn

theorem inner_nonempty {η : Loop} (hj : Jordan η) : (loopInterior η).Nonempty := by
  rw [← P39.inside_eq_loopInterior hj.1 hj.2]
  obtain ⟨G, -, hG⟩ := exists_homeomorph_jordanIn (P39.planeTrace_jordan hj.1 hj.2)
  rw [← hG]
  exact ((Metric.nonempty_ball.2 one_pos).image _).image _

/-- The two designated sides are the complementary components. -/
theorem side_component {η : Loop} (hj : Jordan η) (s : Bool) {z : ST3.Sphere}
    (hz : z ∈ S08.sideDomain η s) : connectedComponentIn η.traceᶜ z = S08.sideDomain η s := by
  cases s
  · have hz' : z ∈ loopInterior η := hz
    have hsub : loopInterior η ⊆ η.traceᶜ := fun x hx ht => hx (Or.inl ht)
    refine subset_antisymm (fun x hx => ?_)
      ((inner_connected hj).subset_connectedComponentIn hz' hsub)
    rintro (ht | ho)
    · exact connectedComponentIn_subset _ _ hx ht
    · refine hz' (Or.inr ?_)
      rw [connectedComponentIn_eq ho, ← connectedComponentIn_eq hx]
      exact mem_connectedComponentIn (hsub hz')
  · exact (connectedComponentIn_eq hz).symm

theorem side_nonempty {η : Loop} (hj : Jordan η) (s : Bool) : (S08.sideDomain η s).Nonempty := by
  cases s
  · exact inner_nonempty hj
  · exact ⟨_, mem_connectedComponentIn hj.2⟩

theorem side_subset (η : Loop) (s : Bool) : S08.sideDomain η s ⊆ η.traceᶜ := by
  cases s
  · exact fun x hx ht => hx (Or.inl ht)
  · exact connectedComponentIn_subset _ _

theorem side_isOpen {η : Loop} (hj : Jordan η) (s : Bool) : IsOpen (S08.sideDomain η s) :=
  (isOpen_jordan_side s).preimage
    ((continuous_const (y := (⟨η, hj⟩ : JordanLoop))).prodMk continuous_id)

theorem bothSides_iff (x : FiniteSample) (i : SourceLoop x) (δ : ℝ) (H : Source x ≃ₜ ST3.Sphere)
    {η : Loop} (hj : Jordan η) (ht : η.trace = H '' srcTrace x i) :
    BothSides x i δ ↔ ENNReal.ofReal δ < placedArea x H (S08.sideDomain η false) ∧
      ENNReal.ofReal δ < placedArea x H (S08.sideDomain η true) := by
  have hc (z : Source x) (hz : z ∈ (srcTrace x i)ᶜ) :
      connectedComponentIn (srcTrace x i)ᶜ z = H ⁻¹' connectedComponentIn η.traceᶜ (H z) := by
    rw [ht, ← image_compl_eq H.bijective, ← H.image_connectedComponentIn hz,
      H.injective.preimage_image]
  have hm (s) : placedArea x H (S08.sideDomain η s) =
      ST1.area (ST1.representative x.2.1).1.val (H ⁻¹' S08.sideDomain η s) :=
    Measure.map_apply H.continuous.measurable (side_isOpen hj s).measurableSet
  have hmem (z : Source x) : z ∈ (srcTrace x i)ᶜ ↔ H z ∈ η.traceᶜ := by
    rw [ht, mem_compl_iff, mem_compl_iff, H.injective.mem_set_image]
  constructor
  · intro h
    have hs (s) : ENNReal.ofReal δ < placedArea x H (S08.sideDomain η s) := by
      obtain ⟨w, hw⟩ := side_nonempty hj s
      have hz : H.symm w ∈ (srcTrace x i)ᶜ := by
        rw [hmem, H.apply_symm_apply]; exact side_subset η s hw
      have := h _ hz
      rwa [hc _ hz, H.apply_symm_apply, side_component hj s hw, ← hm] at this
    exact ⟨hs false, hs true⟩
  · rintro ⟨h0, h1⟩ z hz
    have hzc : H z ∈ S08.sideDomain η false ∪ S08.sideDomain η true := by
      by_contra hn
      exact ((hmem z).1 hz) (sides_cover η false hn)
    rw [hc z hz]
    rcases hzc with hs | hs
    · rw [side_component hj false hs, ← hm]; exact h0
    · rw [side_component hj true hs, ← hm]; exact h1

theorem placedArea_prob (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) :
    IsProbabilityMeasure (placedArea x H) :=
  (Measure.isProbabilityMeasure_map_iff H.continuous.measurable.aemeasurable).2 inferInstance

theorem placed_trace_null (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) (i : SourceLoop x) :
    placedArea x H (H '' srcTrace x i) = 0 := by
  have hcl : IsClosed (H '' srcTrace x i) := H.isClosedMap _ (P84.trace_closed _ i)
  rw [placedArea, Measure.map_apply H.continuous.measurable hcl.measurableSet,
    H.injective.preimage_image]
  exact P84.trace_null _ i

#print axioms bothSides_iff
end CriticalFK.P192
