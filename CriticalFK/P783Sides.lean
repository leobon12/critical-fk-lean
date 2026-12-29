import CriticalFK.P495SidesTopology
import CriticalFK.S08DefsPalm

/-! P783: the two sides of a loop seen in another chart of the sphere. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P783
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection)
open S08

/-- Transport of the two sides. `b` is the old side which contains the new pole. -/
theorem moved_sides {L : Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace)
    (g : ST3.Sphere ≃ₜ ST3.Sphere) {b : Bool} (hb : g.symm OnePoint.infty ∈ sideDomain L b) :
    sideDomain (L.map g) true = g '' sideDomain L b ∧
      sideDomain (L.map g) false = g '' sideDomain L (!b) := by
  have h2 := P495.sideDomains_twoSides hs hi
  obtain ⟨A, B, hAB, hA, hB⟩ : ∃ A B, P209.TwoSides L.trace A B ∧ sideDomain L b = A ∧
      sideDomain L (!b) = B := by
    cases b
    · exact ⟨_, _, h2, rfl, rfl⟩
    · exact ⟨_, _, h2.symm, rfl, rfl⟩
  have hI := hAB.image g
  rw [← P38.loop_map_trace] at hI
  have hp : (OnePoint.infty : ST3.Sphere) ∈ g '' A := ⟨_, hA ▸ hb, g.apply_symm_apply _⟩
  have ht : sideDomain (L.map g) true = g '' A := hI.compA hp
  refine ⟨by rw [ht, hA], ?_⟩
  rw [hB]
  change ((L.map g).trace ∪ sideDomain (L.map g) true)ᶜ = _
  rw [ht]
  ext z
  have hu : z ∈ g '' A ∨ z ∈ g '' B ↔ z ∉ (L.map g).trace := by
    change z ∈ g '' A ∪ g '' B ↔ z ∈ (L.map g).traceᶜ
    rw [hI.union]
  have hd : z ∈ g '' A → z ∈ g '' B → False := fun h h' => hI.disj.le_bot ⟨h, h'⟩
  simp only [mem_compl_iff, mem_union]
  tauto

/-- The integrand of the refreshed count, in terms of the new record alone. -/
def sepWeight (F : Bool → ℝ≥0∞) (L : Loop) (x y : ST3.Sphere) : ℝ≥0∞ :=
  (if x ∈ sideDomain L false ∧ y ∈ sideDomain L true then F false else 0) +
    if x ∈ sideDomain L true ∧ y ∈ sideDomain L false then F true else 0

theorem moved_count {L : Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace)
    (g : ST3.Sphere ≃ₜ ST3.Sphere) (hg : g.symm OnePoint.infty ∉ L.trace) (F : Bool → ℝ≥0∞)
    (z : ST3.Sphere) :
    (if z ∈ loopInterior L then F (decide (g.symm OnePoint.infty ∈ sideDomain L false)) else 0) =
      sepWeight F (L.map g) (g z) (g OnePoint.infty) := by
  have h2 := P495.sideDomains_twoSides hs hi
  have hu : g.symm OnePoint.infty ∈ sideDomain L false ∪ sideDomain L true := h2.union ▸ hg
  have ho : (OnePoint.infty : ST3.Sphere) ∈ sideDomain L true := mem_connectedComponentIn hi
  have hn : (OnePoint.infty : ST3.Sphere) ∉ sideDomain L false :=
    fun h => h2.disj.le_bot ⟨h, ho⟩
  have hI : loopInterior L = sideDomain L false := rfl
  unfold sepWeight
  rcases hu with hb | hb
  · obtain ⟨h3, h4⟩ := moved_sides hs hi g hb
    rw [h3, h4]
    simp [g.injective.mem_set_image, hb, ho, hn, hI]
  · obtain ⟨h3, h4⟩ := moved_sides hs hi g hb
    have hb' : g.symm OnePoint.infty ∉ sideDomain L false := fun h => h2.disj.le_bot ⟨h, hb⟩
    rw [h3, h4]
    simp [g.injective.mem_set_image, hb', ho, hn, hI]

/-- The two areas add up to one when the loop has no area. -/
theorem side_areas {L : Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace)
    (μ : Measure ST3.Sphere) [IsProbabilityMeasure μ] (h0 : μ L.trace = 0) :
    μ (sideDomain L false) + μ (sideDomain L true) = 1 := by
  have h2 := P495.sideDomains_twoSides hs hi
  rw [← measure_union h2.disj h2.openB.measurableSet, h2.union,
    prob_compl_eq_one_sub (P170.trace_isClosed L).measurableSet, h0, tsub_zero]

/-- Fair side times the separation weight. -/
theorem weight_eq {a b : ℝ≥0∞} (h : a + b = 1) (F : Bool → ℝ≥0∞) :
    a * b * F false + b * a * F true =
      2⁻¹ * (separationWeight a.toReal * F false) + 2⁻¹ * (separationWeight b.toReal * F true) := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_self_add)
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
  have hr : a.toReal + b.toReal = 1 := by rw [← ENNReal.toReal_add ha hb, h, ENNReal.toReal_one]
  have key (x y : ℝ≥0∞) (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hxy : x.toReal + y.toReal = 1) :
      2⁻¹ * separationWeight x.toReal = x * y := by
    rw [separationWeight, show 1 - x.toReal = y.toReal by linarith, mul_assoc,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy, ENNReal.ofReal_ofNat, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [← mul_assoc, ← mul_assoc, key a b ha hb hr, key b a hb ha (by linarith)]

#print axioms moved_count
#print axioms weight_eq
end CriticalFK.P783
