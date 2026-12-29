import CriticalFK.P614Transport
import CriticalFK.P38LocalCollection
import CriticalFK.S43StatementsLocal

/-! Exact local agreement transfers almost-sure properties without a Borel
assumption on the property. Weak convergence is not used in this step. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P614

/-- Discarding a measurable event costs at most its probability, even when
the property of the observation is not assumed measurable. -/
theorem map_bad_le {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → X} (hf : Measurable f)
    {E : Set Ω} (hE : MeasurableSet E) {p : X → Prop}
    (hp : ∀ᵐ ω ∂μ, ω ∈ E → p (f ω)) :
    μ.map f {x | ¬ p x} ≤ μ Eᶜ := by
  have hg : ∀ᵐ x ∂(μ.restrict E).map f, p x :=
    Lib.AeFactor.ae_map_of_ae hf ((ae_restrict_iff' hE).2 hp)
  have hd : μ.map f = (μ.restrict E).map f + (μ.restrict Eᶜ).map f := by
    rw [← Measure.map_add _ _ hf, Measure.restrict_add_restrict_compl hE]
  rw [hd, Measure.add_apply, ae_iff.1 hg, zero_add]
  calc (μ.restrict Eᶜ).map f {x | ¬ p x}
      ≤ (μ.restrict Eᶜ).map f univ := measure_mono (subset_univ _)
    _ = μ Eᶜ := by simp [Measure.map_apply hf]

open ST3 (Loop LoopCollection NonconstantLoop Occurrence occurrenceLoop)

local instance : PolishSpace LoopCollection := ST3.collection_polish

/-- An occurrence property passes across exact agreement in a window. -/
theorem occurrence_property_of_agreement {Γ Δ : LoopCollection}
    {U : Set ST3.Sphere} {p : Loop → Prop}
    (h : ∀ a : NonconstantLoop, a.val.trace ⊆ U →
      Γ.multiplicity a = Δ.multiplicity a)
    (hp : ∀ i : Occurrence Γ, p (occurrenceLoop i)) :
    ∀ i : Occurrence Δ, (occurrenceLoop i).trace ⊆ U → p (occurrenceLoop i) := by
  intro i hi
  have hpos : i.val.2 < Γ.multiplicity i.val.1 := by
    rw [h i.val.1 hi]
    exact i.property
  exact hp ⟨i.val, hpos⟩

/-- If couplings with the target can make the probability of a local
discrepancy arbitrarily small, every almost-sure source occurrence property
holds on the target's occurrences in that window. -/
theorem ae_occurrence_property_of_couplings
    (ν : ProbabilityMeasure LoopCollection) {U : Set ST3.Sphere}
    (hU : IsOpen U) {p : Loop → Prop}
    (hc : ∀ ε : ℝ, 0 < ε →
      ∃ Q : ProbabilityMeasure (LoopCollection × LoopCollection),
        (Q : Measure (LoopCollection × LoopCollection)).map Prod.snd = ν ∧
        (∀ᵐ x ∂(Q : Measure (LoopCollection × LoopCollection)),
          ∀ i : Occurrence x.1, p (occurrenceLoop i)) ∧
        (Q : Measure (LoopCollection × LoopCollection))
          {x | ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧
            x.1.multiplicity a ≠ x.2.multiplicity a} ≤ ENNReal.ofReal ε) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection),
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ U → p (occurrenceLoop i) := by
  rw [ae_iff]
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨Q, hQ, hp, hbad⟩ := hc ε hε
  have hb := P38.measurableSet_local_discrepancy hU
  have htrans : ∀ᵐ x ∂(Q : Measure (LoopCollection × LoopCollection)),
      x ∈ {x | ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧
        x.1.multiplicity a ≠ x.2.multiplicity a}ᶜ →
      ∀ i : Occurrence x.2, (occurrenceLoop i).trace ⊆ U → p (occurrenceLoop i) := by
    filter_upwards [hp] with x hx hclear
    apply occurrence_property_of_agreement (hp := hx)
    intro a ha
    exact not_not.1 fun hne => hclear ⟨a, ha, hne⟩
  have hm := map_bad_le (μ := (Q : Measure _))
    (p := fun Γ => ∀ i : Occurrence Γ,
      (occurrenceLoop i).trace ⊆ U → p (occurrenceLoop i))
    measurable_snd hb.compl htrans
  rw [hQ, compl_compl] at hm
  simpa only [zero_add, ENNReal.ofReal_coe_nnreal] using hm.trans hbad

/-- Apply the local-coupling statement to the disk laws in the defining
exhaustion. The disk property remains an explicit premise. -/
theorem ae_occurrence_property_in_disk
    (hc : S43.WholePlaneLocalCoupling)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    {p : Loop → Prop}
    (hp : ∀ R : ℝ, 0 < R → ∀ μ : ProbabilityMeasure LoopCollection,
      S43.IsNestedCLE4In (S43.disk R) μ →
      ∀ᵐ Γ ∂(μ : Measure LoopCollection), ∀ i : Occurrence Γ, p (occurrenceLoop i))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ i : Occurrence Γ,
      (occurrenceLoop i).trace ⊆ S43.disk r → p (occurrenceLoop i) := by
  apply ae_occurrence_property_of_couplings ν
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
  intro ε hε
  obtain ⟨R₀, _, hR₀⟩ := hc ν hν r ε hr hε
  obtain ⟨μ, hμ, _⟩ := hν
  obtain ⟨n, hn⟩ := exists_nat_ge R₀
  obtain ⟨Q, hQ₁, hQ₂, hbad⟩ := hR₀ (n + 1)
    (hn.trans (by linarith)) (μ n) (hμ n)
  refine ⟨Q, hQ₂, ?_, hbad⟩
  apply ae_of_ae_map (μ := (Q : Measure (LoopCollection × LoopCollection)))
    (f := (Prod.fst : LoopCollection × LoopCollection → LoopCollection))
    (p := fun Γ => ∀ i : Occurrence Γ, p (occurrenceLoop i))
    measurable_fst.aemeasurable
  rw [hQ₁]
  exact hp (n + 1) (by positivity) (μ n) (hμ n)

/-- All bounded loop traces are covered simultaneously. This conclusion
does not make any assertion about loops through the point at infinity. -/
theorem ae_occurrence_property_bounded
    (hc : S43.WholePlaneLocalCoupling)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    {p : Loop → Prop}
    (hp : ∀ R : ℝ, 0 < R → ∀ μ : ProbabilityMeasure LoopCollection,
      S43.IsNestedCLE4In (S43.disk R) μ →
      ∀ᵐ Γ ∂(μ : Measure LoopCollection), ∀ i : Occurrence Γ, p (occurrenceLoop i)) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ i : Occurrence Γ,
      (∃ r : ℝ, (occurrenceLoop i).trace ⊆ S43.disk r) → p (occurrenceLoop i) := by
  have hall : ∀ n : ℕ, ∀ᵐ Γ ∂(ν : Measure LoopCollection),
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk (n + 1) →
        p (occurrenceLoop i) :=
    fun n => ae_occurrence_property_in_disk hc hν hp (by positivity)
  filter_upwards [ae_all_iff.2 hall] with Γ hΓ i hi
  obtain ⟨r, hr⟩ := hi
  obtain ⟨n, hn⟩ := exists_nat_ge r
  apply hΓ n i
  exact hr.trans (image_mono (Metric.ball_subset_ball (hn.trans (by linarith))))

#print axioms map_bad_le
#print axioms ae_occurrence_property_bounded

end CriticalFK.P614
