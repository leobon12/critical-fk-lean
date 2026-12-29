import CriticalFK.P522Core

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P522

/-- Height slabs are normalized restrictions, including the zero-mass case. -/
theorem slab_eq {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryData Ω)
    (hh : Measurable x.height) (k : ℕ) :
    I01.ordinarySlabLaw x k = (x.law {ω | |x.height ω| ≤ (k : ℝ)})⁻¹ •
      x.law.restrict {ω | |x.height ω| ≤ (k : ℝ)} := by
  have hs : MeasurableSet {ω | |x.height ω| ≤ (k : ℝ)} :=
    measurableSet_le hh.abs measurable_const
  change S15.weightedPrototype x.law
    (({ω | |x.height ω| ≤ (k : ℝ)} : Set Ω).indicator 1) = _
  rw [S15.weightedPrototype, lintegral_indicator_one hs, withDensity_indicator_one hs]

theorem slab_ac {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryData Ω)
    (hh : Measurable x.height) (k : ℕ) : I01.ordinarySlabLaw x k ≪ x.law := by
  rw [slab_eq x hh k]
  intro S hS
  have hz : (x.law.restrict {ω | |x.height ω| ≤ (k : ℝ)}) S = 0 :=
    le_antisymm ((Measure.restrict_le_self S).trans hS.le) bot_le
  rw [Measure.smul_apply, hz]
  simp

/-- A positive completed-measurable event survives in one deterministic slab. -/
theorem positive_slab {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryData Ω)
    [IsProbabilityMeasure x.law] (hh : Measurable x.height) {E : Set Ω}
    (hE : NullMeasurableSet E x.law) (hpos : 0 < x.law E) :
    ∃ k, IsProbabilityMeasure (I01.ordinarySlabLaw x k) ∧
      0 < I01.ordinarySlabLaw x k E := by
  let S : ℕ → Set Ω := fun k => {ω | |x.height ω| ≤ (k : ℝ)}
  have hs : ∀ k, MeasurableSet (S k) := fun k => measurableSet_le hh.abs measurable_const
  have hcover : (⋃ k, E ∩ S k) = E := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨k, h, _⟩; exact h
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_ge |x.height ω|
      exact ⟨k, h, hk⟩
  have hex : ∃ k, 0 < x.law (E ∩ S k) := by
    by_contra h
    push_neg at h
    have hz : ∀ k, x.law (E ∩ S k) = 0 := fun k => le_antisymm (h k) bot_le
    have := measure_iUnion_null hz
    rw [hcover] at this
    exact hpos.ne' this
  obtain ⟨k, hk⟩ := hex
  have hkS : x.law (S k) ≠ 0 := (hk.trans_le (measure_mono inter_subset_right)).ne'
  have hkfin : x.law (S k) ≠ ∞ := measure_ne_top _ _
  refine ⟨k, ?_, ?_⟩
  · constructor
    rw [slab_eq x hh k, Measure.smul_apply, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hkS hkfin
  · rw [slab_eq x hh k, Measure.smul_apply,
      Measure.restrict_apply₀' (hs k).nullMeasurableSet]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hkfin) hk.ne'

end CriticalFK.P522
