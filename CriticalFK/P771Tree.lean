import CriticalFK.P468LoopRoot
import CriticalFK.P100Outer
import CriticalFK.P281Disk
import CriticalFK.P149BoundaryLaw

/-! For every fixed quantum field the free field has a cutting tree; the critical disk measure is not zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical ENNReal NNReal
namespace CriticalFK.P771
open S44 P25 P468

theorem D2_ne_zero : S41.D2 ≠ 0 := by
  intro h
  have hl := P281.lens_law P149.local_chaos
  rw [show S41.beadLaw 2 2 = 0 from h, Measure.map_zero, withDensity_indicator P281.quadrant_meas] at hl
  have h1 := (withDensity_eq_zero_iff P281.weight_meas.aemeasurable).1 hl.symm
  have h2 : ∀ᵐ p ∂volume.restrict S41.quadrant, False := by
    filter_upwards [h1, ae_restrict_mem P281.quadrant_meas] with p hp hq
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (add_pos hq.1 hq.2) _)).ne' hp
  have h3 : volume S41.quadrant = 0 := by
    simpa [ae_iff] using h2
  rw [show S41.quadrant = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from rfl, Measure.volume_eq_prod,
    Measure.prod_prod] at h3
  simp at h3

/-- For every fixed quantum field almost every free field has a cutting tree. -/
theorem ae_tree (φ : HField) : ∀ᵐ ψ ∂zeroLaw, ∃ ω : Om,
    LoopMatch ω ψ ∧ TreeGeometry ω ∧ TreePockets ω ∧ TreeLines φ ψ ω := by
  obtain ⟨K, hK, hc, hs, hm⟩ := loop_coupling
  have hP := cuttingTree_ok.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hfst : (cuttingTree.P ⊗ₘ K).map Prod.fst = cuttingTree.P := Measure.fst_compProd _ K
  have up : ∀ {R : Om → Prop}, (∀ᵐ ω ∂cuttingTree.P, R ω) → ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, R q.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ h)
  rw [← hs]
  refine (P100.ae_map_any measurable_snd).2 ?_
  filter_upwards [hm, up ae_treeGeometry, up ae_treePockets, ae_treeLines K hc φ]
    with q h1 h2 h3 h4 using ⟨q.1, h1, h2, h3, h4⟩

end CriticalFK.P771
