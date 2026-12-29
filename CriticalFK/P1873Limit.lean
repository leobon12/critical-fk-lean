import CriticalFK.P1873Kernel
import CriticalFK.H20Bounded
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! P1873: the tests with bounded support in an open set are exhausted by the tests in compact sets; equality of image measures
passes to pointwise limits. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1873
open I01 P545

theorem support_closed (q : ℕ) : IsClosed (testSupport q) := isClosed_iInter fun _ => isClosed_closure

/-- Countably many compact sets in V which catch every test with bounded support in V. -/
theorem exists_exhaustion {V : Set ℂ} (hV : IsOpen V) : ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ V) ∧
    ∀ q, ∀ᶠ n in atTop, supportCoordinate (K n) q = H20.compactCoordinate V q := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let E : CompactExhaustion V := default
  have hmono : Monotone fun n => Subtype.val '' E n := fun m n h => image_mono (E.subset h)
  refine ⟨fun n => Subtype.val '' E n, fun n => (E.isCompact n).image continuous_subtype_val, fun n => by
    rintro _ ⟨z, -, rfl⟩; exact z.2, fun q => ?_⟩
  by_cases hq : testSupport q ⊆ V ∧ Bornology.IsBounded (testSupport q)
  · have hc : IsCompact (testSupport q) := Metric.isCompact_of_isClosed_isBounded (support_closed q) hq.2
    have hc' : IsCompact (Subtype.val ⁻¹' testSupport q : Set V) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by simpa using hq.1)
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hc'
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [H20.compactCoordinate_exact V q hq.1 hq.2, supportCoordinate_exact]
    exact fun z hz => hmono hm ⟨⟨z, hq.1 hz⟩, hn hz, rfl⟩
  · refine Eventually.of_forall fun n => ?_
    rw [H20.compactCoordinate, ite_eq_right hq, supportCoordinate, ite_eq_right]
    intro h
    refine hq ⟨h.trans ?_, ((E.isCompact n).image continuous_subtype_val).isBounded.subset h⟩
    rintro _ ⟨z, -, rfl⟩; exact z.2

theorem lintegral_limit {A Z : Type*} [MeasurableSpace A] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure A) [IsFiniteMeasure μ] {T : ℕ → A → Z} {S : A → Z} (hT : ∀ n, Measurable (T n)) (hS : Measurable S)
    (hl : ∀ a, Tendsto (fun n => T n a) atTop (𝓝 (S a))) (f : Z →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ z, f z ∂μ.map (T n)) atTop (𝓝 (∫⁻ z, f z ∂μ.map S)) := by
  have hf : Measurable fun z => (f z : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  simp only [lintegral_map hf (hT _), lintegral_map hf hS]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist 0 f : ℝ≥0∞)) (fun n => hf.comp (hT n))
    (fun n => ae_of_all _ fun a => ENNReal.coe_le_coe.2 (f.apply_le_nndist_zero _)) ?_ (ae_of_all _ fun a =>
      (ENNReal.continuous_coe.tendsto _).comp ((f.continuous.tendsto _).comp (hl a)))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)

/-- Equal image measures of X n and X' n give equal image measures of the pointwise limits. -/
theorem map_limit {A A' Z : Type*} [MeasurableSpace A] [MeasurableSpace A'] [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [HasOuterApproxClosed Z] {m : Measure A} {m' : Measure A'} [IsFiniteMeasure m] [IsFiniteMeasure m']
    {X : ℕ → A → Z} {Y : A → Z} {X' : ℕ → A' → Z} {Y' : A' → Z} (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hX' : ∀ n, Measurable (X' n)) (hY' : Measurable Y') (h : ∀ a, Tendsto (fun n => X n a) atTop (𝓝 (Y a)))
    (h' : ∀ a, Tendsto (fun n => X' n a) atTop (𝓝 (Y' a))) (e : ∀ n, m.map (X n) = m'.map (X' n)) :
    m.map Y = m'.map Y' := by
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have h1 := lintegral_limit m hX hY h f
  simp only [e] at h1
  exact tendsto_nhds_unique h1 (lintegral_limit m' hX' hY' h' f)

/-- The instance used for the values of the tests. -/
example : HasOuterApproxClosed (Costs × Costs) := inferInstance

end CriticalFK.P1873
