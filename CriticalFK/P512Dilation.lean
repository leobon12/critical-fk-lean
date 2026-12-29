import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The measure-theoretic dilation argument for core oscillations. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace CriticalFK.P512

/-- Ordered identically distributed extended nonnegative random variables agree
almost surely. The bounded reciprocal test also detects the value infinity. -/
lemma ae_eq_of_le_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ≥0∞}
    (h : IdentDistrib X Y μ μ) (hle : X ≤ᵐ[μ] Y) : X =ᵐ[μ] Y := by
  have hm : Measurable (fun x : ℝ≥0∞ => (x + 1)⁻¹) := by fun_prop
  have hi := (h.comp hm).lintegral_eq
  have hb : (∫⁻ ω, (Y ω + 1)⁻¹ ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ ω, (Y ω + 1)⁻¹ ∂μ) ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ :=
        lintegral_mono fun ω => ENNReal.inv_le_one.mpr (le_add_left le_rfl)
      _ < ∞ := by simpa using measure_lt_top μ univ
  have he : (fun ω => (Y ω + 1)⁻¹) =ᵐ[μ] (fun ω => (X ω + 1)⁻¹) := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ hb (hm.comp_aemeasurable
      h.aemeasurable_fst) hi.le
    filter_upwards [hle] with ω hω
    exact ENNReal.inv_le_inv' (add_le_add hω le_rfl)
  filter_upwards [he] with ω hω
  have ha : Y ω + 1 = X ω + 1 := by
    simpa only [inv_inv] using congrArg (fun t : ℝ≥0∞ => t⁻¹) hω
  exact ((ENNReal.add_left_inj ENNReal.one_ne_top).mp ha).symm

/-- A finite law invariant under a dilation greater than one is supported on
zero and infinity; no moment assumption on the random variable is needed. -/
lemma ae_zero_or_top_of_dilation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞}
    {R : ℝ≥0∞} (hR : 1 < R)
    (h : IdentDistrib X (fun ω => R * X ω) μ μ) :
    ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = ∞ := by
  have he := ae_eq_of_le_identDistrib h
    (Eventually.of_forall fun ω => le_mul_of_one_le_left' hR.le)
  filter_upwards [he] with ω hω
  by_cases hzero : X ω = 0
  · exact Or.inl hzero
  right
  by_contra htop
  exact hR.ne' ((ENNReal.mul_eq_right hzero htop).mp hω.symm)

end CriticalFK.P512

#print axioms CriticalFK.P512.ae_zero_or_top_of_dilation
