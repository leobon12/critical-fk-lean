import CriticalFK.F04CauchyTestFunctions

/-! # The two coordinate generators and their bounds. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Semigroup

def leftDifference (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) (u : ℝ) : ℝ :=
  secondDifference (fun x => f (x, z.2)) z.1 u

def rightDifference (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) (u : ℝ) : ℝ :=
  secondDifference (fun y => f (z.1, y)) z.2 u

def leftGenerator (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  generator (fun x => f (x, z.2)) z.1

def rightGenerator (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  generator (fun y => f (z.1, y)) z.2

def pairGenerator (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  leftGenerator f z + rightGenerator f z

lemma left_quotient_bound {f : (ℝ × ℝ) → ℝ} {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) (u : ℝ) :
    |leftDifference f z u / (4 * u ^ 2)| ≤ envelope C K u :=
  quotient_envelope (fun x => hC (x, z.2)) hK (fun x u => hq (x, z.2) u) z.1 u

lemma measurable_left_quotient {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) (z : ℝ × ℝ) :
    Measurable (fun u => leftDifference f z u / (4 * u ^ 2)) :=
  measurable_quotient (hm.comp (measurable_id.prodMk measurable_const)) z.1

lemma integrable_left_quotient {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    Integrable (fun u => leftDifference f z u / (4 * u ^ 2)) :=
  integrable_quotient (hm.comp (measurable_id.prodMk measurable_const))
    (fun x => hC (x, z.2)) hK (fun x u => hq (x, z.2) u) z.1

theorem leftGenerator_bound {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    |leftGenerator f z| ≤ ∫ u, envelope C K u := by
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_ae (integrable_left_quotient hm hC hK hq z).abs
    (integrable_envelope C K) (ae_of_all _ fun u => left_quotient_bound hC hK hq z u)

theorem continuous_leftGenerator {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2) : Continuous (leftGenerator f) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_integral_filter_of_dominated_convergence (envelope C K)
  · exact Eventually.of_forall fun y =>
      (measurable_left_quotient hf.measurable y).aestronglyMeasurable
  · exact Eventually.of_forall fun y => ae_of_all _ fun u => left_quotient_bound hC hK hq y u
  · exact integrable_envelope C K
  · exact ae_of_all _ fun u => by
      apply ContinuousAt.tendsto
      simp only [leftDifference, secondDifference]
      fun_prop

lemma swap_leftDifference (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) (u : ℝ) :
    leftDifference (f ∘ Prod.swap) z.swap u = rightDifference f z u := rfl

lemma swap_leftGenerator (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    leftGenerator (f ∘ Prod.swap) z.swap = rightGenerator f z := rfl

theorem rightGenerator_bound {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    |rightGenerator f z| ≤ ∫ u, envelope C K u :=
  leftGenerator_bound (hm.comp measurable_swap) (fun z => hC z.swap) hK
    (fun z u => hq z.swap u) z.swap

theorem continuous_rightGenerator {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) : Continuous (rightGenerator f) :=
  (continuous_leftGenerator (hf.comp continuous_swap) (fun z => hC z.swap) hK
    (fun z u => hq z.swap u)).comp continuous_swap

#print axioms continuous_leftGenerator
#print axioms rightGenerator_bound

end CriticalFK.F04.Semigroup
