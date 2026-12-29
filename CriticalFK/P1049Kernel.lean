import CriticalFK.P890Plan
import CriticalFK.P47Kernel
import Mathlib.Probability.Kernel.Composition.MeasureComp

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1049
open S49 ST3 P719 P890

theorem measurable_core_mean (marks : E1_marks) {G : Core → ℝ≥0∞}
    (hG : Measurable G) :
    Measurable fun l : Ioi (0 : ℝ) => ∫⁻ y, G y ∂coreLaw l := by
  have h := (marks 1 one_pos).2.2.2.2.2.2
    (fun h : PField => ∫⁻ Γ, G (h, Γ) ∂nest) hG.lintegral_prod_right'
  convert h using 1
  funext l
  have :=  (marks l l.property).1
  exact lintegral_prod _ hG.aemeasurable

def positiveCore (l : ℝ) : Measure Core := if 0 < l then coreLaw l else 0

theorem measurable_positiveCore (marks : E1_marks) : Measurable positiveCore := by
  have hm : Measurable (fun l : Ioi (0 : ℝ) => coreLaw l) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    convert measurable_core_mean marks (measurable_const.indicator hB :
      Measurable (B.indicator (fun _ => (1 : ℝ≥0∞)))) using 1
    ext l
    exact (lintegral_indicator_one hB).symm
  have h := Measurable.dite (s := Ioi (0 : ℝ))
    (f := fun l : Ioi (0 : ℝ) => coreLaw l) (g := fun _ => (0 : Measure Core))
    hm measurable_const measurableSet_Ioi
  convert h using 1
  ext l
  by_cases hl : 0 < l <;> simp [positiveCore, hl]

def coreKernel (marks : E1_marks) : Kernel ℝ Core :=
  ⟨positiveCore, measurable_positiveCore marks⟩

def areaWindow (n : ℕ) : Set Core :=
  {y | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ mass 2 y.1 ∧
    mass 2 y.1 ≤ ENNReal.ofReal ((n : ℝ) + 2)}

theorem measurable_areaWindow (n : ℕ) : MeasurableSet (areaWindow n) :=
  (measurableSet_le measurable_const (P601.measurable_mass.comp measurable_fst)).inter
    (measurableSet_le (P601.measurable_mass.comp measurable_fst) measurable_const)

theorem mem_areaWindow {y : Core} (h0 : 0 < mass 2 y.1) (hf : mass 2 y.1 < ⊤) :
    y ∈ ⋃ n, areaWindow n := by
  have ht : 0 < (mass 2 y.1).toReal := ENNReal.toReal_pos h0.ne' hf.ne
  obtain ⟨n, hn⟩ := exists_nat_gt (max (mass 2 y.1).toReal (mass 2 y.1).toReal⁻¹)
  apply mem_iUnion.2
  refine ⟨n, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hf.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [one_div]
    apply (inv_le_comm₀ (by positivity) ht).2
    exact ((le_max_right _ _).trans hn.le).trans (by linarith)
  · rw [← ENNReal.ofReal_toReal hf.ne]
    exact ENNReal.ofReal_le_ofReal (((le_max_left _ _).trans hn.le).trans (by linarith))

instance coreKernel_sfinite (marks : E1_marks) : IsSFiniteKernel (coreKernel marks) := by
  apply P47.kernel_sfinite_of_exhaustion positiveCore (measurable_positiveCore marks)
    (disjointed areaWindow) (MeasurableSet.disjointed measurable_areaWindow)
    (disjoint_disjointed areaWindow)
  · intro l
    rw [iUnion_disjointed]
    by_cases hl : 0 < l
    · rw [positiveCore, ite_eq_left hl]
      have :=  (marks l hl).1
      have h : ∀ᵐ y ∂coreLaw l, 0 < mass 2 y.1 ∧ mass 2 y.1 < ⊤ :=
        Measure.quasiMeasurePreserving_fst.ae ((marks l hl).2.1.mono fun _ h => h.2)
      exact ae_iff.1 (h.mono fun y hy => mem_areaWindow hy.1 hy.2)
    · simp [positiveCore, hl]
  · intro l n
    by_cases hl : 0 < l
    · rw [positiveCore, ite_eq_left hl]
      exact (measure_mono (disjointed_subset _ _)).trans_lt
        ((area_window_bound marks hl (window_parameters n n).1
          (window_parameters n n).2).trans_lt (ENNReal.mul_lt_top
            ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    · simp [positiveCore, hl]

def coreMixture (marks : E1_marks) : Measure Core :=
  coreKernel marks ∘ₘ volume.restrict (Ioi (0 : ℝ))

instance coreMixture_sfinite (marks : E1_marks) : SFinite (coreMixture marks) := by
  unfold coreMixture
  infer_instance

end CriticalFK.P1049

#print axioms CriticalFK.P1049.coreMixture_sfinite
