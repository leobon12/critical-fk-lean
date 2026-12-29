import CriticalFK.P51Locality
import CriticalFK.P51Products
import MoT.Pf.S01_E2

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P51
open S01

/-- Normalization on a compact sampling patch, with the zero measure at zero mass. -/
def normalizedRestriction {E : Type} [MeasurableSpace E]
    (μ : Measure E) (K : Set E) : Measure E := (μ K)⁻¹ • μ.restrict K

theorem measurable_normalizedRestriction {X E : Type}
    [MeasurableSpace X] [MeasurableSpace E] {M : X → Measure E}
    (hM : Measurable M) {K : Set E} (hK : MeasurableSet K) :
    Measurable (fun x => normalizedRestriction (M x) K) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  exact ((Measure.measurable_coe hK).comp hM).inv.mul
    ((Measure.measurable_coe (hs.inter hK)).comp hM)

theorem normalizedRestriction_le_one {E : Type} [MeasurableSpace E]
    (μ : Measure E) (K : Set E) : normalizedRestriction μ K univ ≤ 1 := by
  simpa only [normalizedRestriction, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ] using ENNReal.inv_mul_le_one (μ K)

theorem restrict_ac_normalizedRestriction {E : Type} [MeasurableSpace E]
    (μ : Measure E) {K : Set E} (hfin : μ K < ⊤) :
    μ.restrict K ≪ normalizedRestriction μ K := by
  exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hfin.ne)

theorem normalizedRestriction_smul {E : Type} [MeasurableSpace E]
    (μ : Measure E) (K : Set E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    normalizedRestriction (c • μ) K = normalizedRestriction μ K := by
  simp only [normalizedRestriction, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_smul, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), mul_assoc,
    mul_comm (μ K)⁻¹ c, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]

theorem critical_normalizedRestriction_shift {U : Window} (h : Fld U)
    (c : ℝ) (K : Set ℂ) :
    normalizedRestriction (criticalChaos (shift h c)) K =
      normalizedRestriction (criticalChaos h) K := by
  rw [P52.criticalChaos_shift]
  exact normalizedRestriction_smul _ _
    (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) ENNReal.ofReal_ne_top

/-- Fixed-null-set annihilation gives absolute continuity of the normalized mean. -/
theorem normalizedRestriction_mean_ac {X E : Type}
    [MeasurableSpace X] [MeasurableSpace E] (P : Measure X) {M : X → Measure E}
    (hM : Measurable M) {K : Set E} (hK : MeasurableSet K) (ν : Measure E)
    (hnull : ∀ N : Set E, MeasurableSet N → N ⊆ K → ν N = 0 →
      ∀ᵐ x ∂P, M x N = 0) :
    P.bind (fun x => normalizedRestriction (M x) K) ≪ ν.restrict K := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hzero
  rw [Measure.restrict_apply hN] at hzero
  rw [Measure.bind_apply hN (measurable_normalizedRestriction hM hK).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hnull (N ∩ K) (hN.inter hK) inter_subset_right hzero] with x hx
  simp [normalizedRestriction, Measure.restrict_apply hN, hx]

/-- Independent local random measures annihilate arbitrary product-null sets,
not just null rectangles. No first-moment hypothesis is needed. -/
theorem independent_normalizedRestriction_ac {k : ℕ} {X : Fin k → Type} {E : Type}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace E]
    (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (M : ∀ i, X i → Measure E) (hM : ∀ i, Measurable (M i))
    (K : Fin k → Set E) (hK : ∀ i, MeasurableSet (K i)) (ν : Measure E)
    [∀ i, IsFiniteMeasure (ν.restrict (K i))]
    (hnull : ∀ i N, MeasurableSet N → N ⊆ K i → ν N = 0 →
      ∀ᵐ x ∂P i, M i x N = 0) :
    (Measure.pi P).bind (fun x => Measure.pi
      (fun i => normalizedRestriction (M i (x i)) (K i))) ≪
      Measure.pi (fun i => ν.restrict (K i)) := by
  let R := fun i x => normalizedRestriction (M i x) (K i)
  have hR : ∀ i, Measurable (R i) :=
    fun i => measurable_normalizedRestriction (hM i) (hK i)
  have h1 : ∀ i x, R i x univ ≤ 1 := fun i x => normalizedRestriction_le_one _ _
  haveI (i : Fin k) : IsFiniteMeasure ((P i).bind (R i)) :=
    ⟨(bind_univ_le_one (hR i) (h1 i)).trans_lt ENNReal.one_lt_top⟩
  rw [bind_pi P R hR h1]
  exact MoT.Pf.S01_E2.pi_absolutelyContinuous _ _ fun i =>
    normalizedRestriction_mean_ac (P i) (hM i) (hK i) ν (hnull i)

#print axioms critical_normalizedRestriction_shift
#print axioms independent_normalizedRestriction_ac

end CriticalFK.P51
