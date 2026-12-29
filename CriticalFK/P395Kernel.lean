import CriticalFK.S20StatementsEntropy
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! P395: the integral form of the conditional divergence and `U10_4_entropy` (p.188). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal Topology
namespace CriticalFK.P395

section Cond
variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace.CountablyGenerated U]
  (μ : Measure Z) (κ η : Kernel Z U) [IsMarkovKernel κ] [IsMarkovKernel η]

/-- A measurable version of `z ↦ KL(κ z | η z)` where `κ z ≪ η z`. -/
def klVersion (z : Z) : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (klFun (κ.rnDeriv η z u).toReal) ∂η z

omit [IsMarkovKernel κ] in
theorem measurable_klVersion : Measurable (klVersion κ η) := by
  have h := Kernel.measurable_rnDeriv κ η
  unfold klVersion
  refine Measurable.lintegral_kernel_prod_right' (κ := η)
    (f := fun p : Z × U => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal)) ?_
  exact (measurable_klFun.comp h.ennreal_toReal).ennreal_ofReal

variable {κ η} in
theorem klDiv_eq_klVersion {z : Z} (hz : κ z ≪ η z) : klDiv (κ z) (η z) = klVersion κ η z := by
  rw [klDiv_eq_lintegral_klFun_of_ac hz]
  refine lintegral_congr_ae ?_
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := z)] with u hu
  rw [hu]

variable {μ κ η} in
theorem ae_ac_of_lt_top (h : ∫⁻ z, klDiv (κ z) (η z) ∂μ ≠ ∞) : ∀ᵐ z ∂μ, κ z ≪ η z := by
  have hm : MeasurableSet {z | κ z ≪ η z} := Kernel.measurableSet_absolutelyContinuous κ η
  by_contra hcon
  refine h (top_le_iff.1 ?_)
  have h0 : μ {z | κ z ≪ η z}ᶜ ≠ 0 := hcon
  calc ∞ = ∫⁻ _ in {z | κ z ≪ η z}ᶜ, ∞ ∂μ := by simp [ENNReal.top_mul h0]
    _ ≤ ∫⁻ z in {z | κ z ≪ η z}ᶜ, klDiv (κ z) (η z) ∂μ :=
        setLIntegral_mono' hm.compl fun z hz => (klDiv_of_not_ac hz).ge
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The conditional divergence is the average of the divergences of the kernels. -/
theorem klDiv_compProd_right [IsProbabilityMeasure μ] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ z, klDiv (κ z) (η z) ∂μ := by
  by_cases hac : ∀ᵐ z ∂μ, κ z ≪ η z
  · rw [klDiv_eq_lintegral_klFun_of_ac (Measure.AbsolutelyContinuous.compProd_right hac),
      lintegral_congr_ae (hac.mono fun z hz => klDiv_eq_klVersion hz)]
    unfold klVersion
    rw [← Measure.lintegral_compProd
      (f := fun p : Z × U => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal))
      (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
    rw [hp]
  · rw [klDiv_of_not_ac fun h => hac ((Measure.absolutelyContinuous_compProd_right_iff).1 h)]
    by_contra h
    exact hac (ae_ac_of_lt_top (Ne.symm h))

variable {μ κ η} in
theorem aemeasurable_klDiv (hac : ∀ᵐ z ∂μ, κ z ≪ η z) :
    AEMeasurable (fun z => klDiv (κ z) (η z)) μ :=
  ⟨_, measurable_klVersion κ η, hac.mono fun _ hz => klDiv_eq_klVersion hz⟩

end Cond

/-- The logarithm of a density splits along an intermediate reference. -/
theorem llr_split {U : Type*} [MeasurableSpace U] (α β γ : Measure U)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
    (h1 : α ≪ β) (h2 : β ≪ γ) :
    ∀ᵐ u ∂α, llr α γ u = llr α β u + llr β γ u := by
  filter_upwards [(h1.trans h2).ae_le (Measure.rnDeriv_mul_rnDeriv (κ := γ) h1),
    Measure.rnDeriv_pos h1, h1.ae_le (Measure.rnDeriv_pos h2),
    h1.ae_le (Measure.rnDeriv_lt_top α β), (h1.trans h2).ae_le (Measure.rnDeriv_lt_top β γ)]
    with u hu p1 p2 t1 t2
  simp only [llr]
  rw [← hu, Pi.mul_apply, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos p1.ne' t1.ne).ne' (ENNReal.toReal_pos p2.ne' t2.ne).ne']

theorem U10_4_entropy_of : CriticalFK.S20.U10_4_entropy := by
  intro Z R U _ _ _ _ _ _ PZ QZ ν _ _ _ PK QK K _ _ _ f hf
  refine ⟨?_, ?_, ?_⟩
  · -- forget the richer prior
    have hg : Measurable (fun z : Z × U => (f z.1, z.2)) := by fun_prop
    have : IsProbabilityMeasure (QZ.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((QZ ⊗ₘ QK).map fun z => (f z.1, z.2)) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
    obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure QZ
    have : Nonempty U := nonempty_of_isProbabilityMeasure (QK z0)
    set M := (QZ ⊗ₘ QK).map fun z => (f z.1, z.2) with hM
    have hfst : M.fst = QZ.map f := by
      rw [hM, Measure.fst, Measure.map_map measurable_fst hg]
      change (QZ ⊗ₘ QK).map (f ∘ Prod.fst) = _
      rw [← Measure.map_map hf measurable_fst]
      congr 1
      exact Measure.fst_compProd QZ QK
    have hdis : M = QZ.map f ⊗ₘ M.condKernel := by
      rw [← hfst]; exact (M.disintegrate M.condKernel).symm
    have href : (QZ ⊗ₘ K.comap f hf).map (fun z => (f z.1, z.2)) = QZ.map f ⊗ₘ K := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs), Measure.compProd_apply hs,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
      rfl
    calc klDiv M (ν ⊗ₘ K) = klDiv (QZ.map f) ν + klDiv M (QZ.map f ⊗ₘ K) := by
          rw [hdis]; exact klDiv_compProd_eq_add _ _ _ _
      _ ≤ klDiv (QZ.map f) ν + klDiv (QZ ⊗ₘ QK) (QZ ⊗ₘ K.comap f hf) := by
          gcongr
          rw [← href]
          exact klDiv_map_le _ _ hg
      _ = _ := by rw [klDiv_compProd_right]; rfl
  · change ∫⁻ z, klDiv (QK z) (PK z) ∂QZ ≤ klDiv _ _
    rw [klDiv_compProd_eq_add, klDiv_compProd_right]
    exact le_add_self
  · intro hP hK hac hint
    have hP' : ∫⁻ z, klDiv (QK z) (PK z) ∂QZ ≠ ∞ := hP.ne
    have hK' : ∫⁻ z, klDiv (QK z) (K.comap f hf z) ∂QZ ≠ ∞ := hK.ne
    have aP := ae_ac_of_lt_top hP'
    have aK := ae_ac_of_lt_top hK'
    have mP := aemeasurable_klDiv aP
    have mK := aemeasurable_klDiv aK
    have fP := ae_lt_top' mP hP'
    have fK := ae_lt_top' mK hK'
    change (∫⁻ z, klDiv (QK z) (K.comap f hf z) ∂QZ).toReal =
      (∫⁻ z, klDiv (QK z) (PK z) ∂QZ).toReal +
        ∫ z, ∫ u, llr (PK z) (K.comap f hf z) u ∂QK z ∂QZ
    have hin : Integrable (fun z => ∫ u, llr (PK z) (K.comap f hf z) u ∂QK z) QZ := by
      have h := hint
      rw [Measure.compProd] at h
      exact h.integral_compProd
    rw [← integral_toReal mK fK, ← integral_toReal mP fP,
      ← integral_add (integrable_toReal_of_lintegral_ne_top mP hP')
        hin]
    refine integral_congr_ae ?_
    filter_upwards [aP, aK, fP, hac,
      ((Measure.integrable_compProd_iff hint.aestronglyMeasurable).1 hint).1] with z h1 h2 h3 h4 h5
    rw [toReal_klDiv_of_measure_eq h2 (by simp), toReal_klDiv_of_measure_eq h1 (by simp)]
    have h4' : PK z ≪ K.comap f hf z := h4
    rw [integral_congr_ae (llr_split _ _ _ h1 h4')]
    exact integral_add (klDiv_ne_top_iff.1 h3.ne).2 h5

end CriticalFK.P395
