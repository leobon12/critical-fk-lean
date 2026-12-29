import CriticalFK.P31PowerIntegrals

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def bandMass (ν : Measure JumpSpace) (B : Set ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z in Iic t ×ˢ B, ENNReal.ofReal z.2 ∂ν

def bandMean (μ : Measure ℝ) (B : Set ℝ) : ℝ :=
  (∫⁻ x in B, ENNReal.ofReal x ∂μ).toReal

def bandVariance (μ : Measure ℝ) (B : Set ℝ) : ℝ :=
  (∫⁻ x in B, ENNReal.ofReal x ^ 2 ∂μ).toReal

def centeredBand (μ : Measure ℝ) (B : Set ℝ) (ν : Measure JumpSpace)
    (t : ℝ≥0) : ℝ := (bandMass ν B t).toReal - t * bandMean μ B

lemma product_power_integral (μ : Measure ℝ) [SigmaFinite μ]
    (I : Set ℝ≥0) (B : Set ℝ) (k : ℕ) :
    (∫⁻ z in I ×ˢ B, ENNReal.ofReal z.2 ^ k ∂MoT.Lev.leb.prod μ) =
      MoT.Lev.leb I * ∫⁻ x in B, ENNReal.ofReal x ^ k ∂μ := by
  rw [← Measure.prod_restrict,
    lintegral_prod _ (measurable_snd.ennreal_ofReal.pow_const k).aemeasurable]
  simp only
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Measure JumpSpace} {μ : Measure ℝ} [SigmaFinite μ]
  {B : Set ℝ}

lemma band_grid (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) (hB : MeasurableSet B) (hB0 : μ B ≠ ⊤)
    (hB1 : ∫⁻ x in B, ENNReal.ofReal x ∂μ ≠ ⊤)
    (hB2 : ∫⁻ x in B, ENNReal.ofReal x ^ 2 ∂μ ≠ ⊤)
    (h : ℝ≥0) (K : ℕ) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ k ≤ K, a ≤ |∑ j ∈ Finset.range k,
      ((∫⁻ z in Ioc ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) ×ˢ B,
          ENNReal.ofReal z.2 ∂N ω).toReal - h * bandMean μ B)|} ≤
      ENNReal.ofReal (K * (h * bandVariance μ B) / a ^ 2) := by
  have := MoT.POIA.isProbabilityMeasure hN
  let I : ℕ → Set ℝ≥0 := fun j => Ioc ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h)
  let A : ℕ → Set JumpSpace := fun j => I j ×ˢ B
  have hIm : ∀ j, MeasurableSet (I j) := fun _ => measurableSet_Ioc
  have hAm : ∀ j, MeasurableSet (A j) := fun j => (hIm j).prod hB
  have hI : ∀ j, MoT.Lev.leb (I j) = (h : ℝ≥0∞) := by
    intro j
    rw [MoT.Pf.S27_F1.leb_Ioc]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_left]
  have hmono : Monotone fun j : ℕ => (j : ℝ≥0) * h :=
    fun _ _ hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Disjoint.set_prod_left (hmono.pairwise_disjoint_on_Ioc_succ hij) _ _
  have hfin : ∀ j, (MoT.Lev.leb.prod μ) (A j) ≠ ⊤ := by
    intro j
    rw [Measure.prod_prod, hI]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hB0
  have hfirst : ∀ j, (∫⁻ z in A j, ENNReal.ofReal z.2 ∂MoT.Lev.leb.prod μ) =
      (h : ℝ≥0∞) * ∫⁻ x in B, ENNReal.ofReal x ∂μ := by
    intro j
    simpa only [pow_one, hI] using product_power_integral μ (I j) B 1
  have hsecond : ∀ j, (∫⁻ z in A j, ENNReal.ofReal z.2 ^ 2 ∂MoT.Lev.leb.prod μ) =
      (h : ℝ≥0∞) * ∫⁻ x in B, ENNReal.ofReal x ^ 2 ∂μ := by
    intro j
    rw [product_power_integral, hI]
  let Y : ℕ → Ω → ℝ := fun j ω =>
    (∫⁻ z in A j, ENNReal.ofReal z.2 ∂N ω).toReal - h * bandMean μ B
  have hc : ∀ j, Measurable (Y j) ∧ MemLp (Y j) 2 P ∧
      (∫ ω, Y j ω ∂P) = 0 ∧
      (∫ ω, (Y j ω) ^ 2 ∂P) = h * bandVariance μ B := by
    intro j
    have he := MoT.Pf.S27_F1.centred hN hm (hAm j) (hfin j)
      measurable_snd.ennreal_ofReal
      (by rw [hfirst]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hB1)
      (by rw [hsecond]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hB2)
    simp only [hfirst, hsecond, ENNReal.toReal_mul, ENNReal.coe_toReal] at he
    exact he
  have hi : iIndepFun Y P := by
    have he := MoT.POIA.iIndepFun_restrict hN hm.aemeasurable hAm hd
    exact he.comp (fun _ ν => (∫⁻ z, ENNReal.ofReal z.2 ∂ν).toReal - h * bandMean μ B)
      (fun _ => ((Measure.measurable_lintegral measurable_snd.ennreal_ofReal).ennreal_toReal).sub_const _)
  convert MoT.Pf.S27_F1.kolmogorov (fun j => (hc j).1) hi
    (fun j => (hc j).2.1) (fun j => (hc j).2.2.1) ha K using 1
  simp only [(hc _).2.2.2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end
end CriticalFK.P31
