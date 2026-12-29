import CriticalFK.S04Statements1
import CriticalFK.F12ShapeArea
import MoT.S06P9A
import MoT.S06O2X
import MoT.S13R1H
import MoT.S08JH
import MoT.GEN
import MoT.S24N9BC

/-! P90, the bridge between the half-plane disks of the library and the strip fields of Section 4:
the maximum-centered field on the strip is the exponential chart of the maximum-zero half-plane field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P90

open CriticalFK.S04

theorem sub_mem {γ : ℝ} (h : Subcritical γ) : γ ∈ Ioo (0 : ℝ) 2 :=
  ⟨(Real.sqrt_nonneg _).trans_lt h.1, h.2⟩

theorem gap_pos {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 < gap γ := sub_pos.2 hγ.2

theorem wedge_drift {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : wedgeDrift γ 2 = drift γ := by
  have := hγ.1.ne'
  unfold wedgeDrift drift Q QuantumZipper.Qc
  field_simp
  ring

theorem weight_lower {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]

theorem drift_pos {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 < drift γ := by
  rw [← wedge_drift hγ]
  exact div_pos (sub_pos.2 (weight_lower hγ)) hγ.1

theorem exponent_pos {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 < exponent γ :=
  div_pos (mul_pos two_pos (drift_pos hγ)) hγ.1

theorem exponent_lt {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : exponent γ < 4 / γ ^ 2 := by
  have := hγ.1.ne'
  have e : exponent γ = 4 / γ ^ 2 - 1 := by
    unfold exponent drift Q QuantumZipper.Qc
    field_simp
    ring
  linarith

/-! ## The field on the strip -/

theorem locInt_hat (a : ℝ) (b : TwoSided) (S : Set ℂ) :
    LocallyIntegrableOn (fun z : ℂ => hat 2 a b z.re) S := by
  have hc : Continuous fun z : ℂ => condPos 2 a b.2.2 z.re.toNNReal + condPos 2 a b.2.1 (-z.re).toNNReal :=
    ((continuous_condPos 2 a b.2.2).comp (continuous_real_toNNReal.comp Complex.continuous_re)).add
      ((continuous_condPos 2 a b.2.1).comp (continuous_real_toNNReal.comp Complex.continuous_re.neg))
  have hm : Measurable fun z : ℂ => hat 2 a b z.re :=
    (measurable_hat 2 a).comp (measurable_const.prodMk Complex.measurable_re)
  refine (hc.locallyIntegrable.mono hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)).locallyIntegrableOn S
  have h1 := condPos_nonneg 2 a b.2.2 z.re.toNNReal
  have h2 := condPos_nonneg 2 a b.2.1 (-z.re).toNNReal
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg h1 h2)]
  unfold hat
  split_ifs
  · rw [abs_neg, abs_of_nonneg h1]; linarith
  · rw [abs_neg, abs_of_nonneg h2]; linarith

/-- Measurable at every sample, not only almost everywhere. -/
theorem measurable_stripShape (γ : ℝ) : Measurable (stripShape γ) := by
  refine S03S2.meas_add ((S03F1.measurable_comp S06O2.conf_exp).comp measurable_snd) ?_
  exact S03S2.meas_reg (u := fun (ω : StripNoise) z => hat 2 (drift γ) ω.1 z.re)
    ((measurable_hat 2 _).comp (measurable_fst.fst.prodMk (Complex.measurable_re.comp measurable_snd)))
    fun ω => locInt_hat _ _ _

/-- The half-plane field with maximum zero. -/
def bead (γ : ℝ) (ω : StripNoise) : HField := beadOf γ (wedgeDrift γ 2) 2 (ω, 0)

theorem aem_bead (γ : ℝ) : AEMeasurable (bead γ) stripNoiseLaw := S04C3.aem_zero latH γ zero_le_two _

theorem map_bead (γ : ℝ) : stripNoiseLaw.map (bead γ) = maxZero γ (wedgeDrift γ 2) := rfl

theorem strip_bead {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ ω ∂stripNoiseLaw, toStrip γ (bead γ ω) = stripShape γ ω := by
  filter_upwards [SRO3.ae_good_sample latH] with ω hω
  have hg := (SRO3.GoodPath.add_const (SRO3.hat_good zero_le_two (wedgeDrift γ 2) hω) 0).1
  have h := S06O2.chg_radField hg γ ω.2
  refine h.trans ?_
  unfold stripShape
  simp only [zero_add, wedge_drift hγ]

/-! ## Boundary length -/

theorem measurable_stripBoundary : Measurable stripBoundary := by
  unfold stripBoundary
  refine Measurable.add (Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_id.abs)) ?_
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem qLen_univ (γ : ℝ) (h : HField) : qLen γ h univ = bankTotal γ h .left + bankTotal γ h .right := by
  rw [bankTotal_eq, bankTotal_eq, S13R1.qLen_diff, univ_inter]
  have e : ({0}ᶜ : Set ℝ) = Side.left.ray ∪ Side.right.ray := by
    ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, Side.ray, mem_ofPred_eq, Side.sign]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne hx with h | h
      · left; linarith
      · right; linarith
    · rintro (h | h) rfl <;> simp at h
  rw [e, measure_union _ (S04C3.meas_ray _)]
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  simp only [Side.ray, mem_ofPred_eq, Side.sign] at h1 h2
  linarith

theorem boundary_total (γ : ℝ) (h : HField) :
    stripBoundaryBelow γ (toStrip γ h) univ =
      (ENNReal.ofReal (gap γ))⁻¹ * (bankTotal γ h .left + bankTotal γ h .right) := by
  rw [stripBoundaryBelow, stripRawBoundary, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_stripBoundary MeasurableSet.univ, preimage_univ]
  rw [show chg γ hWin Complex.log (toStrip γ h) = h from S06P9.ofStrip_toStrip γ h, qLen_univ]

theorem measurable_total (γ : ℝ) : Measurable fun h : StripField => stripBoundaryBelow γ h univ := by
  have e : (fun h : StripField => stripBoundaryBelow γ h univ) =
      fun h => (ENNReal.ofReal (gap γ))⁻¹ * qLen γ (chg γ hWin Complex.log h) univ := by
    funext h
    rw [stripBoundaryBelow, stripRawBoundary, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_stripBoundary MeasurableSet.univ, preimage_univ]
  rw [e]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp
    ((S04C3.meas_qLen γ).comp (measurable_chg γ S06P9.conf_log))).const_mul _

theorem measurable_perimeter (γ : ℝ) : Measurable (initialPerimeter γ) :=
  (measurable_total γ).comp (measurable_stripShape γ)

theorem total_perimeter {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {h : HField} (hp : 0 < perimeter γ h) :
    stripBoundaryBelow γ (toStrip γ h) univ = ENNReal.ofReal (perimeter γ h / gap γ) := by
  have hf : bankTotal γ h .left + bankTotal γ h .right ≠ ⊤ := fun e => by
    rw [perimeter, e] at hp
    simp at hp
  rw [boundary_total, ENNReal.ofReal_div_of_pos (gap_pos hγ), perimeter, ENNReal.ofReal_toReal hf,
    div_eq_mul_inv, mul_comm]

theorem perimeter_bead {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw,
    0 < perimeter γ (bead γ ω) ∧ initialPerimeter γ ω = ENNReal.ofReal (perimeter γ (bead γ ω) / gap γ) := by
  have h : ∀ᵐ h ∂stripNoiseLaw.map (bead γ), 0 < perimeter γ h :=
    S04C3.perim_pos hγ (by rw [wedge_drift hγ]; exact drift_pos hγ)
  filter_upwards [ae_of_ae_map (aem_bead γ) h, strip_bead hγ] with ω h1 h2
  exact ⟨h1, by rw [initialPerimeter, ← h2, total_perimeter hγ h1]⟩

end CriticalFK.P90
