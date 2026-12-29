import CriticalFK.P31BandGrid
import CriticalFK.P31PoissonFinite
import MoT.Pf.S27_F1c

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def shell (n : ℕ) : Set ℝ := Ioc (cutoff (n + 1)) (cutoff n)

lemma cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

lemma cutoff_le_one (n : ℕ) : cutoff n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma cutoff_antitone : Antitone cutoff := MoT.Pf.S27_F1.un_anti

/-- Compensation only below size one. This avoids the divergent first moment
of the unbounded tail at the index-one endpoint. -/
def halfTruncation (μ : Measure ℝ) (ν : Measure JumpSpace) (n : ℕ)
    (t : ℝ≥0) : ℝ :=
  (∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν).toReal -
    t * ∑ k ∈ Finset.range n, bandMean μ (shell k)

def halfLimit (μ : Measure ℝ) (ν : Measure JumpSpace) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n => halfTruncation μ ν n t

lemma measurable_halfTruncation (μ : Measure ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable fun ν => halfTruncation μ ν n t :=
  ((MoT.Pf.S27_F1.measurable_setLInt (measurableSet_Iic.prod measurableSet_Ioi)).ennreal_toReal).sub_const _

lemma measurable_halfLimit (μ : Measure ℝ) (t : ℝ≥0) :
    Measurable fun ν => halfLimit μ ν t :=
  (StronglyMeasurable.limUnder fun n =>
    (measurable_halfTruncation μ n t).stronglyMeasurable).measurable

lemma halfTruncation_sub (μ : Measure ℝ) {ν : Measure JumpSpace}
    (hfin : ∀ (n : ℕ) (t : ℝ≥0),
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤)
    (n : ℕ) (t : ℝ≥0) :
    halfTruncation μ ν (n + 1) t - halfTruncation μ ν n t =
      centeredBand μ (shell n) ν t := by
  have he := MoT.Pf.S27_F1.tail_split ν n (Iic t) measurableSet_Iic
  change (∫⁻ z in Iic t ×ˢ Ioi (cutoff (n + 1)), ENNReal.ofReal z.2 ∂ν) =
    bandMass ν (shell n) t +
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν at he
  have hb : bandMass ν (shell n) t ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin (n + 1) t) (by rw [he]; exact le_self_add)
  unfold halfTruncation
  rw [he, ENNReal.toReal_add hb (hfin n t), Finset.sum_range_succ]
  dsimp [centeredBand, bandMass, shell]
  ring

lemma shell_mass_finite {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (n : ℕ) :
    halfMeasure κ r (shell n) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := halfMeasure κ r (Ioi (cutoff (n + 1))))
  · rw [half_tail_mass hκ hr (cutoff_pos _)]
    exact ENNReal.ofReal_ne_top
  · exact measure_mono Ioc_subset_Ioi_self

lemma shell_first_finite {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (n : ℕ) :
    (∫⁻ x in shell n, ENNReal.ofReal x ∂halfMeasure κ r) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (shell_mass_finite hκ hr n)
  calc
    _ ≤ ∫⁻ x in shell n, (1 : ℝ≥0∞) ∂halfMeasure κ r := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      exact (ENNReal.ofReal_le_ofReal (hx.2.trans (cutoff_le_one n))).trans_eq
        ENNReal.ofReal_one
    _ = _ := setLIntegral_one _

lemma shell_second_bound {κ r : ℝ} (hκ : 0 ≤ κ) (hr : r < 2) (n : ℕ) :
    (∫⁻ x in shell n, ENNReal.ofReal x ^ 2 ∂halfMeasure κ r) ≤
      ENNReal.ofReal (κ * cutoff n ^ (2 - r) / (2 - r)) := by
  calc
    _ ≤ ∫⁻ x in Ioc 0 (cutoff n), ENNReal.ofReal x ^ 2 ∂halfMeasure κ r :=
      lintegral_mono' (Measure.restrict_mono
        (Ioc_subset_Ioc_left (cutoff_pos (n + 1)).le) le_rfl) le_rfl
    _ = ∫⁻ x in Ioc 0 (cutoff n), ENNReal.ofReal (x ^ (2 : ℝ)) ∂halfMeasure κ r := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [Real.rpow_two, ENNReal.ofReal_pow hx.1.le]
    _ = _ := half_head_power hκ (cutoff_pos n) hr

lemma shell_second_finite {κ r : ℝ} (hκ : 0 ≤ κ) (hr : r < 2) (n : ℕ) :
    (∫⁻ x in shell n, ENNReal.ofReal x ^ 2 ∂halfMeasure κ r) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (shell_second_bound hκ hr n)

lemma shell_variance_bound {κ r : ℝ} (hκ : 0 ≤ κ) (hr : r < 2) (n : ℕ) :
    bandVariance (halfMeasure κ r) (shell n) ≤ κ * cutoff n ^ (2 - r) / (2 - r) :=
  ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg hκ (Real.rpow_nonneg (cutoff_pos n).le _)) (sub_pos.mpr hr).le)
    (shell_second_bound hκ hr n)

lemma cadlag_halfTruncation (μ : Measure ℝ) {ν : Measure JumpSpace}
    (hfin : ∀ (n : ℕ) (t : ℝ≥0),
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤) (n : ℕ) :
    IsCadlag (halfTruncation μ ν n) := by
  have hh := MoT.Pf.S27_F1.cadlag_Sn (c := 0) (p := 1) hfin n
  have he : (fun t => MoT.Pf.S27_F1.Sn 0 1 ν n t) =
      (fun t => (∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν).toReal) := by
    funext t
    simp [MoT.Pf.S27_F1.Sn, MoT.Pf.S27_F1.mm, MoT.Pf.S27_F1.un, cutoff]
  rw [he] at hh
  have hc : Continuous fun t : ℝ≥0 =>
      (t : ℝ) * ∑ k ∈ Finset.range n, bandMean μ (shell k) := by fun_prop
  exact hh.sub hc.isCadlag

end CriticalFK.P31
