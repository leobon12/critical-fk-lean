import CriticalFK.P62Extraction
import CriticalFK.S32TruthTests
import MoT.S03A9AE

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc

theorem diskLaw_probability (z : ℝ) (r : ℝ) :
    IsProbabilityMeasure (S01.diskLaw z r) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) locallyIntegrableOn_zero

theorem diskChaos_measurable (z : ℝ) (r : ℝ) : Measurable (diskChaos z r) := by
  unfold diskChaos
  split_ifs with h
  · exact h.choose_spec.1
  · exact measurable_const

theorem diskChaos_local (z : ℝ) (r : ℝ) :
    ∀ᵐ h ∂S01.diskLaw z r, S04.LocalFiniteOn (edgeInterval z r) (diskChaos z r h) := by
  unfold diskChaos
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact ae_of_all _ fun _ => ⟨by simp, by simp⟩

theorem diskChaos_eval_measurable (z : ℝ) (r : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) : Measurable (fun h => diskChaos z r h A) :=
  (Measure.measurable_coe hA).comp (diskChaos_measurable z r)

def TestIn (U : Set ℝ) (f : C(ℝ, ℝ)) : Prop := HasCompactSupport f ∧ tsupport f ⊆ U

def positive (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := f ⊔ 0
def negative (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := (-f) ⊔ 0

theorem positive_nonneg (f : C(ℝ, ℝ)) (x : ℝ) : 0 ≤ positive f x := le_max_right _ _
theorem negative_nonneg (f : C(ℝ, ℝ)) (x : ℝ) : 0 ≤ negative f x := le_max_right _ _

theorem positive_sub_negative (f : C(ℝ, ℝ)) (x : ℝ) :
    positive f x - negative f x = f x := by
  change max (f x) 0 - max (-f x) 0 = f x
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · have hn : f x ≤ 0 := le_of_not_ge h
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]; ring

theorem positive_tsupport (f : C(ℝ, ℝ)) : tsupport (positive f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change max (f x) 0 = 0
  rw [hx, max_self]

theorem negative_tsupport (f : C(ℝ, ℝ)) : tsupport (negative f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change max (-f x) 0 = 0
  rw [hx, neg_zero, max_self]

theorem positive_test {U : Set ℝ} {f : C(ℝ, ℝ)} (hf : TestIn U f) :
    TestIn U (positive f) :=
  ⟨hf.1.of_isClosed_subset (isClosed_tsupport _) (positive_tsupport f),
    (positive_tsupport f).trans hf.2⟩

theorem negative_test {U : Set ℝ} {f : C(ℝ, ℝ)} (hf : TestIn U f) :
    TestIn U (negative f) :=
  ⟨hf.1.of_isClosed_subset (isClosed_tsupport _) (negative_tsupport f),
    (negative_tsupport f).trans hf.2⟩

theorem integrable_test {U : Set ℝ} {μ : Measure ℝ} (hμ : S04.LocalFiniteOn U μ)
    {f : C(ℝ, ℝ)} (hf : TestIn U f) : Integrable f μ :=
  MoT.S03A2.integrable_cc f.continuous hf.1 (Subset.refl _) (hμ.2 _ hf.1 hf.2)

theorem integral_test_sub {U : Set ℝ} {μ : Measure ℝ} (hμ : S04.LocalFiniteOn U μ)
    {f : C(ℝ, ℝ)} (hf : TestIn U f) :
    (∫ x, f x ∂μ) = (∫ x, positive f x ∂μ) - ∫ x, negative f x ∂μ := by
  rw [← integral_sub (integrable_test hμ (positive_test hf))
    (integrable_test hμ (negative_test hf))]
  exact integral_congr_ae (ae_of_all _ fun x => (positive_sub_negative f x).symm)


def nearParameter (n : ℕ) : ℝ := S01.nearParameter n / criticalExponent

def normalizedChaos (α z r : ℝ) (h : Fld (S01.diskWindow z r)) : Measure ℝ :=
  (ENNReal.ofReal (2 * (criticalExponent - α)))⁻¹ • rawChaos α z r h

theorem nearParameter_mem (n : ℕ) : nearParameter n ∈ Ioo (0 : ℝ) criticalExponent := by
  have h := P62.nearParameter_mem n
  refine ⟨div_pos h.1 criticalExponent_pos, ?_⟩
  rw [nearParameter, div_lt_iff₀ criticalExponent_pos]
  simpa only [← sq, criticalExponent_sq] using h.2

theorem nearParameter_tendsto : Tendsto nearParameter atTop (𝓝[<] criticalExponent) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => (nearParameter_mem n).2⟩
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin P62.nearParameter_tendsto).div_const criticalExponent
  have he : 2 / criticalExponent = criticalExponent := by
    rw [div_eq_iff criticalExponent_pos.ne']
    nlinarith [criticalExponent_sq]
  change Tendsto (fun n => nearParameter n) atTop (𝓝 criticalExponent)
  simpa only [nearParameter, he] using ht

theorem rawChaos_local (α z r : ℝ) (h : Fld (S01.diskWindow z r)) :
    S04.LocalFiniteOn (edgeInterval z r) (rawChaos α z r h) := by
  unfold rawChaos edgeLen
  split_ifs with H
  · exact ⟨H.choose_spec.1, fun K hK hKU => H.choose_spec.2.1 K hK hKU⟩
  · exact ⟨by simp, by simp⟩

theorem normalized_local {α : ℝ} (hα : α < criticalExponent) (z r : ℝ)
    (h : Fld (S01.diskWindow z r)) :
    S04.LocalFiniteOn (edgeInterval z r) (normalizedChaos α z r h) := by
  have hc : (ENNReal.ofReal (2 * (criticalExponent - α)))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by linarith))
  have hq := rawChaos_local α z r h
  refine ⟨?_, fun K hK hKU => ?_⟩
  · simp [normalizedChaos, Measure.smul_apply, hq.1]
  · simpa only [normalizedChaos, Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hc (hq.2 K hK hKU)

theorem integral_normalized {α : ℝ} (hα : α < criticalExponent) (z r : ℝ)
    (h : Fld (S01.diskWindow z r)) (f : ℝ → ℝ) :
    (∫ x, f x ∂normalizedChaos α z r h) = (∫ x, f x ∂rawChaos α z r h) /
      (2 * (criticalExponent - α)) := by
  rw [normalizedChaos, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]
  ring

theorem disk_integral_aemeasurable {z r : ℝ} {f : C(ℝ, ℝ)}
    (hf : TestIn (edgeInterval z r) f) :
    AEMeasurable (fun h => ∫ x, f x ∂diskChaos z r h) (S01.diskLaw z r) := by
  have hp := (Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp
    (diskChaos_measurable z r)
  have hn := (Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp
    (diskChaos_measurable z r)
  apply (hp.ennreal_toReal.sub hn.ennreal_toReal).aemeasurable.congr
  filter_upwards [diskChaos_local z r] with h hh
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_test hh hf)).symm


end CriticalFK.P62.Boundary
