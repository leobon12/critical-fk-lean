import CriticalFK.P61BoundaryTests
import CriticalFK.P62Extraction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32 MoT MoT.Anc MoT.S03A2

def nearParameter (n : ℕ) : ℝ := S01.nearParameter n / criticalExponent

def normalizedChaos (α z r : ℝ) (h : Fld (S01.diskWindow z r)) : Measure ℝ :=
  (ENNReal.ofReal (2 * (criticalExponent - α)))⁻¹ • rawChaos α z r h

lemma nearParameter_mem (n : ℕ) : nearParameter n ∈ Ioo (0 : ℝ) criticalExponent := by
  have h := P62.nearParameter_mem n
  refine ⟨div_pos h.1 criticalExponent_pos, ?_⟩
  rw [nearParameter, div_lt_iff₀ criticalExponent_pos]
  simpa only [← sq, criticalExponent_sq] using h.2

lemma nearParameter_tendsto : Tendsto nearParameter atTop (𝓝[<] criticalExponent) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => (nearParameter_mem n).2⟩
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin P62.nearParameter_tendsto).div_const criticalExponent
  have he : 2 / criticalExponent = criticalExponent := by
    rw [div_eq_iff criticalExponent_pos.ne']
    nlinarith [criticalExponent_sq]
  change Tendsto (fun n => nearParameter n) atTop (𝓝 criticalExponent)
  simpa only [nearParameter, he] using ht

lemma rawChaos_local (α z r : ℝ) (h : Fld (S01.diskWindow z r)) :
    S04.LocalFiniteOn (edgeInterval z r) (rawChaos α z r h) := by
  unfold rawChaos edgeLen
  split_ifs with H
  · exact ⟨H.choose_spec.1, fun K hK hKU => H.choose_spec.2.1 K hK hKU⟩
  · exact ⟨by simp, by simp⟩

lemma normalized_local {α : ℝ} (hα : α < criticalExponent) (z r : ℝ)
    (h : Fld (S01.diskWindow z r)) :
    S04.LocalFiniteOn (edgeInterval z r) (normalizedChaos α z r h) := by
  have hc : (ENNReal.ofReal (2 * (criticalExponent - α)))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by linarith))
  have hq := rawChaos_local α z r h
  refine ⟨?_, fun K hK hKU => ?_⟩
  · simp [normalizedChaos, Measure.smul_apply, hq.1]
  · simpa only [normalizedChaos, Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hc (hq.2 K hK hKU)

lemma integral_normalized {α : ℝ} (hα : α < criticalExponent) (z r : ℝ)
    (h : Fld (S01.diskWindow z r)) (f : ℝ → ℝ) :
    (∫ x, f x ∂normalizedChaos α z r h) = (∫ x, f x ∂rawChaos α z r h) /
      (2 * (criticalExponent - α)) := by
  rw [normalizedChaos, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]
  ring

lemma disk_integral_aemeasurable {z r : ℝ} {f : C(ℝ, ℝ)}
    (hf : TestIn (edgeInterval z r) f) :
    AEMeasurable (fun h => ∫ x, f x ∂diskChaos z r h) (S01.diskLaw z r) := by
  have hp := (Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp
    (diskChaos_measurable z r)
  have hn := (Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp
    (diskChaos_measurable z r)
  apply (hp.ennreal_toReal.sub hn.ennreal_toReal).aemeasurable.congr
  filter_upwards [diskChaos_local z r] with h hh
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_test hh hf)).symm

lemma signed_near (hE : E4_NearCritical) {z r : ℝ} (hr : 0 < r)
    {f : C(ℝ, ℝ)} (hf : TestIn (edgeInterval z r) f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun α h => ∫ x, f x ∂normalizedChaos α z r h) (𝓝[<] criticalExponent)
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
  have hp := hE z r hr (tsupport f) hf.1 hf.2 (positive f)
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hn := hE z r hr (tsupport f) hf.1 hf.2 (negative f)
    ⟨negative_tsupport f, negative_nonneg f⟩
  have he : (fun h => (∫ x, positive f x ∂diskChaos z r h) -
      ∫ x, negative f x ∂diskChaos z r h) =ᵐ[S01.diskLaw z r]
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
    filter_upwards [diskChaos_local z r] with h hh
    exact (integral_test_sub hh hf).symm
  apply (P62.inMeasure_sub hp.2 hn.2).congr' _ he
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact ae_of_all _ fun h => by
    dsimp only
    rw [integral_normalized hα, integral_test_sub (rawChaos_local α z r h) hf]
    ring

lemma disk_edge_good (z r : ℝ) : ∀ᵐ h ∂S01.diskLaw z r, ∀ k,
    MoT.Sk03.EdgeGood (criticalExponent * nearParameter k) (edgeInterval z r)
      (S03F1.evenFld (halfBallW z r) h) := by
  apply ae_all_iff.mpr
  intro k
  have he : criticalExponent * nearParameter k = S01.nearParameter k := by
    unfold nearParameter
    field_simp [criticalExponent_pos.ne']
  rw [he]
  exact MoT.S03A9A.ae_edge (P62.nearParameter_mem k)
    (Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
      locallyIntegrableOn_zero)

end CriticalFK.P61.Boundary
