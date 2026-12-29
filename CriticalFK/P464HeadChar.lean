import CriticalFK.P464HeadLaw
import CriticalFK.P25JoKer
import IGBlueprint.Lib.N15_2Fill

/-! P464, `Q13_grid`, 7: **the characters of the field given the line up to the capacity `T`** (`head_char`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib IGBlueprint.Lib.N4_5L InteractingSLE.WangWu
open IGBlueprint.Lib.N4_7
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N4_5ZR (ob ψt tsupport_ψt)
open IGBlueprint.Lib.N7_3Fin (Facts)

variable {w : Word} {T : ℝ≥0}

theorem head_sub {c : Curve} (h : Whole w c) (T : ℝ≥0) : H ∩ (sg w T c).finiteTrace ⊆ H ∩ c.finiteTrace := by
  rintro z ⟨hz, ht⟩
  refine ⟨hz, ?_⟩
  by_contra hn
  have h1 : z ∉ (offTr (sg w T c) : Set ℂ) := fun h => h.2 ht
  rw [off_sg h] at h1
  have h2 : z ∈ (N78_Kmv.stageOf w c).track T := by
    by_contra h3
    exact h1 ⟨hz, fun h4 => h3 (by simpa using h4.2)⟩
  obtain ⟨t, -, ht⟩ := h2
  have := N15_2Fill.mem_trace_of_eta h.facts.gen ht
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.facts.gen), h.path] at this
  exact hn this

theorem mc_li (d : Curve) (W : TopologicalSpace.Opens ℂ) : LocallyIntegrableOn (mc w d) W := by
  have h : LocallyIntegrable (mc w d) volume := by
    refine (locallyIntegrable_const (bw w)).mono (meas_mc.comp (measurable_id.prodMk measurable_const : Measurable fun z : ℂ => (z, d))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (bw_nn w)]
    exact mc_le w d z
  exact h.locallyIntegrableOn _

/-- **The characters of the field given the head.** -/
theorem head_char (hl : w.legal) [IsFiniteMeasure (hdLaw w T)] (h0 : 0 < T) : ∀ᵐ c ∂chordal 4 w, ∀ Φ : HTest,
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(hdLaw w T).condKernel (sg w T c) = gCF (offTr (sg w T c)) (mc w (sg w T c)) Φ := by
  have hw := N5_2.ready_of_legal hl
  have hPa := N4_5K.isProb_paired four hw
  have hρ : IsProbabilityMeasure (hdLaw w T) := hd_prob hl
  have hdis := (hdLaw w T).disintegrate (hdLaw w T).condKernel
  obtain ⟨S, hS, hS1, hS2⟩ := N5_3Fin.exists_sobolev_set four hl (show (0 : ℝ) < 1 / 8 by norm_num)
  have hsob : ∀ᵐ d ∂(hdLaw w T).fst, ∀ᵐ u ∂(hdLaw w T).condKernel d, u ∈ S := by
    have h : ∀ᵐ x ∂hdLaw w T, x.2 ∈ S := by
      unfold hdLaw
      rw [ae_map_iff meas_hd.aemeasurable (measurable_snd hS)]
      exact N5_3Fin.field_ae four.1 hw.1 hS2
    rw [← hdis] at h
    exact Measure.ae_ae_of_ae_compProd h
  have hone : ∀ᵐ d ∂(hdLaw w T).fst, ∀ s j, tsupport (ψt s j : ℂ → ℝ) ⊆ offTr d →
      ∫ u, cis (u (ψt s j)) ∂(hdLaw w T).condKernel d = gCF (offTr d) (mc w d) (ψt s j) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun j => head_one hl h0 (ψt s j)
  have e : (hdLaw w T).fst = (chordal 4 w).map (sg w T) := hd_fst hl
  rw [e] at hsob hone
  filter_upwards [ae_of_ae_map (meas_sg T).aemeasurable hsob, ae_of_ae_map (meas_sg T).aemeasurable hone, ae_whole hl] with c h1 h2 h3 Φ
  set d := sg w T c
  refine P25.thru (K := d.finiteTrace) (C := bw w) rfl (show (0 : ℝ) < 1 / 8 by norm_num) (by norm_num) ?_
    (meas_mc.comp (measurable_id.prodMk measurable_const : Measurable fun z : ℂ => (z, d))) (fun z _ => mc_le w d z)
    (h1.mono hS1) (fun Ψ hΨ => ?_) Φ
  · exact ((dimH_mono (head_sub h3 T)).trans h3.dim).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  · refine N5_3Fin.char_all (offTr_sub d) le_rfl (mc_li d _) (fun s j hs => ?_) Ψ hΨ
    rw [← h2 s j ((tsupport_ψt s j).trans hs)]
    simp only [cis, mul_comm]

end CriticalFK.P464
