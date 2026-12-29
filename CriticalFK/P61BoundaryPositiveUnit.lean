import CriticalFK.P61BoundaryInitialMean
import CriticalFK.P61BoundaryPositiveEstimates
import CriticalFK.P61L2Tail
import CriticalFK.P56BoundaryPreparation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma positive_unit_test (hA2 : S31.A2_BrownianSplitting) (hM : C0_Masses)
    (hB : S31.B1_Harmonic) (hC : C3_Domination) (hD : D2_BadMass) (hE : E5_WeightedJoint)
    {z : ℝ} {r : ℝ} (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K)
    (hKD : K ⊆ edgeInterval z r) {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    (hf1 : ∀ x, f x ≤ 1) (hnz : ∃ x, 0 < f x) :
    0 < S01.diskLaw z r {h | 0 < ∫ x, f x ∂diskChaos z r h} := by
  letI := diskLaw_probability z r
  let P := S01.diskLaw z r
  obtain ⟨a, hA⟩ := P56.Boundary.exists_admissible hr hK hKD
  obtain ⟨b, hb, hm⟩ := positive_initial_mean hA hf hnz
  let m := ∫ h, mass f (truncatedDensity b a 0 a) h ∂P
  change 0 < m at hm
  obtain ⟨C, hCpos, hDb⟩ := hD z r K a hA b hb
  have hdlim : Tendsto (fun n : ℝ => C * n ^ (-1/8:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).const_mul C
  obtain ⟨n, hn, hnsmall⟩ := ((eventually_ge_atTop (2*a+2)).and
    (hdlim.eventually (gt_mem_nhds (by positivity : 0 < m/4)))).exists
  obtain ⟨B, hB0, hBnd⟩ := good_square_bound hC hA hb hn hf hf1
  have han : a ≤ n := by linarith [hA.2.2.2.1]
  have hn0 : 0 ≤ n := by linarith [hA.2.2.2.1]
  by_contra hp
  have hz : P {h | 0 < ∫ x, f x ∂diskChaos z r h} = 0 := le_zero_iff.mp (le_of_not_gt hp)
  have hzero : (fun h => 2 * ∫ x, f x ∂diskChaos z r h) =ᵐ[P] (fun _ => 0) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with h hh
    have he : (∫ x, f x ∂diskChaos z r h) = 0 :=
      le_antisymm (le_of_not_gt hh) (integral_nonneg hf.2)
    simp only [he, mul_zero]
  have hpath : Tendsto (fun T : ℝ => (0,T)) atTop criticalFilter :=
    (tendsto_const_nhdsWithin (show (0:ℝ) ∈ Icc (0:ℝ) gapMax from ⟨le_rfl, gapMax_mem.1.le⟩)).prodMk tendsto_id
  have hconv0 : TendstoInMeasure P (fun T => yMass b 0 T f) atTop
      (fun h => 2 * ∫ x, f x ∂diskChaos z r h) := by
    have ht := (hE z r hr K hK hKD f hf b hb).comp hpath
    simpa only [Function.comp_def] using ht
  have hconv : TendstoInMeasure P (fun T => yMass b 0 T f) atTop (fun _ => 0) :=
    TendstoInMeasure.congr (f := fun T => yMass b 0 T f) (f' := fun T => yMass b 0 T f)
      (fun _ => EventuallyEq.rfl) hzero hconv0
  apply no_positive_mean_under_L2 (G := fun T => mass f (goodDensity b n 0 T)) hm hB0 hconv
  filter_upwards [eventually_ge_atTop (2*n)] with T hT
  have hnT : n ≤ T := by linarith
  have hfacts := good_mass_facts hM hA hb han hnT hf
  refine ⟨hfacts.1, (hBnd T hT).1, hfacts.2.1, hfacts.2.2, ?_, (hBnd T hT).2⟩
  have hmean := killed_mean_le_good_bad hA2 hM hB hA hb han hnT hf
  have hbad := (hDb n hn T hT 0 ⟨le_rfl, gapMax_mem.1.le⟩ f hf 1 zero_le_one
    (fun x => by simpa only [abs_of_nonneg (hf.2 x)] using hf1 x)).2.2.1
  simp only [mul_one] at hbad
  change m ≤ _ at hmean
  linarith

end CriticalFK.P61.Boundary
