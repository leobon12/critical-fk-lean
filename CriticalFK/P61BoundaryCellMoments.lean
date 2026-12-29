import CriticalFK.P61BoundaryMasses
import CriticalFK.P61Moments

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma pairVolume_ae_mem {K : Set ℝ} (hK : MeasurableSet K) :
    ∀ᵐ q ∂pairVolume K, q.1 ∈ K ∧ q.2 ∈ K := by
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK))

lemma pairVolume_ae_ne (K : Set ℝ) : ∀ᵐ q ∂pairVolume K, q.1 ≠ q.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
  exact ae_of_all _ fun x => ((volume.restrict K).ae_ne x).mono fun y hy => hy.symm

lemma cell_moment_bound (hreg : S31.A3_Regularity)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b n T : ℝ}
    (hA : Admissible z r K t₀) (hn : 2 * t₀ + 2 ≤ n) (hT : 2 * n ≤ T)
    {H : ℝ × ℝ → ℝ} (hHi : Integrable H (pairVolume K)) (hH0 : ∀ q, 0 ≤ H q)
    (hpair : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∫ h, goodDensity b n 0 T h x * goodDensity b n 0 T h y ∂S01.diskLaw z r) ≤ H (x, y))
    {m : ℕ} (f : Fin m → C(ℝ, ℝ)) (hf : ∀ j, NonnegTest K (f j))
    (hfs : ∀ x, ∑ j, f j x ≤ 1) (d : ℝ)
    (hdiam : ∀ j, ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j), ‖x - y‖ ≤ d) :
    Integrable (fun h => ∑ j, (mass (f j) (goodDensity b n 0 T) h) ^ 2) (S01.diskLaw z r) ∧
    (∫ h, ∑ j, (mass (f j) (goodDensity b n 0 T) h) ^ 2 ∂S01.diskLaw z r) ≤
      ∫ q in {q : ℝ × ℝ | ‖q.1 - q.2‖ ≤ d}, H q ∂pairVolume K := by
  letI := diskLaw_probability z r
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hA.2.1.measure_lt_top⟩
  have hn0 : 0 ≤ n := by linarith [hA.2.2.2.1]
  obtain ⟨N, hNm, hNe, hNb⟩ := exists_good_version hreg hA
    (by linarith [hA.2.2.2.1]) (by linarith)
      (b := b) (n := n) (T := T)
  have hp : ∀ᵐ q ∂pairVolume K, (∫ h, N h q.1 * N h q.2 ∂S01.diskLaw z r) ≤ H q := by
    filter_upwards [pairVolume_ae_mem hA.2.1.measurableSet, pairVolume_ae_ne K] with q hq hne
    have he : (fun h => N h q.1 * N h q.2) =ᵐ[S01.diskLaw z r]
        (fun h => goodDensity b n 0 T h q.1 * goodDensity b n 0 T h q.2) :=
      hNe.mono fun h hh => by
        dsimp only
        rw [hh q.1 hq.1, hh q.2 hq.2]
    rw [integral_congr_ae he]
    exact hpair q.1 hq.1 q.2 hq.2 hne
  have hm := square_sum_kernel_bound hNm (fun j => (f j).continuous.measurable)
    (fun j x => (hf j).2 x) hfs (by positivity) hNb hHi hH0 hp
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
    (f := fun j x => f j x)
    (D := {q : ℝ × ℝ | ‖q.1 - q.2‖ ≤ d})
    (fun j q hq => by
      by_contra hnz
      have hmul := mul_ne_zero_iff.mp hnz
      exact hq (hdiam j q.1 (subset_closure hmul.1) q.2 (subset_closure hmul.2)))
      (P := S01.diskLaw z r) (ν := volume.restrict K)
  have he : (fun h => ∑ j, (∫ x in K, f j x * N h x) ^ 2) =ᵐ[S01.diskLaw z r]
      (fun h => ∑ j, (mass (f j) (goodDensity b n 0 T) h) ^ 2) := by
    filter_upwards [hNe] with h hh
    apply Finset.sum_congr rfl
    intro j _
    rw [mass_eq_of_version hA.2.1.measurableSet (hf j) hh]
  exact ⟨hm.1.congr he, (integral_congr_ae he).symm ▸ hm.2⟩

end CriticalFK.P61.Boundary
