import CriticalFK.P61BoundaryCellMoments
import CriticalFK.P61Probability
import CriticalFK.P56Masses
import CriticalFK.P56BoundaryMasses

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

/-- The finite-cell estimate, with the bad part summed before Markov. -/
theorem F0_CellControl_from_inputs (hC3 : CriticalFK.S32.C3_Domination)
    (hD2 : CriticalFK.S32.D2_BadMass) (hE2 : CriticalFK.S32.E2_Derivative) :
    CriticalFK.S32.F0_CellControl := by
  have hreg := P56.A3_Regularity_of
  have hmass := P56.C0_Masses_of
  intro z r K t₀ hA b hb
  letI := diskLaw_probability z r
  obtain ⟨H, ε, _, hH⟩ := hC3 z r K t₀ hA b hb
  obtain ⟨C, hC, hD⟩ := hD2 z r K t₀ hA b hb
  refine ⟨max C 1, lt_of_lt_of_le hC (le_max_left _ _), H, ?_⟩
  intro n hn
  refine ⟨(hH n hn).2.1, (hH n hn).1, ?_⟩
  intro m f hf hfs d hd hdiam η hη
  have hn0 : 0 ≤ n := by linarith [hA.2.2.2.1]
  have hn' : t₀ ≤ n := by linarith [hA.2.2.2.1]
  have hf1 : ∀ j x, |f j x| ≤ 1 := by
    intro j x
    rw [abs_of_nonneg ((hf j).2 x)]
    exact (Finset.single_le_sum (fun i _ => (hf i).2 x) (Finset.mem_univ j)).trans (hfs x)
  have hF : NonnegTest K (∑ j, f j) := sum_nonnegTest hA.2.1.isClosed hf
  have hF1 : ∀ x, |(∑ j, f j) x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (hF.2 x)]
    simpa only [ContinuousMap.coe_sum, Finset.sum_apply] using hfs x
  have hdiag : 0 ≤ ∫ q in {q : ℝ × ℝ | ‖q.1 - q.2‖ ≤ d}, H n q ∂pairVolume K :=
    integral_nonneg ((hH n hn).1)
  apply finite_limit_tail
    (fun j => (hE2 z r hA.1 K hA.2.1 hA.2.2.1 (f j) (hf j)).2.2)
    (ceiling K t₀ b) hη
  filter_upwards [eventually_ge_atTop (2 * n)] with T hT
  have hTn : n ≤ T := by linarith
  have hT₀ : t₀ ≤ T := hn'.trans hTn
  have hm := (hmass z r K t₀ hA b hb).2 n hn' T hTn 0 ⟨le_rfl, gapMax_mem.1.le⟩
  have hbad j := hm.2 (f j) (hf j) (badDensity b t₀ n 0 T) (by simp)
  have hdi j := hm.2 (f j) (hf j)
    (fun h x => (criticalExponent * T - circle h x T) * exponential criticalExponent T h x) (by simp)
  have hyi j := hm.2 (f j) (hf j)
    (fun h x => exponential criticalExponent T h x * S32.weight 0 (max 0 (deficit b h x T))) (by simp)
  have hds j := (hD n hn T hT 0 ⟨le_rfl, gapMax_mem.1.le⟩ (f j) (hf j) 1 zero_le_one (hf1 j)).1
  have hcomp : ∀ᵐ h ∂S01.diskLaw z r, h ∈ ceiling K t₀ b →
      ∀ j, 2 * derivMass T (f j) h ≤
        mass (f j) (goodDensity b n 0 T) h + mass (f j) (badDensity b t₀ n 0 T) h := by
    filter_upwards [ae_all_iff.mpr (fun j => (hdi j).2.1),
      ae_all_iff.mpr (fun j => (hyi j).2.1), ae_all_iff.mpr hds] with h hdi hyi hds
    intro hh j
    exact (deriv_le_yMass (hf j) hb.le T h (hdi j) (hyi j)).trans_eq (hds j hh).1
  have hsum : (fun h => ∑ j, mass (f j) (badDensity b t₀ n 0 T) h) =ᵐ[S01.diskLaw z r]
      mass (∑ j, f j) (badDensity b t₀ n 0 T) := by
    filter_upwards [ae_all_iff.mpr (fun j => (hbad j).2.1)] with h hh
    exact (mass_sum f _ h hh).symm
  have hbadInt : Integrable (fun h => ∑ j, mass (f j) (badDensity b t₀ n 0 T) h)
      (S01.diskLaw z r) := integrable_finsetSum _ fun j _ => (hbad j).2.2
  have hbadBound : (∫ h, ∑ j, mass (f j) (badDensity b t₀ n 0 T) h ∂S01.diskLaw z r) ≤
      C * n ^ (-1 / 8 : ℝ) := by
    rw [integral_congr_ae hsum]
    simpa only [mul_one, ContinuousMap.coe_sum] using
      (hD n hn T hT 0 ⟨le_rfl, gapMax_mem.1.le⟩ (∑ j, f j) hF 1 zero_le_one hF1).2.2.1
  have hg := cell_moment_bound hreg hA hn hT (hH n hn).2.1 (hH n hn).1
    (fun x hx y hy hxy => by
      simpa only [S32.density, S32.Kernel.density] using
        (hH n hn).2.2.2.2 x hx y hy hxy (some 0) (some 0)
          (by intro δ hδ; cases Option.some.inj hδ; exact ⟨le_rfl, gapMax_mem.1.le⟩)
          (by intro δ hδ; cases Option.some.inj hδ; exact ⟨le_rfl, gapMax_mem.1.le⟩)
          T hT T hT) f hf hfs d hdiam
  have htail := finite_split_tail hη
    (ae_of_all _ fun h j => integral_nonneg fun x =>
      mul_nonneg ((hf j).2 x) (badDensity_zero_nonneg hT₀ h x))
    hcomp hg.1 hbadInt hg.2 hbadBound
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : 0 ≤ n ^ (-1 / 8 : ℝ) := Real.rpow_nonneg hn0 _
  calc
    _ ≤ max C 1 * (∫ q in {q : ℝ × ℝ | ‖q.1 - q.2‖ ≤ d}, H n q ∂pairVolume K) / η ^ 2 +
        max C 1 * n ^ (-1 / 8 : ℝ) / η := by
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ (sq_nonneg η)
        exact le_mul_of_one_le_left hdiag (le_max_right _ _)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) hη.le
    _ = _ := by ring

end CriticalFK.P61.Boundary
