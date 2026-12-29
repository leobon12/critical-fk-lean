import CriticalFK.P31CutoffConvergence
import MoT.S04C0

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma levy_positive_tail {c δ : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool) (hδ : 0 < δ) :
    levyMeasure c r skew (Ioi δ) =
      ENNReal.ofReal (c * positiveWeight skew r / r * δ ^ (-(r : ℝ))) := by
  have he : levyMeasure c r skew (Ioi δ) = halfMeasure (c * positiveWeight skew r) r (Ioi δ) := by
    rw [← levyMeasure_restrict_positive, Measure.restrict_eq_self _ (Ioi_subset_Ioi hδ.le)]
  rw [he, half_tail_mass (mul_nonneg hc (positiveWeight_pos skew r).le)
    (lt_of_lt_of_le zero_lt_one r.property.1) hδ]
  congr 1
  ring

lemma count_Iic_eq_Ioc {ν : Measure JumpSpace} (hz : ν ({0} ×ˢ univ) = 0)
    (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    ν (Iic t ×ˢ B) = ν (Ioc 0 t ×ˢ B) := by
  simpa only [setLIntegral_one] using integral_Iic_eq_Ioc hz hB (fun _ => 1) t

theorem count_clock_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun (δ : ℝ) t => (r : ℝ) * δ ^ (r : ℝ) /
        (c * positiveWeight skew r) * positiveCount (N ω) δ t)
        (fun t => (t : ℝ)) (𝓝[>] 0) (Iic T) := by
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hw : 0 < c * positiveWeight skew r := mul_pos hc (positiveWeight_pos skew r)
  have hs := MoT.S04C0.strongLaw_sets (ν := levyMeasure c r skew)
    (K := c * positiveWeight skew r / r) (β := (r : ℝ)) (A := fun δ => Ioi δ)
    hN (div_pos hw hr) hr (fun _ _ => measurableSet_Ioi)
    (fun _ _ _ h => Ioi_subset_Ioi h) (fun δ hδ => levy_positive_tail hc.le r skew hδ)
  have hz : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0 := by
    apply poisson_zero_on hN hm ((measurableSet_singleton _).prod .univ)
    rw [intensity, Measure.prod_prod, MoT.Pf.S27_F1.leb_singleton_zero, zero_mul]
  filter_upwards [hs, hz] with ω hs hz T
  apply (hs.2 T).congr
  exact Eventually.of_forall fun δ t _ => by
    dsimp only
    rw [count_Iic_eq_Ioc hz _ measurableSet_Ioi]
    unfold positiveCount
    simp only [inv_div]
    ring

theorem count_clock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n => (r : ℝ) * cutoff n ^ (r : ℝ) /
        (c * positiveWeight skew r) * positiveCount (N ω) (cutoff n) t)
        atTop (𝓝 (t : ℝ)) := by
  have hcut : Tendsto cutoff atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨cutoff_tendsto, Eventually.of_forall cutoff_pos⟩
  filter_upwards [count_clock_uniform hc r skew hN hm] with ω h t
  exact ((h t).tendsto_at (by simp only [mem_Iic]; exact le_rfl)).comp hcut

end CriticalFK.P31
