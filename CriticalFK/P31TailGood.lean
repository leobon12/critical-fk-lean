import CriticalFK.P31JumpBands
import CriticalFK.P31PoissonFinite
import CriticalFK.P31CompoundPaths

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma cutoff_tendsto : Tendsto cutoff atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def TailGood (ν : Measure JumpSpace) : Prop := ∀ δ : ℝ, 0 < δ → ∀ t : ℝ≥0,
  (∫⁻ z in Ioc 0 t ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂ν) ≠ ⊤ ∧
    (∫⁻ z in Ioc 0 t ×ˢ Iio (-δ), ENNReal.ofReal (-z.2) ∂ν) ≠ ⊤

lemma tail_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) : ∀ᵐ ω ∂P, TailGood (N ω) := by
  let A : ℕ → ℕ → Set JumpSpace := fun n k =>
    Ioc 0 (k : ℝ≥0) ×ˢ {x : ℝ | cutoff n < |x|}
  have hAm : ∀ n k, MeasurableSet (A n k) := fun n k =>
    measurableSet_Ioc.prod (measurableSet_lt measurable_const measurable_abs)
  have hfin : ∀ n k, intensity c r skew (A n k) ≠ ⊤ := by
    intro n k
    rw [intensity, Measure.prod_prod, MoT.Pf.S27_F1.leb_Ioc,
      levy_tail_mass hc r skew (show 0 < cutoff n by unfold cutoff; positivity)]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have h : ∀ᵐ ω ∂P, ∀ n k,
      (∫⁻ z in A n k, ENNReal.ofReal z.2 ∂N ω) ≠ ⊤ ∧
        (∫⁻ z in A n k, ENNReal.ofReal (-z.2) ∂N ω) ≠ ⊤ := by
    simp only [ae_all_iff]
    intro n k
    exact (poisson_finite_sum hN (hAm n k) (hfin n k) measurable_snd.ennreal_ofReal
      (fun _ => ENNReal.ofReal_ne_top)).and
      (poisson_finite_sum hN (hAm n k) (hfin n k) measurable_snd.neg.ennreal_ofReal
        (fun _ => ENNReal.ofReal_ne_top))
  filter_upwards [h] with ω hω δ hδ t
  obtain ⟨n, hn⟩ := (cutoff_tendsto.eventually (eventually_lt_nhds hδ)).exists
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have hp : Ioc 0 t ×ˢ Ioi δ ⊆ A n k := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨⟨hs.1, hs.2.trans hk⟩, (hn.trans hx).trans_le (le_abs_self x)⟩
  have hn' : Ioc 0 t ×ˢ Iio (-δ) ⊆ A n k := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨⟨hs.1, hs.2.trans hk⟩, ?_⟩
    change x < -δ at hx
    have hx' : δ < -x := by linarith
    exact (hn.trans hx').trans_le (neg_le_abs x)
  exact ⟨ne_top_of_le_ne_top (hω n k).1
      (lintegral_mono' (Measure.restrict_mono hp le_rfl) le_rfl),
    ne_top_of_le_ne_top (hω n k).2
      (lintegral_mono' (Measure.restrict_mono hn' le_rfl) le_rfl)⟩

lemma cadlag_cutoffSum {ν : Measure JumpSpace} (hgood : TailGood ν) {δ : ℝ}
    (hδ : 0 < δ) : IsCadlag (cutoffSum ν δ) := by
  have hp : ∀ t : ℝ≥0,
      (∫⁻ z in Ioc 0 t ×ˢ univ, (Ioi δ).indicator ENNReal.ofReal z.2 ∂ν) ≠ ⊤ := by
    intro t
    have he : (∫⁻ z in Ioc 0 t ×ˢ univ, (Ioi δ).indicator ENNReal.ofReal z.2 ∂ν) =
        ∫⁻ z in Ioc 0 t ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂ν := by
      rw [← lintegral_indicator (measurableSet_Ioc.prod .univ),
        ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]
      apply lintegral_congr
      intro z
      by_cases ht : z.1 ∈ Ioc 0 t <;> by_cases hx : z.2 ∈ Ioi δ <;> simp [ht, hx]
    rw [he]
    exact (hgood δ hδ t).1
  have hn : ∀ t : ℝ≥0,
      (∫⁻ z in Ioc 0 t ×ˢ univ, (Iio (-δ)).indicator (fun x => ENNReal.ofReal (-x)) z.2 ∂ν) ≠ ⊤ := by
    intro t
    have he : (∫⁻ z in Ioc 0 t ×ˢ univ, (Iio (-δ)).indicator (fun x => ENNReal.ofReal (-x)) z.2 ∂ν) =
        ∫⁻ z in Ioc 0 t ×ˢ Iio (-δ), ENNReal.ofReal (-z.2) ∂ν := by
      rw [← lintegral_indicator (measurableSet_Ioc.prod .univ),
        ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Iio)]
      apply lintegral_congr
      intro z
      by_cases ht : z.1 ∈ Ioc 0 t <;> by_cases hx : z.2 ∈ Iio (-δ) <;> simp [ht, hx]
    rw [he]
    exact (hgood δ hδ t).2
  have hc := (cadlag_weighted_window (ν := ν) hp).sub (cadlag_weighted_window (ν := ν) hn)
  have he : (fun t =>
      (∫⁻ z in Ioc 0 t ×ˢ univ, (Ioi δ).indicator ENNReal.ofReal z.2 ∂ν).toReal -
      (∫⁻ z in Ioc 0 t ×ˢ univ, (Iio (-δ)).indicator (fun x => ENNReal.ofReal (-x)) z.2 ∂ν).toReal) =
      cutoffSum ν δ := by
    funext t
    unfold cutoffSum
    congr 2 <;>
      rw [← lintegral_indicator (measurableSet_Ioc.prod .univ)]
    · rw [← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]
      apply lintegral_congr
      intro z
      by_cases ht : z.1 ∈ Ioc 0 t <;> by_cases hx : z.2 ∈ Ioi δ <;> simp [ht, hx]
    · rw [← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Iio)]
      apply lintegral_congr
      intro z
      by_cases ht : z.1 ∈ Ioc 0 t <;> by_cases hx : z.2 ∈ Iio (-δ) <;> simp [ht, hx]
  exact he ▸ hc

end CriticalFK.P31
