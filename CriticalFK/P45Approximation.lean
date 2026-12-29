import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter Topology
namespace CriticalFK.P45

lemma tendsto_approximation {f g e : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {L v₀ : ℝ}
    (hg : Tendsto g atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hF : ∀ v ≥ v₀, Tendsto (F v) atTop (𝓝 (g v)))
    (herr : ∀ v ≥ v₀, ∀ᶠ T in atTop, |f T - F v T| ≤ e v + e T) :
    Tendsto f atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hge : ∀ᶠ v in atTop, |g v-L| < ε/3 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hg) (ε/3) (by positivity)
  have hee : ∀ᶠ v in atTop, |e v| < ε/6 := by
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp he) (ε/6) (by positivity)
  obtain ⟨v,hv,hgv,hev⟩ := ((eventually_ge_atTop v₀).and (hge.and hee)).exists
  have hFe : ∀ᶠ T in atTop, |F v T-g v| < ε/3 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hF v hv)) (ε/3) (by positivity)
  filter_upwards [herr v hv,hFe,hee] with T hT hFT heT
  rw [Real.dist_eq]
  have ht := abs_add_three (f T-F v T) (F v T-g v) (g v-L)
  have hid : f T-F v T + (F v T-g v) + (g v-L) = f T-L := by ring
  rw [hid] at ht
  linarith [le_abs_self (e v), le_abs_self (e T)]

end CriticalFK.P45
