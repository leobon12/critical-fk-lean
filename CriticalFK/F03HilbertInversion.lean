import CriticalFK.F03RationalHilbert
import CriticalFK.F03PVAlgebra
import CriticalFK.F03Density

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- Lemma 3.3, including both the compatibility condition and the inversion formula.
The proof actually needs only continuity at the endpoints; their values are forced. -/
theorem hilbert_inversion {A B c : ℝ} {r : ℝ → ℝ}
    (hA : 0 < A) (hAB : A < B) (hr : ContinuousOn r (Icc A B))
    (hleft : r A = 0) (hright : r B = 0) (hPV : HilbertEquation A B c r) :
    moment A B 1 = c ∧ ∀ t ∈ Icc A B, r t = inversionDensity A B t := by
  have hc := inversionDensity_continuous hA hAB
  have hiR : IntervalIntegrable r volume A B := hr.intervalIntegrable_of_Icc hAB.le
  have hiD : IntervalIntegrable (inversionDensity A B) volume A B := hc.intervalIntegrable A B
  have hD := inversionDensity_hilbert hA hAB
  have hdiff : ∀ t ∈ Ioo A B,
      Tendsto (truncatedHilbert A B (fun x => r x - inversionDensity A B x) t)
        (𝓝[>] 0) (𝓝 ((c - moment A B 1) / 2)) := by
    intro t ht
    have h := hilbert_sub ht hiR hiD (hPV t ht) (hD t ht)
    have he : (c - sqrt t) / 2 - (moment A B 1 - sqrt t) / 2 =
        (c - moment A B 1) / 2 := by ring
    rwa [he] at h
  obtain ⟨hmean, heq⟩ := hilbert_constant_continuous hAB (hr.sub hc.continuousOn) hdiff
  refine ⟨by linarith, ?_⟩
  intro t ht
  exact sub_eq_zero.mp (heq t ht)

/-- The normalization equation follows from inversion and the independent-pair calculation. -/
theorem normalized_hilbert_identity {A B c : ℝ} {r : ℝ → ℝ}
    (hA : 0 < A) (hAB : A < B) (hr : ContinuousOn r (Icc A B))
    (hleft : r A = 0) (hright : r B = 0) (hPV : HilbertEquation A B c r)
    (hmass : densityMass A B r = 1) :
    c ^ 2 - A * B * moment A B (-1) ^ 2 = 8 := by
  obtain ⟨hmean, heq⟩ := hilbert_inversion hA hAB hr hleft hright hPV
  apply (explicit_normalization_iff hA hAB hmean).mp
  rw [← hmass]
  unfold densityMass
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hAB.le]
  intro t ht
  change inversionDensity A B t / (2 * sqrt t) = r t / (2 * sqrt t)
  rw [heq t ht]

end CriticalFK.F03
