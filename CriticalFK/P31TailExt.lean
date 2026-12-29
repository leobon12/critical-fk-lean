import CriticalFK.P31TailGood
import CriticalFK.P31HalfSums
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma measure_ext_positive_tails {μ ν : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (hfin : ∀ δ : ℝ, 0 < δ → μ (Ioi δ) ≠ ⊤)
    (he : ∀ δ : ℝ, 0 < δ → μ (Ioi δ) = ν (Ioi δ)) : μ = ν := by
  have hres : ∀ n : ℕ, μ.restrict (Ioi (cutoff n)) = ν.restrict (Ioi (cutoff n)) := by
    intro n
    let A := Ioi (cutoff n)
    have hfμ : IsFiniteMeasure (μ.restrict A) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (hfin _ (cutoff_pos n)).lt_top⟩
    have hfν : IsFiniteMeasure (ν.restrict A) := ⟨by
      rw [Measure.restrict_apply_univ, ← he _ (cutoff_pos n)]
      exact (hfin _ (cutoff_pos n)).lt_top⟩
    apply Measure.ext_of_Iic
    intro x
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      he _ (cutoff_pos n), Measure.restrict_apply measurableSet_Ioi,
      Measure.restrict_apply measurableSet_Ioi]
    congr 1
    change μ (Ioi x ∩ Ioi (cutoff n)) = ν (Ioi x ∩ Ioi (cutoff n))
    rw [Ioi_inter_Ioi]
    exact he _ ((cutoff_pos n).trans_le (le_max_right _ _))
  have hU : (⋃ n : ℕ, Ioi (cutoff n)) = Ioi 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (cutoff_pos n).trans hn
    · intro hx
      obtain ⟨n, hn⟩ := (cutoff_tendsto.eventually (eventually_lt_nhds hx)).exists
      exact mem_iUnion.mpr ⟨n, hn⟩
  have h := Measure.restrict_iUnion_congr.mpr hres
  rw [hU, Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ,
    Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hν] at h
  exact h

end CriticalFK.P31
