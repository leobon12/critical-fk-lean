import CriticalFK.P841Setup
import Mathlib.Probability.BorelCantelli

/-! P841: every positive-mass tag occurs infinitely often. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P841

variable {r : ℕ}

theorem iid_recurrent (p : Measure (Fin (r+1))) [IsProbabilityMeasure p]
    (hp : ∀ b, p {b} ≠ 0) :
    ∀ᵐ t ∂Measure.infinitePi (fun _ : ℕ => p), recurrent t := by
  apply ae_all_iff.2
  intro b
  let E : ℕ → Set (Tags r) := fun j => {t | t j = b}
  have hm : ∀ j, MeasurableSet (E j) := by
    intro j
    exact (show Measurable (fun t : Tags r => t j) from measurable_pi_apply j)
      (measurableSet_singleton b)
  have he (j : ℕ) : (Measure.infinitePi fun _ : ℕ => p) (E j) = p {b} := by
    have h := congrArg (fun ν : Measure (Fin (r+1)) => ν {b})
      (Measure.infinitePi_map_eval (fun _ : ℕ => p) j)
    rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton b)] at h
    exact h
  have hi : iIndepSet E (Measure.infinitePi fun _ : ℕ => p) := by
    apply (iIndepSet_iff_meas_biInter hm).2
    intro s
    have hs : (⋂ j ∈ s, E j) = (s : Set ℕ).pi (fun _ => {b}) := by
      ext t
      simp [E, Set.mem_pi]
    rw [hs, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton b)]
    simp_rw [he]
  have hlim := measure_limsup_eq_one hm hi (by
    simp_rw [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (hp b))
  have hae := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).2 hlim
  filter_upwards [hae] with t ht
  have hf : ∃ᶠ j in atTop, t ∈ E j := mem_limsup_iff_frequently_mem.1 ht
  exact Nat.frequently_atTop_iff_infinite.1 hf

theorem tags_recurrent {n : ℕ} (μ : Measure (Fin (n+1)))
    (tag : Fin (n+1) → Fin (r+1)) [IsProbabilityMeasure μ]
    (hp : ∀ b, μ {a | tag a = b} ≠ 0) :
    ∀ᵐ t ∂tagLaw μ tag, recurrent t := by
  apply iid_recurrent (μ.map tag)
  intro b
  rw [Measure.map_apply (measurable_of_finite tag) (measurableSet_singleton b)]
  exact hp b

end CriticalFK.P841

#print axioms CriticalFK.P841.tags_recurrent
