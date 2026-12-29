import CriticalFK.P841Setup

/-! P841: sampling a tag and an independent conditional mark gives the original law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P841

variable {n r : ℕ} (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1))
    [IsProbabilityMeasure μ] (hp : ∀ b, μ {a | tag a = b} ≠ 0)

include hp

theorem classLaw_probability (b : Fin (r+1)) : IsProbabilityMeasure (classLaw μ tag b) :=
  cond_isProbabilityMeasure (hp b)

theorem single_sample_law :
    ((μ.map tag).prod (Measure.infinitePi (classLaw μ tag))).map
      (fun p => p.2 p.1) = μ := by
  letI : ∀ b, IsProbabilityMeasure (classLaw μ tag b) := classLaw_probability μ tag hp
  have hm : Measurable (fun p : Fin (r+1) × (Fin (r+1) → Fin (n+1)) => p.2 p.1) :=
    measurable_get.comp measurable_swap
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  have he (b : Fin (r+1)) :
      (Measure.infinitePi (classLaw μ tag)) {v | v b ∈ S} = classLaw μ tag b S := by
    rw [← Measure.infinitePi_map_eval (classLaw μ tag) b,
      Measure.map_apply (measurable_pi_apply b) hS]
    rfl
  change (∫⁻ b, (Measure.infinitePi (classLaw μ tag)) {v | v b ∈ S} ∂μ.map tag) = μ S
  simp_rw [he]
  rw [lintegral_fintype]
  have ht := congrArg (fun ν : Measure (Fin (n+1)) => ν S)
    (sum_meas_smul_cond_fiber (measurable_of_finite tag) μ)
  simpa only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply (measurable_of_finite tag) (measurableSet_singleton _),
    classLaw, mul_comm, Set.preimage, Set.mem_singleton_iff] using ht

theorem sample_law :
    ((tagLaw μ tag).prod (arrayLaw μ tag)).map sample =
      Measure.infinitePi fun _ : ℕ => μ := by
  letI : ∀ b, IsProbabilityMeasure (classLaw μ tag b) := classLaw_probability μ tag hp
  have hm : Measurable (fun p : Fin (r+1) × (Fin (r+1) → Fin (n+1)) => p.2 p.1) :=
    measurable_get.comp measurable_swap
  have hzip := P223.infinitePi_zip (fun _ : ℕ => μ.map tag)
    (fun _ : ℕ => Measure.infinitePi (classLaw μ tag))
  calc
    _ = (((tagLaw μ tag).prod (arrayLaw μ tag)).map
        (fun p j => (p.1 j,p.2 j))).map (fun v j => (v j).2 (v j).1) :=
      (Measure.map_map (measurable_pi_iff.2 fun j => hm.comp (measurable_pi_apply j))
        (by fun_prop)).symm
    _ = (Measure.infinitePi fun _ : ℕ =>
        (μ.map tag).prod (Measure.infinitePi (classLaw μ tag))).map
          (fun v j => (v j).2 (v j).1) := by rw [tagLaw, arrayLaw, hzip]
    _ = _ := by
      rw [Measure.infinitePi_map_pi _ (fun _ => hm)]
      simp_rw [single_sample_law μ tag hp]

theorem array_support :
    ∀ᵐ v ∂arrayLaw μ tag, ∀ j b, tag (v j b) = b := by
  letI : ∀ b, IsProbabilityMeasure (classLaw μ tag b) := classLaw_probability μ tag hp
  apply ae_all_iff.2
  intro j
  have hrow : ∀ᵐ v ∂Measure.infinitePi (classLaw μ tag), ∀ b, tag (v b) = b := by
    apply ae_all_iff.2
    intro b
    exact (measurePreserving_eval_infinitePi (classLaw μ tag) b).quasiMeasurePreserving.ae
      (ae_cond_mem (measurableSet_setOfPred.mpr (measurable_of_finite _)))
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ => Measure.infinitePi (classLaw μ tag)) j).quasiMeasurePreserving.ae hrow

end CriticalFK.P841

#print axioms CriticalFK.P841.sample_law
#print axioms CriticalFK.P841.array_support
