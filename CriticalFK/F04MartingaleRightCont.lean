import CriticalFK.F04StoppedDynkin

/-! # Right-continuous filtration transfer for locally bounded martingales.

-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal

namespace CriticalFK.F04.Markov

theorem martingale_rightCont_locallyBounded {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hr : ∀ ω, IsRightContinuous (fun t => M t ω))
    (C : ℝ≥0 → ℝ) (hbound : ∀ T ω t, t ≤ T → ‖M t ω‖ ≤ C T) :
    Martingale M 𝓕.rightCont P := by
  have had : StronglyAdapted 𝓕.rightCont M := fun t => (hM.1 t).mono (𝓕.le_rightCont t)
  refine ⟨had, fun s t hst => ?_⟩
  apply (ae_eq_condExp_of_forall_setIntegral_eq
    (𝓕.rightCont.le s) (hM.integrable t) (fun _ _ _ => (hM.integrable s).integrableOn)
      ?_ (had s).aestronglyMeasurable).symm
  intro A hA _
  by_cases heq : s = t
  · subst t
    rfl
  have hst' : s < t := lt_of_le_of_ne hst heq
  let q : ℕ → ℝ≥0 := fun n => s + 1 / ((n : ℝ≥0) + 1)
  have hq : Tendsto q atTop (𝓝 s) := by
    simpa only [q, add_zero] using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hsq : ∀ n, s < q n := fun n => lt_add_of_pos_right s (by positivity)
  have hqWithin : Tendsto q atTop (𝓝[>] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall hsq⟩
  have hIntRight : ContinuousWithinAt
      (fun u => ∫ ω in A, M u ω ∂P) (Ioi s) s := by
    apply continuousWithinAt_of_dominated (bound := fun _ => C (s + 1))
    · exact Eventually.of_forall fun u =>
        ((had u).mono (𝓕.rightCont.le u)).aestronglyMeasurable.restrict
    · have hu : ∀ᶠ u in 𝓝[>] s, u ≤ s + 1 := by
        have hu0 : ∀ᶠ u in 𝓝 s, u < s + 1 :=
          Iio_mem_nhds (lt_add_of_pos_right s zero_lt_one)
        exact (hu0.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
      filter_upwards [hu] with u hu
      exact ae_of_all _ fun ω => hbound (s + 1) ω u hu
    · exact integrable_const _
    · exact ae_of_all _ fun ω => hr ω s
  have hlim_s : Tendsto (fun n => ∫ ω in A, M (q n) ω ∂P)
      atTop (𝓝 (∫ ω in A, M s ω ∂P)) := hIntRight.tendsto.comp hqWithin
  have hqt : ∀ᶠ n in atTop, q n ≤ t := (hq.eventually_lt_const hst').mono fun _ h => h.le
  have hevent : ∀ᶠ n in atTop,
      (∫ ω in A, M (q n) ω ∂P) = ∫ ω in A, M t ω ∂P := by
    filter_upwards [hqt] with n hnt
    have hAF : MeasurableSet[𝓕 (q n)] A := by
      apply (show 𝓕.rightCont s ≤ 𝓕 (q n) by
        rw [Filtration.rightCont_eq]
        exact iInf₂_le (q n) (hsq n))
      exact hA
    exact hM.setIntegral_eq hnt hAF
  have hlim_t : Tendsto (fun n => ∫ ω in A, M (q n) ω ∂P)
      atTop (𝓝 (∫ ω in A, M t ω ∂P)) :=
    tendsto_const_nhds.congr' (hevent.mono fun _ hn => hn.symm)
  exact tendsto_nhds_unique hlim_s hlim_t

#print axioms martingale_rightCont_locallyBounded

end CriticalFK.F04.Markov
