import CriticalFK.P52DomLimits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2 MoT.Anc

def densityChoice {U : Window} (b : Bool) (ε : ℝ) (h : Fld U) : Measure ℂ :=
  if b then positiveMeasure ε h else scaledMeasure ε h

def limitChoice {U : Window} (b : Bool) (h : Fld U) : Measure ℂ :=
  if b then criticalChaos h else 0

theorem measurable_densityChoice (U : Window) (b : Bool) (ε : ℝ) :
    Measurable (densityChoice b ε : Fld U → Measure ℂ) := by
  cases b
  · exact measurable_scaledMeasure U ε
  · exact measurable_positiveMeasure U ε

theorem measurable_limitChoice (U : Window) (b : Bool) :
    Measurable (limitChoice b : Fld U → Measure ℂ) := by
  cases b
  · exact measurable_const
  · exact P47.measurable_criticalChaos U

theorem limitChoice_local {U : Window} (b : Bool) (h : Fld U) :
    LocalMeasure U (limitChoice b h) := by
  cases b
  · exact ⟨by simp [limitChoice], by simp [limitChoice]⟩
  · exact P47.criticalChaos_local h

theorem densityChoice_locFin {U : Window} (b : Bool) {h : Fld U}
    (H : LocalCircleContinuous h) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    LocFin (points U) (fun n => densityChoice b (a n) h) := by
  cases b
  · exact (localCircle_density_locFin H ha (slowScale ∘ a)).1
  · exact (localCircle_density_locFin H ha (slowScale ∘ a)).2

theorem densityChoice_restrict {U V : Window} (hVU : V ≤ U) (b : Bool)
    {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : Fld U,
      (densityChoice b ε (restrictField V h)).restrict K =
        (densityChoice b ε h).restrict K := by
  filter_upwards [P42.eventually_fit hK hKV, self_mem_nhdsWithin] with ε hfit hp h
  have hq : ∀ z ∈ K, quantumCircle (restrictField V h) z ε = quantumCircle h z ε :=
    fun z hz => qc_window hVU h hp (hfit z hz)
  cases b <;> simp only [densityChoice, Bool.false_eq_true, ↓reduceIte,
    scaledMeasure, positiveMeasure]
  all_goals
    rw [densityMeasure_restrict hK.measurableSet hKV,
      densityMeasure_restrict hK.measurableSet (hKV.trans hVU)]
    apply withDensity_congr_ae
    exact (ae_restrict_mem hK.measurableSet).mono fun z hz => by
      simp only [positiveDensity, additiveDensity, hq z hz]

theorem limitChoice_restrict {U V : Window} (hVU : V ≤ U) (b : Bool)
    {h : Fld U} (H : P47.CriticalGood h) :
    limitChoice b (restrictField V h) = (limitChoice b h).restrict (points V) := by
  cases b
  · simp [limitChoice]
  · exact P47.criticalChaos_restrict hVU H

theorem localCircle_locGFF (H : L2_2) (HC : U2_1_Ceiling) {U : Window}
    {P : Measure (Fld U)} (HD : LocGFF U P) :
    ∀ᵐ h ∂P, LocalCircleContinuous h ∧ CircleCeiling h := by
  obtain ⟨z, r, hsub, hcover, hd⟩ := HD
  let V := fun n => ballW (z n) (r n)
  have hVU : ∀ n, V n ≤ U := fun n => Metric.ball_subset_closedBall.trans (hsub n)
  have ht n : ∀ᵐ h ∂P,
      LocalCircleContinuous (restrictField (V n) h) ∧ CircleCeiling (restrictField (V n) h) :=
    ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hVU n)).aemeasurable
      (localCircle_dom H HC (hd n))
  filter_upwards [ae_all_iff.2 ht] with h hh
  exact ⟨localCircleContinuous_glue hVU hcover (fun n => (hh n).1),
    circleCeiling_glue hVU hcover (fun n => (hh n).2)⟩

theorem localWeak_choice_locGFF (H : L2_2) (HC : U2_1_Ceiling) {U : Window}
    {P : Measure (Fld U)} [IsProbabilityMeasure P] (HD : LocGFF U P) (b : Bool) :
    LocalWeakInProbability P (𝓝[>] (0 : ℝ)) U (densityChoice b) (limitChoice b) := by
  have hgood := P47.criticalGood_locGFF (diskStatement H) HD
  have hcircle := localCircle_locGFF H HC HD
  obtain ⟨z, r, hsub, hcover, hd⟩ := HD
  let V : ℕ → Window := fun n => ballW (z n) (r n)
  have hVU : ∀ n, V n ≤ U := fun n => Metric.ball_subset_closedBall.trans (hsub n)
  have hrest n : Measurable (restrictField (V n) : Fld U → Fld (V n)) :=
    Lib.N2_3R.measurable_restrictField (hVU n)
  have hloc n : LocalWeakInProbability (P.map (restrictField (V n))) (𝓝[>] (0 : ℝ))
      (V n) (densityChoice b) (limitChoice b) := by
    haveI : IsProbabilityMeasure (P.map (restrictField (V n))) :=
      ⟨by rw [Measure.map_apply (hrest n) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    cases b
    · exact (localWeak_density_dom H HC (hd n)).1
    · exact (localWeak_density_dom H HC (hd n)).2
  choose F hFc hFt hF using fun n => QLE.Xa.exists_family (V n).isOpen
  haveI (n : ℕ) : Countable (F n) := (hFc n).to_subtype
  apply localWeak_density_of_subseq (measurable_densityChoice U b) (measurable_limitChoice U b)
  intro a ha
  have ht (i : Σ n, F n) : TendstoInMeasure P
      (fun j h => ∫ x, i.2.1 x ∂densityChoice b (a j) (restrictField (V i.1) h)) atTop
      (fun h => ∫ x, i.2.1 x ∂limitChoice b (restrictField (V i.1) h)) := by
    apply (P47.inMeasure_map_iff (hrest i.1).aemeasurable
      (fun j => P47.measurable_integral_measure (measurable_densityChoice _ b (a j))
        (hFt i.1 _ i.2.2).1.measurable)
      (P47.measurable_integral_measure (measurable_limitChoice _ b)
        (hFt i.1 _ i.2.2).1.measurable)).1
    exact ((hloc i.1 ⟨i.2.1, (hFt i.1 _ i.2.2).1⟩ (hFt i.1 _ i.2.2).2).2.2).comp ha
  obtain ⟨ns, hns, hn⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all ht
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hn, hgood, hcircle, ae_all_iff.2 (fun n =>
    ae_of_ae_map (hrest n).aemeasurable (localCircle_dom H HC (hd n)))] with h hn hg hc hcc
  let μ : ℕ → Measure ℂ := fun n => limitChoice b (restrictField (V n) h)
  let m : ℕ → Measure ℂ := fun j => densityChoice b (a (ns j)) h
  have ha' : Tendsto (a ∘ ns) atTop (𝓝[>] 0) := ha.comp hns.tendsto_atTop
  have hv : ∀ n, Vg (points (V n)) m (μ n) := by
    intro n
    have hsmall := hF n (fun j => densityChoice b (a (ns j)) (restrictField (V n) h)) (μ n)
      (densityChoice_locFin b (hcc n).1 ha') (limitChoice_local b _).1
      (fun K hKV hK => (limitChoice_local b _).2 K hK hKV)
      (fun f hf => hn ⟨n, f, hf⟩)
    apply hsmall.congr
    intro K hK hKV
    exact (ha'.eventually (densityChoice_restrict (hVU n) b hK hKV)).mono fun j hj => hj h
  have hglo := Vg.glue (fun n => (V n).isOpen) hVU hcover
    (densityChoice_locFin b hc.1 ha') hv
  change Vg (points U) m (glued (fun n => points (V n)) μ) at hglo
  have he : glued (fun n => points (V n)) μ = limitChoice b h := by
    have heU : points U = ⋃ n, points (V n) := subset_antisymm hcover (iUnion_subset hVU)
    have hr := Measure.restrict_iUnion_congr.2 (fun n =>
      (glued_restrict (fun n => (V n).isOpen) hv n).trans (limitChoice_restrict (hVU n) b hg))
    change (glued (fun n => points (V n)) μ).restrict (⋃ n, points (V n)) =
      (limitChoice b h).restrict (⋃ n, points (V n)) at hr
    rw [← heU] at hr
    rwa [Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hglo.1),
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact (limitChoice_local b h).1)] at hr
  rwa [he] at hglo

#print axioms localWeak_choice_locGFF
end CriticalFK.P52
