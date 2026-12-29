import MoT.Pf.S27_F3c
import MoT.S32L6CG
import MoT.LevTests

/-! # Strong Markov property for the scalar Lévy processes used in F04.

The general dyadic approximation theorem of MoT is applied without the
spectrally positive stable hypotheses of its original wrapper.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Markov
open MoT.Lev
open MoT.Pf.S27_F3
open MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma isLevy_after (hX : IsLevy X P) (d : ℝ≥0) : IsLevy (fun u ω => X (d + u) ω - X d ω) P where
  meas t := (hX.meas _).sub (hX.meas _)
  zero := Eventually.of_forall fun ω => by simp
  indep n t ht := by
    have := hX.indep n (fun i => d + t i) fun a b h => add_le_add le_rfl (ht h)
    simpa only [sub_sub_sub_cancel_right] using this
  stat s t hst := by
    have h1 := hX.stat (d + s) (d + t) (add_le_add le_rfl hst)
    have h2 := hX.stat d (d + (t - s)) le_self_add
    rw [add_tsub_add_eq_tsub_left] at h1
    rw [add_tsub_cancel_left] at h2
    simpa only [sub_sub_sub_cancel_right] using h1.trans h2.symm
  cadlag := by
    filter_upwards [hX.cadlag] with ω h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 : Tendsto (fun u => d + u) (𝓝[>] a) (𝓝[>] (d + a)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩
      exact ((h.isRightContinuous (d + a)).tendsto.comp h1).sub_const _
    · rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, by rw [show 𝓝[<] (0 : ℝ≥0) = ⊥ by rw [← bot_eq_zero', Iio_bot, nhdsWithin_empty]]; exact tendsto_bot⟩
      obtain ⟨l, hl⟩ := h.tendsto_nhdsLT (d + a)
      have h1 : Tendsto (fun u => d + u) (𝓝[<] a) (𝓝[<] (d + a)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩
      exact ⟨l - X d ω, (hl.comp h1).sub_const _⟩

lemma ident_after (hX : IsLevy X P) (d : ℝ≥0) :
    IdentDistrib (fun ω u => X (d + u) ω - X d ω) (path X) P P := by
  refine identDistrib_of_isLevy (isLevy_after hX d) hX fun t => ?_
  have h := hX.stat d (d + t) le_self_add
  rwa [add_tsub_cancel_left] at h

/-- **F3, the strong Markov property of the path.** -/
theorem strong_markov_path (hX : IsLevy X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω u => X (S ω + u) ω - X (S ω) ω) (path X) P P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => X (S ω + u) ω - X (S ω) ω) MeasurableSpace.pi) P := by
  have hXm : ∀ t, Measurable (X t) := fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hcont : ∀ᵐ ω ∂P, ∀ u, Tendsto (fun n => X (up n (S ω) + u) ω - X (up n (S ω)) ω) atTop
      (𝓝 (X (S ω + u) ω - X (S ω) ω)) := by
    filter_upwards [hX.cadlag] with ω h u
    have h1 : Tendsto (fun n => up n (S ω) + u) atTop (𝓝[>] (S ω + u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_up _).add_const _,
        Eventually.of_forall fun n => (add_lt_add_iff_right u).2 (lt_up n _)⟩
    exact ((h.isRightContinuous (S ω + u)).tendsto.comp h1).sub
      ((h.isRightContinuous (S ω)).tendsto.comp (tendsto_up_within (S ω)))
  have h := of_strong (Z := fun s ω u => X (s + u) ω - X s ω)
    (fun s => Measurable.of_eval fun u => (hXm _).sub (hXm _)) h𝓕.indep
    (fun d => ((ident_after hX d).trans (ident_after hX 0).symm)) hS hcont
  exact ⟨h.1.trans (ident_after hX 0), h.2⟩


theorem natural_increment_filtration (hX : IsLevy X P)
    (hm : ∀ t, Measurable (X t)) : IsIncrFilt (augFilt X P) X P :=
  isIncrFilt_augFilt hm (MoT.S32L6C.indep_past hm hX.zero hX.indep)

/-- The restricted strong Markov law only needs strict sublevel events.
This applies to first entrances into open sets before completing the filtration
on the right. -/
theorem weak_strong_markov_restrict (hX : IsLevy X P)
    {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    {S : Ω → ℝ≥0} (hSm : Measurable S)
    (hS : ∀ t, MeasurableSet[𝓕 t] {ω | S ω < t})
    {E : Set Ω} (hEm : MeasurableSet E)
    (hE : ∀ t, MeasurableSet[𝓕 t] (E ∩ {ω | S ω < t})) :
    (P.restrict E).map (fun ω u => X (S ω + u) ω - X (S ω) ω) =
      P E • P.map (path X) := by
  have hm : ∀ t, Measurable (X t) := fun t =>
    (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hafter : Measurable (fun ω u => X (S ω + u) ω - X (S ω) ω) :=
    Measurable.of_eval fun u =>
      (hJ.comp ((hSm.add_const u).prodMk measurable_id)).sub
        (hJ.comp (hSm.prodMk measurable_id))
  have hc : ∀ᵐ ω ∂P, ∀ u, Tendsto
      (fun n => X (up n (S ω) + u) ω - X (up n (S ω)) ω) atTop
      (𝓝 (X (S ω + u) ω - X (S ω) ω)) := by
    filter_upwards [hX.cadlag] with ω h u
    have ht : Tendsto (fun n => up n (S ω) + u) atTop (𝓝[>] (S ω + u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_up _).add_const _,
        .of_forall fun n => (add_lt_add_iff_right u).2 (lt_up n _)⟩
    exact ((h.isRightContinuous _).tendsto.comp ht).sub
      ((h.isRightContinuous _).tendsto.comp (tendsto_up_within _))
  have h := MoT.Pf.S27_F3.strong 𝓕
    (fun s ω u => X (s + u) ω - X s ω)
    (fun s => (Measurable.of_eval fun u => (hm _).sub (hm _)).aemeasurable)
    h𝓕.indep (fun d => (ident_after hX d).trans (ident_after hX 0).symm)
    S hSm hafter.aemeasurable hc E hEm hE hS
  rw [(ident_after hX 0).map_eq] at h
  exact h

#print axioms strong_markov_path
#print axioms natural_increment_filtration
#print axioms weak_strong_markov_restrict

end CriticalFK.F04.Markov
