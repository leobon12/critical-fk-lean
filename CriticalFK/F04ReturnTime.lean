import CriticalFK.F04OpenEntrance
import CriticalFK.F04StoppedPathInformation

/-! # First return above a threshold after a stopping time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Localization

variable {Ω : Type*} [MeasurableSpace Ω]

def afterStop (X : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if σ ω ≤ t then X t ω else 0

lemma afterStop_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω)) (σ : Ω → ℝ≥0) :
    ∀ ω, IsRightContinuous (fun t => afterStop X σ t ω) := by
  intro ω t
  change Tendsto (fun s => afterStop X σ s ω) (𝓝[>] t) (𝓝 (afterStop X σ t ω))
  by_cases ht : σ ω ≤ t
  · have he : (fun s => X s ω) =ᶠ[𝓝[>] t] (fun s => afterStop X σ s ω) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
      simp only [afterStop, if_pos (ht.trans hs.le)]
    simpa only [afterStop, if_pos ht] using (hc ω t).congr' he
  · have he : (fun _ : ℝ≥0 => (0 : ℝ)) =ᶠ[𝓝[>] t] (fun s => afterStop X σ s ω) := by
      filter_upwards [(eventually_lt_nhds (lt_of_not_ge ht)).filter_mono nhdsWithin_le_nhds]
        with s hs
      simp only [afterStop, if_neg (not_le_of_gt hs)]
    simpa only [afterStop, if_neg ht] using (tendsto_const_nhds (x := (0 : ℝ))).congr' he

def returnAbove (X : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (ε : ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  hittingBtwn (afterStop X σ) (Ioi ε) 0 T

lemma returnAbove_stopping {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable[𝓕 t] (X t))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω)) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) (ε : ℝ) (T : ℝ≥0) :
    IsStoppingTime 𝓕 (fun ω => (returnAbove X σ ε T ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have ha : ∀ t, Measurable[𝓕 t] (afterStop X σ t) := by
    intro s
    apply Measurable.ite _ (hm s) measurable_const
    simpa only [WithTop.coe_le_coe] using hσ s
  simpa only [WithTop.coe_lt_coe, returnAbove] using
    Entrance.measurableSet_hit_lt ha (afterStop_rightContinuous hc σ) isOpen_Ioi t

lemma le_returnAbove {X : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε)
    {T : ℝ≥0} (hT : ∀ ω, σ ω ≤ T) (ω : Ω) : σ ω ≤ returnAbove X σ ε T ω := by
  by_contra hn
  obtain ⟨t, ht, hhit⟩ := (hittingBtwn_lt_iff (σ ω) (hT ω)).mp (lt_of_not_ge hn)
  have he : afterStop X σ t ω = 0 := by simp [afterStop, not_le_of_gt ht.2]
  change ε < afterStop X σ t ω at hhit
  rw [he] at hhit
  exact (not_lt_of_ge hε) hhit

lemma returnAbove_value {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω)) {σ : Ω → ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0} {ω : Ω}
    (ht : returnAbove X σ ε T ω < T) : ε ≤ X (returnAbove X σ ε T ω) ω := by
  have h := Entrance.value_mem_closure (afterStop_rightContinuous hc σ) ht
  rw [closure_Ioi] at h
  change ε ≤ afterStop X σ (returnAbove X σ ε T ω) ω at h
  by_cases hs : σ ω ≤ returnAbove X σ ε T ω
  · simpa only [afterStop, if_pos hs] using h
  · simp only [afterStop, if_neg hs] at h
    exact False.elim ((not_le_of_gt hε) h)

lemma returnAbove_le_of_value {X : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {ε : ℝ} {T t : ℝ≥0} {ω : Ω} (hσt : σ ω ≤ t) (htT : t ≤ T)
    (hv : ε < X t ω) : returnAbove X σ ε T ω ≤ t := by
  apply hittingBtwn_le_of_mem zero_le htT
  simpa only [afterStop, if_pos hσt, mem_Ioi] using hv

lemma returnAbove_lt_iff {X : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {ε : ℝ} (hε : 0 ≤ ε) {T t : ℝ≥0} {ω : Ω} (htT : t ≤ T) :
    returnAbove X σ ε T ω < t ↔ ∃ s, σ ω ≤ s ∧ s < t ∧ ε < X s ω := by
  constructor
  · intro ht
    obtain ⟨s, hs, hv⟩ := (hittingBtwn_lt_iff t htT).mp ht
    change ε < afterStop X σ s ω at hv
    by_cases hσs : σ ω ≤ s
    · exact ⟨s, hσs, hs.2, by simpa only [afterStop, if_pos hσs] using hv⟩
    · simp only [afterStop, if_neg hσs] at hv
      exact False.elim ((not_lt_of_ge hε) hv)
  · rintro ⟨s, hσs, hst, hv⟩
    exact (returnAbove_le_of_value hσs (hst.le.trans htT) hv).trans_lt hst

lemma measurableSet_lt_min_stop {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) :
    MeasurableSet[(hσ.min hτ).measurableSpace] {ω | σ ω < τ ω} := by
  have h := (hτ.measurableSet_stopping_time_le_min hσ).compl
  have he : (hτ.min hσ).measurableSpace = (hσ.min hτ).measurableSpace := by
    rw [hτ.measurableSpace_min hσ, hσ.measurableSpace_min hτ, inf_comm]
  rw [he] at h
  simpa only [Set.compl_setOf, not_le, WithTop.coe_lt_coe] using h

#print axioms returnAbove_stopping
#print axioms returnAbove_value

end CriticalFK.F04.Localization
