import CriticalFK.P608Nest
import CriticalFK.P608Mix

/-! P608: jump support under the two-length mixture. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P608
open S07

theorem jumpsInside_of_killed {v : CornerPath} (hfin : v.1 ≠ ⊤)
    (hlife : ∀ s, sideJump v s v.1.toNNReal = 0)
    (hz : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0) : JumpsInside v := by
  intro t s hn
  have ht0 : 0 < t := by
    by_contra h
    have h0 : t = 0 := le_antisymm (not_lt.1 h) bot_le
    exact hn (by rw [h0, P469.jump_zero])
  refine ⟨ht0, ?_, hn⟩
  by_contra ht
  have hle : v.1.toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
    exact not_lt.1 ht
  rcases hle.eq_or_lt with he | he
  · exact hn (he ▸ hlife s)
  have hzero : ∀ r : ℝ≥0, v.1.toNNReal ≤ r → sidePath v s r = 0 := by
    intro r hr
    have h := hz r (by rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_le_coe.2 hr)
    unfold sidePath
    rw [h]
    cases s <;> rfl
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have hl : sideLeft v s t = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_gt_nhds he).filter_mono nhdsWithin_le_nhds] with r hr
    exact (hzero r hr.le).symm
  exact hn (by rw [sideJump, hzero t hle, hl, sub_self])

theorem cornerMix_ae {P : MixPoint → Prop} (hm : MeasurableSet {q | P q})
    (h : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ v ∂cornerLaw z, P (P459.both z, v)) :
    ∀ᵐ q ∂S42.cornerMix, P q := by
  have mI : Measurable ({q | ¬ P q}.indicator (1 : MixPoint → ℝ≥0∞)) :=
    measurable_one.indicator hm.compl
  have hi : ∫⁻ q, {q | ¬ P q}.indicator (1 : MixPoint → ℝ≥0∞) q ∂S42.cornerMix = 0 := by
    rw [cornerMix_lintegral mI]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have he : ∫⁻ v, {q | ¬ P q}.indicator (1 : MixPoint → ℝ≥0∞) (P459.both (a, b), v)
        ∂cornerLaw (a, b) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h (a, b) ⟨ha, hb⟩] with v hv
      exact indicator_of_notMem (not_not.2 hv) _
    rw [he, mul_zero]
  filter_upwards [(lintegral_eq_zero_iff mI).1 hi] with q hq
  by_contra hn
  exact hn (by simpa using hq)

theorem cornerMix_jumpsInside : ∀ᵐ q ∂S42.cornerMix, JumpsInside q.2 := by
  have hm : MeasurableSet {q : MixPoint | q.2.1 ≠ ⊤ ∧
      ∀ s, sideJump q.2 s q.2.1.toNNReal = 0} := by
    refine (measurableSet_eq_fun measurable_snd.fst measurable_const).compl.inter ?_
    change MeasurableSet {q : MixPoint | ∀ s : Side, sideJump q.2 s q.2.1.toNNReal = 0}
    have he : {q : MixPoint | ∀ s : Side, sideJump q.2 s q.2.1.toNNReal = 0} =
        ⋂ s : Side, {q : MixPoint | sideJump q.2 s q.2.1.toNNReal = 0} := by
      ext q; simp
    rw [he]
    refine MeasurableSet.iInter fun s : Side => ?_
    exact measurableSet_eq_fun ((P156.measurable_sideJump s).comp
      (measurable_snd.prodMk measurable_snd.fst.ennreal_toNNReal)) measurable_const
  have ha := cornerMix_ae hm (fun z hz => (P149.L5_1_of.2 z hz).2.1.mono
    fun v hv => ⟨hv.2.1.ne, fun s => P469.jump_life hv s⟩)
  filter_upwards [ha, P459.cornerMix_zero] with q hq hz
  exact jumpsInside_of_killed hq.1 hq.2 hz

end CriticalFK.P608

#print axioms CriticalFK.P608.cornerMix_jumpsInside
