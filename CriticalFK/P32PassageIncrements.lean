import CriticalFK.P32PassageRestart

/-! Independent and stationary increments of Brownian first passage. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.Passage

open MoT.Lev MoT.Pf.S22_G5a

abbrev H (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ := Hit a w

lemma measurable_H (a : ℝ≥0) : Measurable (H a) :=
  measurable_coe_nnreal_real.comp (measurable_hit a)

lemma hit_stationary {a b : ℝ≥0} (hab : a ≤ b) :
    IdentDistrib (fun w => H b w - H a w) (H (b - a)) wiener wiener := by
  have hp : IdentDistrib (Post a) id wiener wiener :=
    ⟨(measurable_post a).aemeasurable, measurable_id.aemeasurable,
      by rw [map_post, Measure.map_id]⟩
  exact (IdentDistrib.of_ae_eq ((measurable_H b).sub (measurable_H a)).aemeasurable
    (hit_increment_ae hab)).trans (hp.comp (measurable_H (b - a)))

lemma hit_independent_increments : HasIndepIncrements H wiener := by
  rw [hasIndepIncrements_iff_nat]
  intro y hy
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hn : n ∉ s := fun h => lt_irrefl n (hlt n h)
    have hs : ∀ i ∈ s, MeasurableSet (sets i) :=
      fun i hi => hsets i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert hn, ← ih hs]
    let F : C(ℝ≥0, ℝ) → ℝ := H (y (n + 1) - y n)
    let G : Set C(ℝ≥0, ℝ) :=
      ⋂ i ∈ s, (fun w => H (y (i + 1)) w - H (y i) w) ⁻¹' sets i
    have hG : MeasurableSet G := Finset.measurableSet_biInter s fun i hi =>
      ((measurable_H _).sub (measurable_H _)) (hs i hi)
    have hF : MeasurableSet (F ⁻¹' sets n) :=
      measurable_H _ (hsets n (Finset.mem_insert_self _ _))
    have en : ((fun w => H (y (n + 1)) w - H (y n) w) ⁻¹' sets n : Set C(ℝ≥0, ℝ))
        =ᵐ[wiener] Post (y n) ⁻¹' (F ⁻¹' sets n) := by
      filter_upwards [hit_increment_ae (hy (Nat.le_succ n))] with w hw
      exact congrArg (fun x => x ∈ sets n) hw
    have es : G =ᵐ[wiener] Stop (y n) ⁻¹' G := by
      have hz : ∀ i ∈ s, ∀ᵐ w ∂wiener,
          H (y (i + 1)) (Stop (y n) w) - H (y i) (Stop (y n) w) =
            H (y (i + 1)) w - H (y i) w := by
        intro i hi
        filter_upwards [hit_stop_ae (hy (Nat.succ_le_of_lt (hlt i hi))),
          hit_stop_ae (hy (hlt i hi).le)] with w h1 h2
        simp only [H, h1, h2]
      filter_upwards [(ae_ball_iff s.countable_toSet).2 hz] with w hw
      apply propext
      simp only [G, mem_iInter, mem_preimage]
      exact forall₂_congr fun i hi => by rw [hw i hi]
    change wiener (_ ∩ G) = wiener _ * wiener G
    rw [measure_congr (en.inter es), measure_congr en, measure_congr es]
    exact (indep_stop_post (y n)).symm.measure_inter_preimage_eq_mul _ _ hF hG

lemma time_independent_increments :
    HasIndepIncrements (fun a (w : C(ℝ≥0, ℝ)) => (Time w a : ℝ)) wiener := by
  intro n t ht
  refine (hit_independent_increments n t ht).congr fun i => ?_
  filter_upwards [hit_eq_time_ae (t i.succ), hit_eq_time_ae (t i.castSucc)] with w h1 h2
  simp only [H, h1, h2]

lemma time_measurable (a : ℝ≥0) :
    AEMeasurable (fun w : C(ℝ≥0, ℝ) => (Time w a : ℝ)) wiener :=
  (measurable_H a).aemeasurable.congr ((hit_eq_time_ae a).mono fun _ h => congrArg NNReal.toReal h)

lemma time_stationary {a b : ℝ≥0} (hab : a ≤ b) :
    IdentDistrib (fun w : C(ℝ≥0, ℝ) => (Time w b : ℝ) - Time w a)
      (fun w : C(ℝ≥0, ℝ) => (Time w (b - a) : ℝ)) wiener wiener := by
  have he : (fun w => H b w - H a w) =ᵐ[wiener]
      (fun w : C(ℝ≥0, ℝ) => (Time w b : ℝ) - Time w a) := by
    filter_upwards [hit_eq_time_ae a, hit_eq_time_ae b] with w ha hb
    simp only [H, ha, hb]
  exact (IdentDistrib.of_ae_eq ((measurable_H b).sub (measurable_H a)).aemeasurable he).symm.trans
    ((hit_stationary hab).trans (IdentDistrib.of_ae_eq (measurable_H _).aemeasurable
      ((hit_eq_time_ae (b - a)).mono fun _ h => congrArg NNReal.toReal h)))

#print axioms time_independent_increments
#print axioms time_stationary

end CriticalFK.P32.Passage
