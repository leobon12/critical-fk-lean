import CriticalFK.P1917Read
import CriticalFK.P1917Move
import CriticalFK.P519Fields

/-! P1917: the conditional probability `chance` of the event is the same in the old and in the new chart (`chance_back`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1917
open I01 P567 P1874

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (ξ : ℝ)

/-- The monotone lists have full conditional probability. -/
theorem mono_ae [IsFiniteMeasure (ordinaryFieldLaw x)] (hx : IsOrdinaryExtraction x) (i : ℤ) :
    ∀ᵐ F ∂fieldLaw x, ∀ᵐ v ∂profileKernel x ξ i F, Mono v.1 ∧ Mono v.2 := by
  have hF := P519.fields_measurable x hx
  have hX : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ i ω.1 :=
    (P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i).comp measurable_fst
  have hfin : IsFiniteMeasure (fieldLaw x) := by unfold fieldLaw; infer_instance
  have hs : MeasurableSet {q : FieldPair × PassageProfiles | Mono q.2.1 ∧ Mono q.2.2} :=
    (measurable_snd.fst mono_measurable).inter (measurable_snd.snd mono_measurable)
  have h1 : ∀ᵐ q ∂fieldLaw x ⊗ₘ profileKernel x ξ i, Mono q.2.1 ∧ Mono q.2.2 := by
    have e : fieldLaw x ⊗ₘ profileKernel x ξ i = _ := compProd_map_condDistrib hF.aemeasurable hX.aemeasurable (μ := ordinaryFieldLaw x)
    rw [e, ae_map_iff (hF.prodMk hX).aemeasurable hs]
    exact ae_of_all _ fun ω => ordinary_mono x ξ i ω.1
  exact Measure.ae_ae_of_ae_compProd h1

/-! ### The change of the chart -/

/-- The moved read, with larger tests in K' only. -/
def moveIn (y : Place) (K' : Set ℂ) (v : PassageProfiles) : PassageProfiles :=
  (fun q => movedIn y.1 y.2 K' v.1 (supportCoordinate (Metric.closedBall 10 4) q),
    fun q => movedIn y.1 y.2 K' v.2 (supportCoordinate (Metric.closedBall 10 4) q))

theorem movedIn_measurable (z a : ℂ) (K' : Set ℂ) (q : ℕ) : Measurable fun v : ℕ → ℝ≥0∞ => movedIn z a K' v q :=
  Measurable.iSup fun q' => Measurable.iSup_Prop _ (Measurable.iSup_Prop _ (measurable_pi_apply q'))

theorem moveIn_measurable (y : Place) (K' : Set ℂ) : Measurable (moveIn y K') :=
  (Measurable.of_eval fun _ => (movedIn_measurable _ _ _ _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (movedIn_measurable _ _ _ _).comp measurable_snd)

theorem keep_measurable (K : Set ℂ) : Measurable (keepRead K) :=
  (Measurable.of_eval fun q => (measurable_pi_apply (supportCoordinate K q)).comp measurable_fst).prodMk
    (Measurable.of_eval fun q => (measurable_pi_apply (supportCoordinate K q)).comp measurable_snd)

theorem move_measurable (z a : ℂ) (K : Set ℂ) : Measurable (moveRead z a K) :=
  by
  have h (q : ℕ) : Measurable fun v : ℕ → ℝ≥0∞ => movedTest z a v (supportCoordinate K q) :=
    Measurable.iSup fun q' => Measurable.iSup_Prop _ (measurable_pi_apply q')
  exact (Measurable.of_eval fun q => (h q).comp measurable_fst).prodMk (Measurable.of_eval fun q => (h q).comp measurable_snd)

theorem movedIn_keep (z a : ℂ) (K' : Set ℂ) (v : ℕ → ℝ≥0∞) (q : ℕ) :
    movedIn z a K' (fun q' => v (supportCoordinate K' q')) q = movedIn z a K' v q :=
  iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h => congrArg v (supportCoordinate_exact K' q' h)

theorem support_near (q : ℕ) : testSupport (supportCoordinate (Metric.closedBall 10 4) q) ⊆ Metric.closedBall 0 14 :=
  (P705.support_coordinate _ q).trans (Metric.closedBall_subset_closedBall' (by simp; norm_num))

/-- **In the chart of the new marks the event at the place has the same conditional probability.** -/
theorem chance_back [IsFiniteMeasure (ordinaryFieldLaw x)] {t : ℝ} (ht : 0 < t) (i : ℤ) {E : Set NearRead} (hE : MeasurableSet E) {F : FieldPair} {m : ℂ × ℂ} (hm : m.1 ≠ m.2)
    (hk : ∀ R : ℕ, (profileKernel x ξ i (redrawn m F)).map (keepRead (Metric.closedBall 0 R)) =
      (profileKernel x ξ i F).map (moveRead m.1 (m.2 - m.1) (Metric.closedBall 0 R)))
    (hM : ∀ᵐ v ∂profileKernel x ξ i (redrawn m F), Mono v.1 ∧ Mono v.2) {y : Place} (hy : y.2 ≠ 0) :
    chance x ξ t i E (back m y, redrawn m F) = chance x ξ t i E (y, F) := by
  obtain ⟨R, hR⟩ := exists_nat_ge (‖(back m y).1‖ + ‖(back m y).2‖ * (14 + 1) + 1)
  set K' : Set ℂ := Metric.closedBall 0 R
  set L := S16.localFields near (zoomFields y.1 y.2 0 F)
  set B : Set PassageProfiles := {u | (L, moveIn (back m y) K' u) ∈ E ∧ Good t y F}
  have hB : MeasurableSet B := ((measurable_const.prodMk (moveIn_measurable _ K')) hE).inter (MeasurableSet.const _)
  have h1 : chance x ξ t i E (back m y, redrawn m F) = profileKernel x ξ i (redrawn m F) (keepRead K' ⁻¹' B) := by
    refine measure_congr ?_
    filter_upwards [hM] with v hv
    refine propext (and_congr ?_ (good_back ht hm hy F))
    have e : moveRead (back m y).1 (back m y).2 (Metric.closedBall 10 4) v = moveIn (back m y) K' (keepRead K' v) := by
      refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
      · exact (moved_ball (support_near q) hR hv.1).symm.trans (movedIn_keep _ _ K' v.1 _).symm
      · exact (moved_ball (support_near q) hR hv.2).symm.trans (movedIn_keep _ _ K' v.2 _).symm
    change (S16.localFields near (zoomFields (back m y).1 (back m y).2 0 (redrawn m F)), moveRead _ _ _ v) ∈ E ↔ _
    rw [zoom_back hm hy, e]
  have h2 : moveRead m.1 (m.2 - m.1) K' ⁻¹' B = {v | ((y, F), v) ∈ event t E} := by
    ext v
    have e : moveIn (back m y) K' (moveRead m.1 (m.2 - m.1) K' v) = moveRead y.1 y.2 (Metric.closedBall 10 4) v := by
      have hd := sub_ne_zero.2 hm.symm
      refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
      · refine (movedIn_keep _ _ K' (movedTest m.1 (m.2 - m.1) v.1) _).trans ((moved_twice hd (back_ne hm hy) (support_near q) hR _).trans ?_)
        rw [back_fst hm, back_snd hm]; rfl
      · refine (movedIn_keep _ _ K' (movedTest m.1 (m.2 - m.1) v.2) _).trans ((moved_twice hd (back_ne hm hy) (support_near q) hR _).trans ?_)
        rw [back_fst hm, back_snd hm]; rfl
    change ((L, moveIn (back m y) K' (moveRead m.1 (m.2 - m.1) K' v)) ∈ E ∧ _) ↔ _
    rw [e]; rfl
  rw [h1, ← Measure.map_apply (keep_measurable K') hB, hk R, Measure.map_apply (move_measurable _ _ K') hB, h2, chance]

end CriticalFK.P1917
#print axioms CriticalFK.P1917.chance_back
