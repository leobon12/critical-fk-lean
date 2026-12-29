import CriticalFK.P1180Window
import CriticalFK.P1081Plan
import CriticalFK.P209Names
import CriticalFK.P1091

/-! P1180: the intensity of the loops of an arbitrary preliminary witness inside a window reads the
field in this window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall joint
open scoped ENNReal

namespace CriticalFK.P1180
open S10 P1081 Lib.N27_3Fin

theorem compact_closure_Bq (F : Rat3) : IsCompact (closure (points (Bq F))) := by
  have h : Bornology.IsBounded (points (Bq F)) := by
    show Bornology.IsBounded (⋃ c ∈ F, rb c)
    exact (Bornology.isBounded_biUnion_finset F).2 fun _ _ => isBounded_ball
  exact h.isCompact_closure

/-- A wall inside a window lies in a finite union of rational balls well inside it. -/
theorem exists_inner {W : S10.Wall} {U : Window} (h : W.loop.trace ⊆ onSphere U) :
    ∃ F : Rat3, (points (Bq F)).Nonempty ∧ closure (points (Bq F)) ⊆ points U ∧
      W.loop.trace ⊆ onSphere (Bq F) := by
  have hc : IsCompact (pt ⁻¹' W.loop.trace) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' (P39.traceCompact W.loop).isCompact
      fun q hq => by
        obtain ⟨z, -, hz⟩ := h hq
        exact ⟨z, hz⟩
  have hsub : pt ⁻¹' W.loop.trace ⊆ points U := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := h hz
    exact OnePoint.coe_injective hwz ▸ hw
  obtain ⟨F, h1, h2⟩ := exists_Bq hc U.isOpen hsub
  have h3 : W.loop.trace ⊆ onSphere (Bq F) := fun q hq => by
    obtain ⟨z, -, hz⟩ := h hq
    exact ⟨z, h1 (show pt z ∈ _ from hz ▸ hq), hz⟩
  refine ⟨F, ?_, h2, h3⟩
  obtain ⟨q, hq⟩ : W.loop.trace.Nonempty := range_nonempty _
  obtain ⟨z, hz, -⟩ := h3 hq
  exact ⟨z, hz⟩

/-- **P1081.Gap1.** -/
theorem Gap1_of : CriticalFK.P1081.Gap1 := by
  intro hF hD _ p Q hQ hG K hKm hK U
  have hs := P1091.Gap3_of hF hD p Q hQ hG
  have hsig : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  obtain ⟨e, he⟩ := exists_surjective_nat (Rat3 × ℕ)
  classical
  let good : Rat3 → Prop := fun F => (points (Bq F)).Nonempty ∧ closure (points (Bq F)) ⊆ points U
  let C : ℕ → Set S10.Wall := fun n => if good (e n).1 then
    {W | W.loop.trace ⊆ onSphere (Bq (e n).1)} ∩ spanningSets ((wallCampbell Q).map Prod.snd) (e n).2 else ∅
  have hC : ∀ n, MeasurableSet (C n) := by
    intro n
    by_cases h : good (e n).1
    · simp only [C, ite_eq_left h]
      exact (P209.measurableSet_inside _).inter (measurableSet_spanningSets _ _)
    · simp only [C, ite_eq_right h]; exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (disjointed C n) := fun n => MeasurableSet.disjointed hC n
  have hU : {W : S10.Wall | W.loop.trace ⊆ onSphere U} = ⋃ n, disjointed C n := by
    rw [iUnion_disjointed]
    ext W
    simp only [mem_iUnion]
    constructor
    · intro hW
      obtain ⟨F, h1, h2, h3⟩ := exists_inner hW
      obtain ⟨m, hm⟩ := mem_iUnion.1 (show W ∈ ⋃ m, spanningSets ((wallCampbell Q).map Prod.snd) m by
        rw [iUnion_spanningSets]; trivial)
      obtain ⟨n, hn⟩ := he (F, m)
      refine ⟨n, ?_⟩
      have hg : good (e n).1 := by rw [hn]; exact ⟨h1, h2⟩
      simp only [C, ite_eq_left hg]
      rw [hn]; exact ⟨h3, hm⟩
    · rintro ⟨n, hn⟩
      by_cases h : good (e n).1
      · simp only [C, ite_eq_left h] at hn
        exact hn.1.trans (image_mono (subset_closure.trans h.2))
      · simp only [C, ite_eq_right h] at hn; exact hn.elim
  have key : ∀ n, ∃ A : Kernel (LocalAuxiliaryField U) S10.Wall,
      ∀ᵐ J ∂auxiliaryLaw, (countedKernel K J).restrict (disjointed C n) = A (localField U J) := by
    intro n
    have hsub : disjointed C n ⊆ C n := disjointed_subset C n
    by_cases h : good (e n).1
    · have hCn : C n = {W | W.loop.trace ⊆ onSphere (Bq (e n).1)} ∩
          spanningSets ((wallCampbell Q).map Prod.snd) (e n).2 := by simp only [C, ite_eq_left h]
      refine window_local hQ hs hK h.1 (compact_closure_Bq _) h.2 (hDm n) ?_ fun W hW => ?_
      · rw [← Measure.map_apply measurable_snd (hDm n)]
        refine (measure_mono (hsub.trans ?_)).trans_lt (measure_spanningSets_lt_top _ (e n).2)
        rw [hCn]; exact inter_subset_right
      · have := hsub hW
        rw [hCn] at this
        exact this.1
    · have h0 : disjointed C n = ∅ := by
        refine subset_empty_iff.1 (hsub.trans ?_)
        simp only [C, ite_eq_right h, subset_refl]
      refine ⟨0, ae_of_all _ fun J => ?_⟩
      rw [h0, Measure.restrict_empty]; rfl
  choose A hA using key
  refine ⟨Kernel.sum A, ?_⟩
  filter_upwards [ae_all_iff.2 hA] with J hJ
  rw [hU, Measure.restrict_iUnion (disjoint_disjointed C) hDm, Kernel.sum_apply]
  congr 1
  funext n
  exact hJ n

end CriticalFK.P1180

#print axioms CriticalFK.P1180.Gap1_of
