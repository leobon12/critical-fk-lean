import CriticalFK.P32PassageStable

/-! Independent Brownian first-passage ranges avoid one another. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.Passage

open MoT.Lev MoT.Pf.S22_G5a MoT.Pf.S01_E5

abbrev WienerPair := C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)
abbrev pairLaw : Measure WienerPair := wiener.prod wiener

lemma brownian_pair : BMPair (fun t (w : WienerPair) => w.1 t)
    (fun t (w : WienerPair) => w.2 t) pairLaw where
  pre₁ := ⟨fun I => (brownian.toIsPreBrownianReal.hasLaw I).comp
    measurePreserving_fst.hasLaw⟩
  pre₂ := ⟨fun I => (brownian.toIsPreBrownianReal.hasLaw I).comp
    measurePreserving_snd.hasLaw⟩
  meas₁ t := (ContinuousMap.measurable_eval t).comp measurable_fst
  meas₂ t := (ContinuousMap.measurable_eval t).comp measurable_snd
  cont₁ w := w.1.continuous
  cont₂ w := w.2.continuous
  indep := indepFun_prod (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)
    (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)

lemma closure_coe_range (x : ℝ≥0 → ℝ≥0) :
    closure (range fun t => (x t : ℝ)) = NNReal.toReal '' closure (range x) := by
  rw [← NNReal.isometry_coe.isClosedEmbedding.closure_image_eq, ← range_comp]
  rfl

theorem ae_pair_range_intersection :
    ∀ᵐ w : WienerPair ∂pairLaw,
      closure (range fun a => (Time w.1 a : ℝ)) ∩
        closure (range fun a => (Time w.2 a : ℝ)) = {0} := by
  have mf : MeasurePreserving Prod.fst pairLaw wiener := measurePreserving_fst
  have ms : MeasurePreserving Prod.snd pairLaw wiener := measurePreserving_snd
  have h₁ := mf.quasiMeasurePreserving.ae ae_range_subset_records
  have h₂ := ms.quasiMeasurePreserving.ae ae_range_subset_records
  have z₁ := mf.quasiMeasurePreserving.ae time_zero_ae
  have z₂ := ms.quasiMeasurePreserving.ae time_zero_ae
  filter_upwards [h₁, h₂, z₁, z₂,
    BrownianRecords.ae_recordTimes_intersection brownian_pair] with w h₁ h₂ z₁ z₂ hi
  apply subset_antisymm
  · rintro z ⟨hz₁, hz₂⟩
    rw [closure_coe_range] at hz₁ hz₂
    rcases hz₁ with ⟨u, hu, rfl⟩
    rcases hz₂ with ⟨v, hv, huv⟩
    have huv : v = u := NNReal.coe_injective huv
    subst v
    have : u ∈ ({0} : Set ℝ≥0) := hi ▸ ⟨h₁ hu, h₂ hv⟩
    simpa using this
  · rintro z rfl
    exact ⟨subset_closure ⟨0, by simp [z₁]⟩,
      subset_closure ⟨0, by simp [z₂]⟩⟩

#print axioms ae_pair_range_intersection

end CriticalFK.P32.Passage
