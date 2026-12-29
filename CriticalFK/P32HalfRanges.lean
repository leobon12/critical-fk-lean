import CriticalFK.P32PassagePair
import CriticalFK.P32RangeCoding
import Mathlib.Probability.IdentDistribIndep

/-! Independent half-stable ranges have just their starting point in common. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32

namespace RangeTransfer

open MoT.Lev Passage RangeCoding

lemma law_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [MeasurableSpace E] {f : Ω → E} (hf : AEMeasurable f P) :
    IdentDistrib f (fun w : Ω × Ω => f w.1) P (P.prod P) := by
  have hi : IdentDistrib id Prod.fst P (P.prod P) :=
    HasLaw.id.identDistrib measurePreserving_fst.hasLaw
  exact hi.comp_of_aemeasurable (by simpa using hf)

lemma law_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [MeasurableSpace E] {f : Ω → E} (hf : AEMeasurable f P) :
    IdentDistrib f (fun w : Ω × Ω => f w.2) P (P.prod P) := by
  have hi : IdentDistrib id Prod.snd P (P.prod P) :=
    HasLaw.id.identDistrib measurePreserving_snd.hasLaw
  exact hi.comp_of_aemeasurable (by simpa using hf)

lemma pair_observations_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {T₁ T₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsStableSub (1 / 2) c₁ T₁ P)
    (h₂ : IsStableSub (1 / 2) c₂ T₂ P) (hi : IndepFun (path T₁) (path T₂) P) :
    IdentDistrib
      (fun ω => (observations c₁ (path T₁ ω), observations c₂ (path T₂ ω)))
      (fun w : WienerPair =>
        (observations (Real.sqrt 2) (fun a => (Time w.1 a : ℝ)),
         observations (Real.sqrt 2) (fun a => (Time w.2 a : ℝ)))) P pairLaw := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hl₁ := StableLaw.normalized_observations_law hc₁ hs h₁ first_passage_stable
    MoT.Pf.S02_B3b.dd
  have hl₂ := StableLaw.normalized_observations_law hc₂ hs h₂ first_passage_stable
    MoT.Pf.S02_B3b.dd
  have m := hl₁.aemeasurable_snd
  exact (hl₁.trans (law_fst m)).prodMk (hl₂.trans (law_snd m))
    (hi.comp (measurable_observations _) (measurable_observations _))
    (indepFun_prod₀ m m)

lemma ae_avoidsPositive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {T₁ T₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsStableSub (1 / 2) c₁ T₁ P)
    (h₂ : IsStableSub (1 / 2) c₂ T₂ P) (hi : IndepFun (path T₁) (path T₂) P) :
    ∀ᵐ ω ∂P, (observations c₁ (path T₁ ω), observations c₂ (path T₂ ω))
      ∈ avoidsPositive := by
  apply (pair_observations_law hc₁ hc₂ h₁ h₂ hi).symm.ae_mem_snd
    measurableSet_avoidsPositive
  have mf : MeasurePreserving Prod.fst pairLaw wiener := measurePreserving_fst
  have ms : MeasurePreserving Prod.snd pairLaw wiener := measurePreserving_snd
  filter_upwards [ae_pair_range_intersection,
    mf.quasiMeasurePreserving.ae first_passage_stable.cadlag,
    ms.quasiMeasurePreserving.ae first_passage_stable.cadlag] with w hw hc₁ hc₂
  change IsCadlag (fun a => (Time w.1 a : ℝ)) at hc₁
  change IsCadlag (fun a => (Time w.2 a : ℝ)) at hc₂
  rw [mem_avoidsPositive_iff, closure_observations (by positivity) hc₁,
    closure_observations (by positivity) hc₂, hw]
  intro z hz
  exact (mem_singleton_iff.1 hz).le

end RangeTransfer

open MoT.Lev RangeCoding

theorem half_ranges_intersection {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {T₁ T₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsStableSub (1 / 2) c₁ T₁ P) (h₂ : IsStableSub (1 / 2) c₂ T₂ P)
    (hi : IndepFun (path T₁) (path T₂) P) :
    ∀ᵐ ω ∂P, closure (range fun t => T₁ t ω) ∩ closure (range fun t => T₂ t ω) = {0} := by
  filter_upwards [RangeTransfer.ae_avoidsPositive hc₁ hc₂ h₁ h₂ hi,
    h₁.cadlag, h₂.cadlag, StableLaw.nonneg h₁, h₁.zero, h₂.zero]
    with ω ha hcad₁ hcad₂ hn hz₁ hz₂
  rw [mem_avoidsPositive_iff, closure_observations hc₁ hcad₁,
    closure_observations hc₂ hcad₂] at ha
  have hnonneg : closure (range fun t => T₁ t ω) ⊆ Ici (0 : ℝ) :=
    closure_minimal (by rintro _ ⟨t, rfl⟩; exact hn t) isClosed_Ici
  apply subset_antisymm
  · intro z hz
    exact le_antisymm (ha z hz) (hnonneg hz.1)
  · rintro z rfl
    exact ⟨subset_closure ⟨0, hz₁⟩, subset_closure ⟨0, hz₂⟩⟩

#print axioms half_ranges_intersection

end CriticalFK.P32
