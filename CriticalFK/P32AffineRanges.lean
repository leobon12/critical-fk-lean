import CriticalFK.P32HalfRanges
import CriticalFK.P32AffineCoding

/-! Fixed affine images of independent half-stable ranges avoid each other. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32

open MoT.Lev RangeCoding Passage

theorem half_ranges_affine {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {T₁ T₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsStableSub (1 / 2) c₁ T₁ P) (h₂ : IsStableSub (1 / 2) c₂ T₂ P)
    (hi : IndepFun (path T₁) (path T₂) P)
    (a b : ℝ) (reverse₁ reverse₂ : Bool) :
    ∀ᵐ ω ∂P,
      (fun x => a + if reverse₁ then -x else x) '' closure (range fun t => T₁ t ω) ∩
      (fun x => b + if reverse₂ then -x else x) '' closure (range fun t => T₂ t ω)
        ⊆ {x | x = a ∧ x = b} := by
  have hB : ∀ᵐ w : WienerPair ∂pairLaw,
      (observations (Real.sqrt 2) (fun t => (Time w.1 t : ℝ)),
       observations (Real.sqrt 2) (fun t => (Time w.2 t : ℝ)))
        ∈ affineGood a b reverse₁ reverse₂ := by
    have mf : MeasurePreserving Prod.fst pairLaw wiener := measurePreserving_fst
    have ms : MeasurePreserving Prod.snd pairLaw wiener := measurePreserving_snd
    filter_upwards [ae_pair_affine a b reverse₁ reverse₂,
      mf.quasiMeasurePreserving.ae first_passage_stable.cadlag,
      ms.quasiMeasurePreserving.ae first_passage_stable.cadlag] with w hw hc₁ hc₂
    change IsCadlag (fun t => (Time w.1 t : ℝ)) at hc₁
    change IsCadlag (fun t => (Time w.2 t : ℝ)) at hc₂
    rwa [mem_affineGood_iff, closure_observations (by positivity) hc₁,
      closure_observations (by positivity) hc₂]
  have ha := (RangeTransfer.pair_observations_law hc₁ hc₂ h₁ h₂ hi).symm.ae_mem_snd
    (measurableSet_affineGood a b reverse₁ reverse₂) hB
  filter_upwards [ha, h₁.cadlag, h₂.cadlag] with ω hω hd₁ hd₂
  rwa [mem_affineGood_iff, closure_observations hc₁ hd₁,
    closure_observations hc₂ hd₂] at hω

#print axioms half_ranges_affine

end CriticalFK.P32
