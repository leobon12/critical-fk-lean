import CriticalFK.P798Interfaces
import CriticalFK.P657Plan

/-! P798: independent obligations for the root word and full root-number law. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P798
open I01 S48 P657

/-- Fixed-source, fixed-relative-target word law. Prove fresh component queries
using P659.face_physical_side (P659FaceCoins), P659.cut_component_inside
(P659Components), and P659.seeds_reindex (P659Seeds). Compare with P480.Full
using P656.assemble (P656Assemble); the existential tape alone is insufficient.
Integrate with P480.core (P480Core), and reroot the source using
P651.boltzmann_reroot (P651Finite). P798.fixedWord_measurable handles the readout. -/
def Gap1 : Prop :=
  ∀ k, 2 ≤ k → ∀ i, i < k → ∀ t, 0 < t → t < k →
    (fanLaw k).map (fixedWord i t) = P480.stopLaw (relativeSplit k t)

/-- Disintegrate over the complete source number and target list, retaining a
fixed physical-route kernel. Use P657.numbersAt_law (P657Root),
P348.infinitePi_reindex (P348Seeds), P481.CapSphere_of (P481Cap), and the
boundary rotation identities of P656Initial. The root numbers occupy lanes
1 and 2, while fixedWord only reads lane 0. P798's measurable readouts cover
all junk values. The supplied ae hypothesis removes failed first hits. -/
def Gap2 : Prop :=
  ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
    (∀ᵐ z ∂numbersLaw, GoodNumbers k w z) →
    ∀ (A : Set Numbers) (b : S08.SideLengths) (l : List F14.Step), MeasurableSet A →
      fanLaw k {x | rootNumbers x ∈ A ∧ (rootRecord w x).1 = b} =
        numbersLaw (numberCell k w A b) ∧
      fanLaw k {x | rootNumbers x ∈ A ∧ (rootRecord w x).1 = b ∧
          (rootRecord w x).2.1 = l} =
        ∫⁻ z in numberCell k w A b,
          ((fanLaw k).map (fixedWord (sourceSlot k w z) (firstSlot k w z))) {l}
          ∂numbersLaw

/-- Pure first-hit calculation on independent uniforms. A slot is uniform on
range k; the first eligible nonzero slot is uniform on the eligible set.
ValidWindow makes that set nonempty, also for k=2 and windows containing 0.
Sum the geometric first-hit masses, then use the definition of wordLaw
(S48DefsFinite), splitOf, and P480.stopLaw (P480Stop) for the conditional atom.
P798.firstSlot_measurable and numberCell_measurable (P798Interfaces) apply. -/
def Gap3 : Prop :=
  ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
    (∀ᵐ z ∂numbersLaw, GoodNumbers k w z) ∧
    ∀ (b : S08.SideLengths) (l : List F14.Step),
      numbersLaw (numberCell k w univ b) * P480.stopLaw b {l} =
        ProbabilityTheory.cond (wordLaw k) (targetIn k w) {(b,l)}

theorem stopLaw_singleton (b : S08.SideLengths) (l : List F14.Step) :
    P480.stopLaw b {l} = S08.peelingSequenceLaw b {s | stopWord s = l} := by
  exact Measure.map_apply P480.stopWord_measurable (measurableSet_singleton l)

theorem wordGivenNumbers_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (k : ℕ) (hk : 2 ≤ k) (w) (hw : ValidWindow k w) : WordGivenNumbers k w := by
  refine ⟨rootNumbers_law (by omega), ?_⟩
  intro A b l hA
  have hg := (h3 k hk w hw).1
  obtain ⟨hs,hl⟩ := h2 k hk w hw hg A b l hA
  rw [hl,hs,← stopLaw_singleton]
  have he : ∀ᵐ z ∂numbersLaw.restrict (numberCell k w A b),
      ((fanLaw k).map (fixedWord (sourceSlot k w z) (firstSlot k w z))) {l} =
        P480.stopLaw b {l} := by
    filter_upwards [ae_restrict_of_ae hg,
      ae_restrict_mem (numberCell_measurable k w hA b)] with z hz hc
    rw [h1 k hk _ hz.1 _ hz.2.1 hz.2.2]
    have hb : relativeSplit k (firstSlot k w z) = b := hc.2
    rw [hb]
  rw [lintegral_congr_ae he,lintegral_const,Measure.restrict_apply_univ,mul_comm]

theorem rootWordLaw_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (k : ℕ) (hk : 2 ≤ k) (w) (hw : ValidWindow k w) :
    (fanLaw k).map (fun x => ((rootRecord w x).1,(rootRecord w x).2.1)) =
      ProbabilityTheory.cond (wordLaw k) (targetIn k w) := by
  have hn := wordGivenNumbers_plan h1 h2 h3 k hk w hw
  have hg := (h3 k hk w hw).1
  apply Measure.ext_of_singleton
  rintro ⟨b,l⟩
  rw [Measure.map_apply ((rootRecord_measurable w).fst.prodMk
    (rootRecord_measurable w).snd.fst) (measurableSet_singleton (b,l))]
  have hc := hn.2 univ b l MeasurableSet.univ
  have hs := (h2 k hk w hw hg univ b l MeasurableSet.univ).1
  simp only [Set.mem_univ,true_and] at hc hs
  have he : (fun x => ((rootRecord w x).1,(rootRecord w x).2.1)) ⁻¹' {(b,l)} =
      {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,Set.mem_ofPred_eq]
  rw [he,hc,hs,← stopLaw_singleton]
  exact (h3 k hk w hw).2 b l

/-- The requested proposition, conditional only on the three independent gaps. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P657.Gap1 := by
  refine ⟨rootRecord_measurable,fun k hk w hw => ?_⟩
  exact ⟨wordGivenNumbers_plan h1 h2 h3 k hk w hw,
    rootWordLaw_plan h1 h2 h3 k hk w hw⟩

end CriticalFK.P798

#print axioms CriticalFK.P798.Gap1_plan
