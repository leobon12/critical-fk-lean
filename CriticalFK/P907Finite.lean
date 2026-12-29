import CriticalFK.P907Numbers
import CriticalFK.P798Plan
import CriticalFK.P348Seeds
import CriticalFK.P960Numbers
import CriticalFK.P658Probability
import CriticalFK.P483Words

/-! P907: the joint law of the numbers and of the word at the root of a finite fan, for every start window. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P907
open S48 P658 P798 F14

/-- Measures on a product with a countable factor. -/
theorem ext_slices {X C : Type} [MeasurableSpace X] [MeasurableSpace C] [Countable C] [DiscreteMeasurableSpace C] {μ ν : Measure (X × C)}
    (h : ∀ A, MeasurableSet A → ∀ l, μ (A ×ˢ {l}) = ν (A ×ˢ {l})) : μ = ν := by
  ext S hS
  have hs (l : C) : MeasurableSet ((fun x => (x, l)) ⁻¹' S) := measurable_prodMk_right hS
  have e : S = ⋃ l : C, ((fun x => (x, l)) ⁻¹' S) ×ˢ {l} := by
    ext ⟨x, l⟩; simp
  have hd : Pairwise (Function.onFun Disjoint fun l : C => ((fun x : X => (x, l)) ⁻¹' S) ×ˢ ({l} : Set C)) := by
    intro l l' hl
    refine Set.disjoint_left.2 fun p h1 h2 => hl ?_
    exact (mem_singleton_iff.1 h1.2).symm.trans (mem_singleton_iff.1 h2.2)
  rw [e, measure_iUnion hd fun l => (hs l).prod (measurableSet_singleton l), measure_iUnion hd fun l => (hs l).prod (measurableSet_singleton l)]
  exact tsum_congr fun l => h _ (hs l) l

/-- The law of the word at a split. -/
def wordMass (l : List Step) (b : S08.SideLengths) : ℝ≥0∞ := S08.peelingSequenceLaw b {s | stopWord s = l}

theorem split_ae {k : ℕ} {w : Window} (hk : 2 ≤ k) (hw : P657.ValidWindow k w) :
    ∀ᵐ x ∂fanLaw k, x.1.1 = k ∧ GoodNumbers k w (rootNumbers x) ∧ (rootRecord w x).1 = numberSplit k w (rootNumbers x) := by
  have h1 : ∀ᵐ z ∂(fanLaw k).map rootNumbers, GoodNumbers k w z := by
    rw [P657.rootNumbers_law (by omega : 0 < k)]; exact P960.good_ae hk hw
  filter_upwards [fanLaw_perimeter k, ae_of_ae_map P657.rootNumbers_measurable.aemeasurable h1] with x hx hg
  obtain ⟨⟨p, D⟩, u⟩ := x
  obtain rfl : p = k := hx
  exact ⟨rfl, hg, (P953.rootRecord_good ⟨p, D⟩ (by change 0 < p; omega) u w hw hg).1⟩

/-- **Given all numbers of the root, the word sees only the split.** -/
theorem finite_law {k : ℕ} {w : Window} (hk : 2 ≤ k) (hw : P657.ValidWindow k w) (hW : WordGivenNumbers k w) {A : Set Numbers}
    (hA : MeasurableSet A) (l : List Step) :
    fanLaw k {x | rootNumbers x ∈ A ∧ (rootRecord w x).2.1 = l} = ∫⁻ z in A, wordMass l (numberSplit k w z) ∂numbersLaw := by
  have := P163.countable_step
  have := P163.countable_lengths
  have hr := P798.rootRecord_measurable w
  have hN := P657.rootNumbers_measurable
  have hsl : MeasurableSet {x : FanInput | (rootRecord w x).2.1 = l} := hr.snd.fst (measurableSet_singleton l)
  have hsb (b : S08.SideLengths) : MeasurableSet {x : FanInput | (rootRecord w x).1 = b} := hr.fst (measurableSet_singleton b)
  have e : {x | rootNumbers x ∈ A ∧ (rootRecord w x).2.1 = l} =
      ⋃ b : S08.SideLengths, {x | rootNumbers x ∈ A ∧ (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} := by
    ext x; simp
  have hd : Pairwise (Function.onFun Disjoint fun b : S08.SideLengths =>
      {x | rootNumbers x ∈ A ∧ (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l}) := fun b b' hb =>
    Set.disjoint_left.2 fun x h1 h2 => hb (h1.2.1.symm.trans h2.2.1)
  have hs := numberSplit_measurable k w
  have hG : Measurable (wordMass l) := .of_discrete
  rw [e, measure_iUnion hd fun b => (hN hA).inter ((hsb b).inter hsl), ← lintegral_map hG hs, lintegral_countable']
  refine tsum_congr fun b => ?_
  rw [hW.2 A b l hA, mul_comm]
  change wordMass l b * _ = _
  congr 1
  rw [Measure.map_apply hs (measurableSet_singleton b), Measure.restrict_apply (hs (measurableSet_singleton b))]
  have h2 : fanLaw k {x | rootNumbers x ∈ A ∧ (rootRecord w x).1 = b} = fanLaw k (rootNumbers ⁻¹' (numberSplit k w ⁻¹' {b} ∩ A)) := by
    refine measure_congr ?_
    filter_upwards [split_ae hk hw] with x hx
    refine propext ⟨fun h => ⟨hx.2.2.symm.trans h.2, h.1⟩, fun h => ⟨h.2, hx.2.2.trans h.1⟩⟩
  rw [h2, ← Measure.map_apply hN ((hs (measurableSet_singleton b)).inter hA), P657.rootNumbers_law (by omega : 0 < k)]
  rfl

end CriticalFK.P907
#print axioms CriticalFK.P907.finite_law
