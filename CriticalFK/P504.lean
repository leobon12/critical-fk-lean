import CriticalFK.P504Access
import CriticalFK.P504Decode
import CriticalFK.P504Volume
import CriticalFK.P504TreeLaw
import CriticalFK.P386Tree
import CriticalFK.P386Domination

/-! P504: Definition 10.2, Lemmas 10.3 and 10.4 for the fixed disk reader, no hypotheses. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P504
open I01 F14 S19

theorem tape_pathwise (p : ℕ) (x : S03.Disk p × (ℕ → Bool)) :
    let R := diskRealization p
    (R.code x).WellFormed ∧ (R.code x).perimeter = p ∧
    (R.code x).volume = S03.diskVolume x.1 ∧
    (ringSides (R.code x)).length = S03.diskLoops x.1 ∧
    (∀ i : Fin (ringSides (R.code x)).length,
      (ringSides (R.code x))[i] = if x.2 i then .right else .left) ∧
    BalancedTree segmentBudget (R.recursion x) ∧ (R.recursion x).perimeter = p ∧
    (R.fillings x).1 = children p (balancedSegment (R.code x)).word ∧
    exposedVolume (balancedSegment (R.code x)).word + fillingVolume (R.fillings x) =
      S03.diskVolume x.1 ∧ treeExposed (R.recursion x) = S03.diskVolume x.1 ∧
    (∀ a, (codeAt a (R.code x)).map DiskCode.perimeter =
      (nodeAt a (R.recursion x)).map RecursionTree.perimeter) ∧
    (∀ a, (codeAt a (R.code x)).map (fun d => (balancedSegment d).word) =
      (nodeAt a (R.recursion x)).map (fun t => match t with | .node _ w _ => w)) := by
  have hx : Encodes x.1 x.2 (diskCode x.1 x.2) := P503.DiskEncoding_of.1 p x.1 x.2
  dsimp only [diskRealization]
  let c := diskCode x.1 x.2
  change Encodes x.1 x.2 c at hx
  obtain ⟨hw, hr, hc⟩ := hx
  have hp : c.perimeter = p := P503.represents_perimeter hr
  obtain ⟨hv, hl⟩ := P503.represents_stats c hr
  have hf := run_segment_fillings c.perimeter (segmentBudget c.perimeter) c hw
  refine ⟨hw, hp, hv, hl, hc, recursion_balanced c hw, hp, ?_, ?_, ?_, fun a => ?_, fun a => ?_⟩
  · have h1 := run_segment_children c.perimeter (segmentBudget c.perimeter) c hw
    exact ((decoded_perimeters _ hf).trans h1).trans
      (congrArg (fun q => children q (balancedSegment c).word) hp)
  · rw [decoded_volume _ hf, word_volume]; exact hv
  · rw [recursion_volume c hw]; exact congrArg _ hv
  · rw [recursion_address a c hw, Option.map_map]; rfl
  · rw [recursion_address a c hw, Option.map_map]; rfl

theorem word_law (p : ℕ) : (diskRealization p).law.map
    (fun x => (balancedSegment ((diskRealization p).code x)).word) = wordLaw p := by
  have hm : Measurable fun x : S03.Disk p × (ℕ → Bool) =>
      (balancedSegment (diskCode x.1 x.2)).word :=
    (measurable_of_countable fun d : DiskCode => (balancedSegment d).word).comp
      (code_measurable P503.DiskEncoding_of p)
  refine Measure.ext_of_singleton fun w => ?_
  change (diskLaw p).map (fun x => (balancedSegment (diskCode x.1 x.2)).word) {w} = _
  rw [Measure.map_apply hm (measurableSet_singleton w), wordLaw,
    Measure.sum_smul_dirac_singleton, ← word_mass]
  refine (code_event p {d | (balancedSegment d).word = w}).trans (tsum_congr fun d => ?_)
  by_cases h : (balancedSegment d).word = w <;> simp [h]

theorem recursion_law (p : ℕ) :
    (diskRealization p).law.map (diskRealization p).recursion = treeLaw p := by
  have : Countable RecursionTree := P386.TreeCodeCountable_of
  refine Measure.ext_of_singleton fun t => ?_
  rw [Measure.map_apply (realization_measurable P503.DiskEncoding_of p).2.1
    (measurableSet_singleton t), treeLaw, Measure.sum_smul_dirac_singleton, ← tree_mass]
  exact code_event p {d | diskRecursion d = t}

/-- Definition 10.2 for the fixed reader. -/
theorem D10_2_of : CriticalFK.I01.D10_2 := fun p =>
  have h := realization_measurable P503.DiskEncoding_of p
  ⟨h.1, h.2.1, h.2.2, fair_directions p, ae_of_all _ (tape_pathwise p),
    word_law p, recursion_law p⟩

/-- Given the word, the fillings are independent critical disks. -/
theorem StoppedFreshness_of : CriticalFK.I01.StoppedFreshness := by
  refine ⟨fun p _ => ?_, fun p _ w _ => ?_, fun p hp w C hC => ?_⟩
  · rw [← word_law p]
    have hm : Measurable fun x => (balancedSegment ((diskRealization p).code x)).word :=
      (measurable_of_countable fun d : DiskCode => (balancedSegment d).word).comp
        (code_measurable P503.DiskEncoding_of p)
    have : IsProbabilityMeasure (diskRealization p).law := disk_probability p
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  · have : ∀ i : Fin (children p w).length,
        IsProbabilityMeasure (S03.criticalDisk (children p w)[i]) :=
      fun i => P397.disk_probability _
    rw [freshFillings]
    infer_instance
  · rw [← decoded_law (children p w) hC,
      ← segment_event hp w fun ds => if decodedFillings ds ∈ C then 1 else 0]
    refine (code_event p {d | (balancedSegment d).word = w ∧
      decodedFillings (balancedSegment d).fillings ∈ C}).trans (tsum_congr fun d => ?_)
    by_cases h1 : (balancedSegment d).word = w <;>
      by_cases h2 : decodedFillings (balancedSegment d).fillings ∈ C <;> simp [h1, h2]

theorem L10_3_of : CriticalFK.I01.L10_3 := I01.L10_3_of D10_2_of AncestralAccess_of

theorem L10_4_of : CriticalFK.I01.L10_4 :=
  I01.L10_4_of D10_2_of P386.StoppedDomination_of StoppedFreshness_of

#print axioms D10_2_of
#print axioms StoppedFreshness_of
#print axioms AncestralAccess_of
#print axioms L10_3_of
#print axioms L10_4_of
end CriticalFK.P504
