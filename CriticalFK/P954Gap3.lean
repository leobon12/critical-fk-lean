import CriticalFK.P954Main
import CriticalFK.P954Word

/-! P954: the numerical first-hit law is the conditioned split law. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P954
open I01 S48 P657 P798

theorem relativeSplit_inj {k s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : relativeSplit k s = relativeSplit k t) : s = t := by
  have := congrArg S08.SideLengths.left h
  simp only [relativeSplit] at this
  omega

theorem splitOf_eq {k : ℕ} (hk : 2 ≤ k) (u : unitInterval) :
    splitOf k u = relativeSplit k ((splitOf k u).left+1) := by
  simp only [splitOf,relativeSplit,S08.SideLengths.mk.injEq]
  omega

theorem splitOf_eligible {k w} (u : unitInterval) :
    Eligible k w ((splitOf k u).left+1) ↔
      (w.getD (0,k)).1 ≤ (splitOf k u).left+1 ∧ (splitOf k u).left+1 < (w.getD (0,k)).2 := by
  simp [Eligible]

theorem target_law {k w} (hk : 2 ≤ k) (hw : ValidWindow k w) :
    wordLaw k (targetIn k w) = (eligibles k w).card * ENNReal.ofReal (1/(k-1 : ℕ)) := by
  refine (wordLaw_fst k {b | (w.getD (0,k)).1 ≤ b.left+1 ∧ b.left+1 < (w.getD (0,k)).2}).trans ?_
  have h : {u | splitOf k u ∈ {b : S08.SideLengths |
        (w.getD (0,k)).1 ≤ b.left+1 ∧ b.left+1 < (w.getD (0,k)).2}} =
      ⋃ t ∈ eligibles k w, {u | splitOf k u = relativeSplit k t} := by
    ext u
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,mem_eligibles hw,exists_prop]
    rw [← splitOf_eligible]
    constructor
    · exact fun h => ⟨_,h,splitOf_eq hk u⟩
    · rintro ⟨t,ht,he⟩
      rwa [relativeSplit_inj (by omega) ht.1 ((splitOf_eq hk u).symm.trans he)]
  rw [splitLaw_apply,h,measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun t ht => split_law ((mem_eligibles hw).1 ht).1
      (eligible_lt hw ((mem_eligibles hw).1 ht))]
    simp
  · intro a ha b hb hab
    exact Set.disjoint_left.2 fun u h h' => hab (relativeSplit_inj
      ((mem_eligibles hw).1 ha).1 ((mem_eligibles hw).1 hb).1 (h.symm.trans h'))
  · intro t _
    exact splitOf_measurable k (measurableSet_singleton _)

theorem Gap3_of : CriticalFK.P798.Gap3 := by
  intro k hk w hw
  refine ⟨good_ae hk hw,fun b l => ?_⟩
  have hT : MeasurableSet (targetIn k w) := (Set.to_countable _).measurableSet
  rw [ProbabilityTheory.cond_apply hT]
  by_cases hb : ∃ t, Eligible k w t ∧ b = relativeSplit k t
  · obtain ⟨t,ht,rfl⟩ := hb
    have hi : targetIn k w ∩ {(relativeSplit k t,l)} = {(relativeSplit k t,l)} := by
      refine Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 ?_)
      have h := ht
      simp only [Eligible] at h
      change _ ≤ t-1+1 ∧ t-1+1 < _
      omega
    have hc : numbersLaw (numberCell k w univ (relativeSplit k t)) =
        numbersLaw {z | firstSlot k w z = t} := by
      refine measure_congr ?_
      filter_upwards [good_ae hk hw] with z hz
      refine propext ⟨fun h => relativeSplit_inj hz.2.1 ht.1 h.2,fun h => ⟨trivial,?_⟩⟩
      exact congrArg (relativeSplit k) (show firstSlot k w z = t from h)
    rw [hi,wordLaw_atom,hc,firstSlot_law hk hw ht,target_law hk hw,splitLaw_apply]
    simp only [Set.mem_singleton_iff]
    rw [split_law ht.1 (eligible_lt hw ht),← mul_assoc,
      uniform_cancel (eligibles_ne hk hw) (by omega)]
  · have h0 : numbersLaw (numberCell k w univ b) = 0 := by
      refine measure_mono_null (t := {z | ¬ ∃ j, Eligible k w (slot k (z.2 j))}) ?_ (ae_hit hk hw)
      exact fun z hz h => hb ⟨_,firstSlot_eligible h,hz.2.symm⟩
    have h1 : wordLaw k (targetIn k w ∩ {(b,l)}) = 0 := by
      by_cases hm : (b,l) ∈ targetIn k w
      · refine measure_mono_null Set.inter_subset_right ?_
        have he : {u | splitOf k u ∈ ({b} : Set S08.SideLengths)} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun u hu => hb ?_
          obtain rfl : splitOf k u = b := hu
          exact ⟨_,(splitOf_eligible u).2 hm,splitOf_eq hk u⟩
        rw [wordLaw_atom,splitLaw_apply,he,measure_empty,zero_mul]
      · rw [Set.inter_singleton_eq_empty.2 hm,measure_empty]
    rw [h0,h1,zero_mul,mul_zero]

end CriticalFK.P954

#print axioms CriticalFK.P954.Gap3_of
