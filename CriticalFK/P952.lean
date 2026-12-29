import CriticalFK.P952Law
import CriticalFK.P952Start
import CriticalFK.P651Finite
import CriticalFK.P798Plan

/-! P952: the word of the physical route with a fixed source and a fixed relative target. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P952
open I01 S03 S08 S48 F14

theorem fibre_le {k i t : ℕ} (hi : i<k) (ht : 0<t) (htk : t<k) (D : Disk k) (w : List Step) :
    seedsLaw {u : Seeds | P798.fixedWord i t (⟨k,D⟩,u)=w} ≤
      tapeMass (P798.relativeSplit k t) ⟨k,(I01.reroot D i).getD D⟩ w := by
  obtain ⟨J,hJ,hJe⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨k,D⟩ (show 0<k by omega)).1
  obtain ⟨r,hr⟩ := P651.reroot_spec D i
  have h := word_le (y:=J.sample) (6*(J.index+1)+1) (startState (D:=⟨k,D⟩) J i t)
    (start_valid (D:=⟨k,D⟩) J hi ht htk) (P659.cap_located (D:=⟨k,D⟩) hJe)
    (start_fuel (D:=⟨k,D⟩) J) _ r (start_rooted (D:=⟨k,D⟩) J hi hr) w
  have hl : (startState (D:=⟨k,D⟩) J i t).frame.lengths=P798.relativeSplit k t :=
    frameAt_lengths _ (P656.boundary_length J.interior) hi ht htk
  rw [hl] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext u
  change P798.fixedWord i t (⟨k,D⟩,u)=w ↔ _
  simp only [P798.fixedWord,hJ]
  rfl

theorem word_atom_le {k i t : ℕ} (hi : i<k) (ht : 0<t) (htk : t<k) (w : List Step) :
    ((fanLaw k).map (P798.fixedWord i t)) {w} ≤ P480.stopLaw (P798.relativeSplit k t) {w} := by
  have : IsProbabilityMeasure seedLaw := P659.seed_probability
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have hm := P798.fixedWord_measurable i t (measurableSet_singleton w)
  have hb : (P798.relativeSplit k t).perimeter=k := P798.relativeSplit_perimeter ht htk
  have hav := tapeMass_average (P798.relativeSplit k t) w
  rw [hb] at hav
  refine le_trans ?_ hav
  rw [Measure.map_apply (P798.fixedWord_measurable i t) (measurableSet_singleton w),fanLaw,
    Measure.prod_apply hm,lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    P480.crit,lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  have hre : (criticalDisk k).map (fun D => (I01.reroot D i).getD D)=criticalDisk k :=
    P651.boltzmann_reroot k i _
  conv_rhs => rw [← hre]
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  exact lintegral_mono fun D => fibre_le hi ht htk D w

/-- The physical route with fixed source and relative target has the stopped word law. -/
theorem Gap1_of : CriticalFK.P798.Gap1 := by
  intro k hk i hi t ht htk
  have : IsProbabilityMeasure seedLaw := P659.seed_probability
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have : IsProbabilityMeasure (fanLaw k) :=
    inferInstanceAs (IsProbabilityMeasure ((P480.crit k).prod seedsLaw))
  have : IsProbabilityMeasure ((fanLaw k).map (P798.fixedWord i t)) := ⟨by
    rw [Measure.map_apply (P798.fixedWord_measurable i t) .univ,preimage_univ]
    exact measure_univ⟩
  refine Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun S _ => ?_)
  rw [← biUnion_of_singleton S,
    measure_biUnion S.to_countable (fun _ _ _ _ h => disjoint_singleton.mpr h)
      fun _ _ => measurableSet_singleton _,
    measure_biUnion S.to_countable (fun _ _ _ _ h => disjoint_singleton.mpr h)
      fun _ _ => measurableSet_singleton _]
  exact ENNReal.tsum_le_tsum fun w => word_atom_le hi ht htk w.1

end CriticalFK.P952

#print axioms CriticalFK.P952.Gap1_of
