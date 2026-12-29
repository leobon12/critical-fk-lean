import CriticalFK.P960Root
import CriticalFK.P651

/-! P960: the fixed-route law integrated over the Boltzmann disk, at fixed root numbers. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P960
open I01 S48 P798

/-- A mixture of marked filling laws is the mixture over its own first marginal. -/
theorem factor {L : Measure (P800.Observation × P800.Fillings)} {M : Measure P800.Observation}
    (h : L = M.bind (P800.markedKernel Prod.fst)) :
    L = (L.map Prod.fst).bind (P800.markedKernel Prod.fst) := by
  have hk := P800.markedKernel_measurable (R := P800.Observation) (word := Prod.fst) measurable_fst
  have hm : L.map Prod.fst = M := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply measurable_fst hB,h,
      Measure.bind_apply (measurable_fst hB) hk.aemeasurable,← lintegral_indicator_one hB]
    refine lintegral_congr fun q => ?_
    rw [P800.markedKernel,Measure.map_apply measurable_prodMk_left (measurable_fst hB)]
    by_cases hq : q ∈ B
    · rw [show Prod.mk q ⁻¹' (Prod.fst ⁻¹' B) = (univ : Set P800.Fillings) by ext; simp [hq],
        measure_univ,Set.indicator_of_mem hq]
      rfl
    · rw [show Prod.mk q ⁻¹' (Prod.fst ⁻¹' B) = (∅ : Set P800.Fillings) by ext; simp [hq],
        measure_empty,Set.indicator_of_notMem hq]
  rw [hm]
  exact h

theorem canonicalSplit_perimeter {k s t : ℕ} (hs : s < k) (ht : t < k) (hst : s ≠ t) :
    (P800.canonicalSplit k s t).perimeter = k := by
  have hm : 0 < (s + k - t % k) % k ∧ (s + k - t % k) % k < k := by
    refine ⟨?_,Nat.mod_lt _ (by omega)⟩
    rw [Nat.mod_eq_of_lt ht]
    rcases lt_or_gt_of_ne hst with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show s + k - t = (s - t) + k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [P800.canonicalSplit,frameAt,S08.SlotFrame.lengths,List.length_reverse,List.length_drop,
    List.length_take,List.length_rotate,List.length_range,S08.SideLengths.perimeter]
  omega

theorem glue_measurable (k s t : ℕ) : Measurable
    (fun p : Numbers × (List F14.Step × P800.Fillings) => glue k s t p.1 p.2) :=
  ((measurable_const.prodMk measurable_snd.fst).prodMk measurable_fst).prodMk measurable_snd.snd

/-- The law of the observation at fixed root numbers. -/
def cell (b : S08.SideLengths) (z : Numbers) : Measure P800.Observation :=
  (P480.stopLaw b).map (fun l => ((b,l),z))

theorem cell_measurable (b : S08.SideLengths) : Measurable (cell b) := by
  have he : cell b = fun z => ((P480.stopLaw b).map (Prod.mk b)).map (fun q => (q,z)) := by
    funext z
    have hq : Measurable (fun q : P657.Word => (q,z)) := measurable_id.prodMk measurable_const
    rw [cell,Measure.map_map hq measurable_prodMk_left]
    rfl
  rw [he]
  have : IsProbabilityMeasure ((P480.stopLaw b).map (Prod.mk b)) := ⟨by
    rw [Measure.map_apply measurable_prodMk_left .univ,preimage_univ]; exact measure_univ⟩
  exact Measurable.map_prodMk_right

theorem route_mix (h : P800.PhysicalRouteLaw) {k s t : ℕ} (hk : 2 ≤ k) (hs : s < k) (ht : t < k)
    (hst : s ≠ t) (z : Numbers) {A : Set (P800.Observation × P800.Fillings)} (hA : MeasurableSet A) :
    ∫⁻ D, seedsLaw {u | glue k s t z (P800.routeReadout ⟨k,D⟩ s t u) ∈ A} ∂S03.criticalDisk k =
      ∫⁻ q, P800.markedKernel Prod.fst q A ∂cell (P800.canonicalSplit k s t) z := by
  have hp := canonicalSplit_perimeter hs ht hst
  have hl := h k hk
  have hglue : Measurable (glue k s t z) := (glue_measurable k s t).comp measurable_prodMk_left
  have hC : MeasurableSet (glue k s t z ⁻¹' A) := hglue hA
  set b := P800.canonicalSplit k s t with hb
  let g : S03.Disk k → ℝ≥0∞ := fun E =>
    P480.seqLaw {v | P800.detachedEx b (⟨k,E⟩,v) ∈ glue k s t z ⁻¹' A}
  have h1 (D : S03.Disk k) : seedsLaw {u | glue k s t z (P800.routeReadout ⟨k,D⟩ s t u) ∈ A} =
      g ((reroot D s).getD D) := by
    have hm : Measurable (fun v => P800.detachedEx (P800.canonicalSplit k s t)
        (P800.rerootF ⟨k,D⟩ s,v)) :=
      (P800.detachedEx_measurable _).comp measurable_prodMk_left
    have h2 := Measure.map_apply (μ := seedsLaw) (P800.routeReadout_measurable ⟨k,D⟩ s t) hC
    rw [hl D s t hs ht hst,Measure.map_apply hm hC] at h2
    exact h2.symm
  have hd := P800.core_detached b
  rw [hp] at hd
  have hkm := P800.markedKernel_measurable (R := P800.Observation) (word := Prod.fst) measurable_fst
  calc
    _ = ∫⁻ D, g ((reroot D s).getD D) ∂S03.criticalDisk k := lintegral_congr h1
    _ = ∫⁻ D, g D ∂S03.criticalDisk k := by
      conv_rhs => rw [← P651.RootsFree_of.1 k s]
      rw [lintegral_map (measurable_of_countable g) (measurable_of_countable _)]
    _ = P480.sampleLaw k (P800.detachedEx b ⁻¹' (glue k s t z ⁻¹' A)) := by
      have hm := P800.detachedEx_measurable b hC
      rw [P480.sampleLaw,Measure.prod_apply hm,P480.crit,
        lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
      rfl
    _ = ∫⁻ l, (P800.childLaw (b,l)).map (Prod.mk l) (glue k s t z ⁻¹' A) ∂P480.stopLaw b := by
      rw [← Measure.map_apply (P800.detachedEx_measurable b) hC,hd,
        Measure.bind_apply hC (measurable_of_countable _).aemeasurable]
    _ = _ := by
      rw [cell,lintegral_map (f := fun q => P800.markedKernel Prod.fst q A)
        ((Measure.measurable_coe hA).comp hkm) (measurable_of_countable _)]
      refine lintegral_congr fun l => ?_
      rw [P800.markedKernel,Measure.map_apply measurable_prodMk_left hC,
        Measure.map_apply measurable_prodMk_left hA]
      rfl

end CriticalFK.P960

#print axioms CriticalFK.P960.factor
#print axioms CriticalFK.P960.route_mix
