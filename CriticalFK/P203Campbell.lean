import CriticalFK.P203Kernels

/-! Sigma-finiteness of the full counting samples. The windows retain the
system and a slot index, so this does not imply sigma-finiteness of the loop
marginal. The latter is a separate geometric intensity obligation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open CriticalFK.S10

def wallSlotGraph (n : ℕ) : Set PalmSample := {x | x.1.2 n = some x.2}

theorem measurableSet_wallSlotGraph (n : ℕ) : MeasurableSet (wallSlotGraph n) := by
  let := P206.wall_standardBorel
  have hsome : Measurable (some : S10.Wall → Option S10.Wall) := by
    refine measurable_generateFrom fun A hA => ?_
    rcases hA with rfl | ⟨B, hB, rfl⟩
    · have he : (some : S10.Wall → Option S10.Wall) ⁻¹' {none} = ∅ := by
        ext W
        simp
      rw [he]
      exact MeasurableSet.empty
    · rwa [(Option.some_injective S10.Wall).preimage_image]
  exact measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst.snd)
    (hsome.comp measurable_snd)

theorem occupied_selectedWall {S : WallSystem} {n : ℕ} (h : (S n).isSome) :
    S n = some (selectedWall S n) := by
  cases he : S n with
  | none => simp [he] at h
  | some W => simp [selectedWall, he]

/-- A slot graph has mass at most one under a probability law on lists
without repeated loops. The sample retains the entire list in this statement. -/
theorem wallCampbell_slot_le_one {p : Bool} {Q : Measure WallSample}
    [IsProbabilityMeasure Q] (hQ : ∀ᵐ x ∂Q, ValidSystem p x.2) (n : ℕ) :
    wallCampbell Q (wallSlotGraph n) ≤ 1 := by
  have hg (j : ℕ) : Measurable (fun x : WallSample => (x, selectedWall x.2 j)) :=
    measurable_id.prodMk ((measurable_selectedWall j).comp measurable_snd)
  rw [wallCampbell, Measure.sum_apply _ (measurableSet_wallSlotGraph n)]
  rw [tsum_eq_single n]
  · rw [Measure.map_apply (hg n) (measurableSet_wallSlotGraph n),
      Measure.restrict_apply ((measurableSet_wallSlotGraph n).preimage (hg n))]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · intro j hj
    rw [Measure.map_apply (hg j) (measurableSet_wallSlotGraph n),
      Measure.restrict_apply ((measurableSet_wallSlotGraph n).preimage (hg j))]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hQ] with x hx hmem
    have hn : x.2 n = some (selectedWall x.2 j) := hmem.1
    have hj' : x.2 j = some (selectedWall x.2 j) := occupied_selectedWall hmem.2
    exact hj (hx.2.1 j n _ _ hj' hn rfl)

theorem wallCampbell_off_slots (Q : Measure WallSample) :
    wallCampbell Q (⋃ n, wallSlotGraph n)ᶜ = 0 := by
  have hg (j : ℕ) : Measurable (fun x : WallSample => (x, selectedWall x.2 j)) :=
    measurable_id.prodMk ((measurable_selectedWall j).comp measurable_snd)
  have hU : MeasurableSet (⋃ n, wallSlotGraph n)ᶜ :=
    (MeasurableSet.iUnion measurableSet_wallSlotGraph).compl
  rw [wallCampbell, Measure.sum_apply _ hU]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [Measure.map_apply (hg j) hU, Measure.restrict_apply (hU.preimage (hg j))]
  have he : (fun x : WallSample => (x, selectedWall x.2 j)) ⁻¹'
      (⋃ n, wallSlotGraph n)ᶜ ∩ {x | (x.2 j).isSome} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hslot⟩
    exact hx (mem_iUnion.mpr ⟨j, occupied_selectedWall hslot⟩)
  rw [he, measure_empty]

theorem wallCampbell_sigmaFinite {p : Bool} {Q : Measure WallSample}
    [IsProbabilityMeasure Q] (hQ : ∀ᵐ x ∂Q, ValidSystem p x.2) :
    SigmaFinite (wallCampbell Q) := by
  let Z : Set PalmSample := (⋃ n, wallSlotGraph n)ᶜ
  let s : ℕ → Set PalmSample := fun n => Z ∪ wallSlotGraph n
  have hfinite (n : ℕ) : wallCampbell Q (s n) < ∞ := by
    apply lt_of_le_of_lt (measure_union_le _ _)
    have hZ : wallCampbell Q Z = 0 := wallCampbell_off_slots Q
    rw [hZ, zero_add]
    exact (wallCampbell_slot_le_one hQ n).trans_lt (by norm_num)
  have hspan : (⋃ n, s n) = univ := by
    have he : (⋃ n, s n) = Z ∪ ⋃ n, wallSlotGraph n := by
      ext x
      simp only [s, mem_iUnion, mem_union, exists_or, exists_const]
    rw [he]
    exact compl_union_self _
  exact (show (wallCampbell Q).FiniteSpanningSetsIn univ from
    ⟨s, fun _ => mem_univ _, hfinite, hspan⟩).sigmaFinite

end CriticalFK.P203
