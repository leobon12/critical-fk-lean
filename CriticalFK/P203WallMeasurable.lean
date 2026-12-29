import CriticalFK.P203WallSequence

/-! Global measurability of the existing total collection selector, including
the common epsilon value on lists which cannot enumerate a collection. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical ZeroAtInfty

namespace CriticalFK.P203
open CriticalFK.S10

local instance : MeasurableSpace LoopPoint := borel LoopPoint
local instance : BorelSpace LoopPoint := ⟨rfl⟩
local instance : MeasurableSpace LoopSequence := borel LoopSequence
local instance : BorelSpace LoopSequence := ⟨rfl⟩

def sequenceValues (f : LoopSequence) : ℕ → LoopPoint := fun n => f n

theorem loopSequence_polish : PolishSpace LoopSequence := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  let := P12.Pointed.complete P12.loopWeight defaultWall.loop defaultWall_diameter
  let := P12.seq_secondCountable (W := P12.loopWeight)
    defaultWall.loop defaultWall_diameter
  infer_instance

theorem sequenceValues_embedding : MeasurableEmbedding sequenceValues := by
  let := loopSequence_polish
  let := P12.loop_secondCountable
  let := P12.Pointed.secondCountable P12.loopWeight
    defaultWall.loop defaultWall_diameter
  apply Continuous.measurableEmbedding
  · apply continuous_pi
    intro n
    have h : LipschitzWith 1 (fun f : LoopSequence => f n) := by
      apply LipschitzWith.of_dist_le_mul
      intro f g
      simpa using P12.seq_dist_apply_le f g n
    exact h.continuous
  · intro f g h
    exact DFunLike.ext _ _ (congrFun h)

theorem measurable_wallPoints : Measurable wallPoints := by
  apply measurable_pi_iff.mpr
  intro n
  exact (P12.Pointed.of_lipschitz P12.loopWeight).continuous.measurable.comp
    (P206.measurable_wallCode.fst.comp (measurable_selectedWall n))

theorem measurable_sequenceCollection : Measurable sequenceCollection := by
  borelize (P12.Config P12.loopWeight)
  exact P12.collectionIsometry.symm.continuous.measurable.comp
    P12.decode_lipschitz.continuous.measurable

/-- No probability or validity hypothesis is needed for this selector. -/
theorem measurable_unmarked : Measurable unmarked := by
  let R : Set WallSystem := wallPoints ⁻¹' range sequenceValues
  have hR : MeasurableSet R :=
    sequenceValues_embedding.measurableSet_range.preimage measurable_wallPoints
  let f : WallSystem → ST3.LoopCollection := fun S =>
    sequenceCollection (sequenceValues_embedding.invFun (wallPoints S))
  have hf : Measurable f := measurable_sequenceCollection.comp
    (sequenceValues_embedding.measurable_invFun.comp measurable_wallPoints)
  let junk : ST3.LoopCollection := Classical.epsilon (fun _ => False)
  have he (S : WallSystem) : unmarked S = if S ∈ R then f S else junk := by
    by_cases hS : S ∈ R
    · rw [ite_eq_left hS]
      apply unmarked_eq_of_enumerates
      apply sequenceCollection_enumerates
      obtain ⟨g, hg⟩ := hS
      change sequenceValues (sequenceValues_embedding.invFun (wallPoints S)) = wallPoints S
      rw [← hg, sequenceValues_embedding.leftInverse_invFun]
    · rw [ite_eq_right hS]
      have hn : ¬ ∃ Γ, Enumerates S Γ := by
        intro h
        exact hS ((enumerates_iff_sequence S).mp h)
      have heq : Enumerates S = (fun _ : ST3.LoopCollection => False) := by
        funext Γ
        exact propext ⟨fun h => hn ⟨Γ, h⟩, False.elim⟩
      change Classical.epsilon (Enumerates S) = Classical.epsilon (fun _ => False)
      rw [heq]
  rw [show unmarked = (fun S => if S ∈ R then f S else junk) from funext he]
  exact hf.ite hR measurable_const

theorem measurable_unmarked_sample :
    Measurable (fun x : WallSample => unmarked x.2) :=
  measurable_unmarked.comp measurable_snd

end CriticalFK.P203
