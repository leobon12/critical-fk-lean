import CriticalFK.P203SignedValidity
import CriticalFK.P203WallMeasurable

/-! Erasing the signs of the disk reader preserves each occurrence of the
S43 collection exactly. The equality includes the multiplicities. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

theorem signedDiskSystem_enumerates {U : Window} {c : ℝ} {h : Fld U}
    (hg : NestingGeometry U c h)
    (hj : ∀ s : ActiveIndex U c h,
      (nestingLoopReader U c h s).IsSimple ∧
      (nestingLoopReader U c h s).trace =
        frontier (onSphere (nodeState U c h s).1)) :
    Enumerates (signedDiskSystem U c h) (nestingCollectionReader U c h) := by
  let A (s : List ℕ) := s ≠ [] ∧ ActiveNode U c h s
  have hp (s : List ℕ) (hs : A s) : 0 < (nestingLoopReader U c h s).diameter :=
    simple_loop_positive_diameter (hj ⟨s, hs⟩).1
  let L (s : ActiveIndex U c h) : ST3.NonconstantLoop :=
    ⟨nestingLoopReader U c h s, hp s s.property⟩
  have hL : LocallyFiniteLoops L := by
    intro ε hε
    have he (s : ActiveIndex U c h) : (L s).val.diameter =
        Metric.diam (frontier (onSphere (nodeState U c h s).1)) := by
      change Metric.diam (nestingLoopReader U c h s).trace = _
      rw [(hj s).2]
    simpa only [he] using hg.1 ε hε
  change Enumerates _ (selectedLoopCollection A (nestingLoopReader U c h))
  rw [selectedLoopCollection_eq A (nestingLoopReader U c h) hp hL]
  intro a
  let f : {s : ActiveIndex U c h // L s = a} →
      {n : ℕ // ∃ W, signedDiskSystem U c h n = some W ∧ W.loop = a.val} := fun s =>
    ⟨Encodable.encode s.val.val, nodeWall U c h s.val,
      (signedDiskSystem_slot U c h _ _).2
        ⟨s.val, rfl, s.val.property.1, s.val.property.2, rfl⟩,
      (nodeWall_loop U c h s.val s.val.property.1).trans (congrArg Subtype.val s.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t he
      apply Subtype.ext
      apply Subtype.ext
      exact Encodable.encode_injective (congrArg Subtype.val he)
    · rintro ⟨n, W, hn, hW⟩
      obtain ⟨s, he, hs, ha, rfl⟩ := (signedDiskSystem_slot U c h n W).1 hn
      have hsa : L ⟨s, hs, ha⟩ = a := by
        apply Subtype.ext
        exact (nodeWall_loop U c h s hs).symm.trans hW
      exact ⟨⟨⟨s, hs, ha⟩, hsa⟩, Subtype.ext he⟩
  letI : Finite {s : ActiveIndex U c h // L s = a} :=
    (finite_loop_fiber hL a).to_subtype
  change (Nat.card {s : ActiveIndex U c h // L s = a} : ℕ∞) = _
  rw [← ENat.card_eq_coe_natCard]
  exact ENat.card_congr (Equiv.ofBijective f hf)

theorem unmarked_signedDiskSystem {U : Window} {c : ℝ} {h : Fld U}
    (hg : NestingGeometry U c h)
    (hj : ∀ s : ActiveIndex U c h,
      (nestingLoopReader U c h s).IsSimple ∧
      (nestingLoopReader U c h s).trace =
        frontier (onSphere (nodeState U c h s).1)) :
    unmarked (signedDiskSystem U c h) = nestingCollectionReader U c h :=
  unmarked_eq_of_enumerates (signedDiskSystem_enumerates hg hj)

theorem ae_signedDiskSystem_enumerates (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      Enumerates (signedDiskSystem U c h) (nestingCollectionReader U c h) := by
  filter_upwards [s43_ae_nestingGeometry hF hU c,
    s43_ae_node_jordanTrace hF hU c] with h hg hj
  exact signedDiskSystem_enumerates hg (fun s => (hj s).reader_spec)

theorem ae_unmarked_signedDiskSystem (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      unmarked (signedDiskSystem U c h) = nestingCollectionReader U c h :=
  (ae_signedDiskSystem_enumerates hF hU c).mono fun _ hh => unmarked_eq_of_enumerates hh

end CriticalFK.P203
