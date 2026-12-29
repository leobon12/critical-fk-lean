import CriticalFK.P1166Disk

/-! P1241: the counting Palm measure of the disk systems as a sum over the nodes. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P203 P1084 P1166

/-- One phase of the counting Palm measure, by addresses. -/
def nodePhase (R : ℕ) (c : ℝ) : Measure ((Fld (fieldBall R) × WallSystem) × S10.Wall) :=
  Measure.sum fun s : List ℕ => ((gffLaw (fieldBall R) (fun _ => c)).restrict
    {h | s ≠ [] ∧ ActiveNode (fieldBall R) c h s}).map
      fun h => (signedDiskSample (fieldBall R) c h, nodeWall (fieldBall R) c h s)

theorem measurable_nodeGraph (hF : S43.U6_1a) (R : ℕ) (c : ℝ) (s : List ℕ) :
    Measurable fun h => (signedDiskSample (fieldBall R) c h, nodeWall (fieldBall R) c h s) :=
  (measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 c).prodMk
    (measurable_nodeSample hF R c s).snd

theorem slots_sum (hF : S43.U6_1a) (R : ℕ) (c : ℝ)
    {E : Set ((Fld (fieldBall R) × WallSystem) × S10.Wall)} (hE : MeasurableSet E) :
    ∑' n : ℕ, (gffLaw (fieldBall R) (fun _ => c)).map (signedDiskSample (fieldBall R) c)
        ((fun x => (x, selectedWall x.2 n)) ⁻¹' E ∩ {x | (x.2 n).isSome}) =
      nodePhase R c E := by
  have hm := measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 c
  let f : ℕ → ℝ≥0∞ := fun n => (gffLaw (fieldBall R) (fun _ => c))
    {h | (signedDiskSample (fieldBall R) c h,
      selectedWall (signedDiskSystem (fieldBall R) c h) n) ∈ E ∧
        (signedDiskSystem (fieldBall R) c h n).isSome}
  have h1 (n : ℕ) : (gffLaw (fieldBall R) (fun _ => c)).map (signedDiskSample (fieldBall R) c)
      ((fun x => (x, selectedWall x.2 n)) ⁻¹' E ∩ {x | (x.2 n).isSome}) = f n := by
    rw [Measure.map_apply hm ((hE.preimage (measurable_slotGraph n)).inter (measurableSet_slot n))]
    rfl
  have h2 : Function.support f ⊆ range (Encodable.encode : List ℕ → ℕ) := by
    intro n hn
    by_contra h0
    refine hn ?_
    have : {h | (signedDiskSample (fieldBall R) c h,
      selectedWall (signedDiskSystem (fieldBall R) c h) n) ∈ E ∧
        (signedDiskSystem (fieldBall R) c h n).isSome} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun h hh => ?_
      obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hh.2
      obtain ⟨s, hs, -⟩ := (signedDiskSystem_slot _ _ _ _ _).1 hW
      exact h0 ⟨s, hs⟩
    change (gffLaw (fieldBall R) (fun _ => c)) _ = 0
    rw [this, measure_empty]
  simp_rw [h1]
  rw [← Encodable.encode_injective.tsum_eq h2, nodePhase, Measure.sum_apply _ hE]
  refine tsum_congr fun s => ?_
  rw [Measure.map_apply (measurable_nodeGraph hF R c s) hE,
    Measure.restrict_apply (measurable_nodeGraph hF R c s hE)]
  change (gffLaw (fieldBall R) (fun _ => c)) _ = _
  congr 1
  ext h
  have h3 : (signedDiskSystem (fieldBall R) c h (Encodable.encode s)).isSome ↔
      s ≠ [] ∧ ActiveNode (fieldBall R) c h s := by
    rw [signedDiskSystem_encode, signedNode]
    split_ifs with hs <;> simp [hs]
  have h4 (ha : s ≠ [] ∧ ActiveNode (fieldBall R) c h s) :
      selectedWall (signedDiskSystem (fieldBall R) c h) (Encodable.encode s) =
        nodeWall (fieldBall R) c h s := by
    rw [selectedWall, signedDiskSystem_encode, signedNode, ite_eq_left ha, Option.getD_some]
  constructor
  · rintro ⟨h5, h6⟩
    have ha := h3.1 h6
    rw [h4 ha] at h5
    exact ⟨h5, ha⟩
  · rintro ⟨h5, ha⟩
    refine ⟨?_, h3.2 ha⟩
    rw [h4 ha]
    exact h5

theorem diskCampbell_eq (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    diskCampbell p R = (1 / 2 : ℝ≥0∞) • nodePhase R (diskBoundary p false) +
      (1 / 2 : ℝ≥0∞) • nodePhase R (diskBoundary p true) := by
  ext E hE
  rw [diskCampbell, Measure.sum_apply _ hE, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, ← slots_sum hF R _ hE, ← slots_sum hF R _ hE, smul_eq_mul, smul_eq_mul,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (measurable_slotGraph n) hE,
    Measure.restrict_apply (measurable_slotGraph n hE), mixedDiskSamples, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]

end CriticalFK.P1241
