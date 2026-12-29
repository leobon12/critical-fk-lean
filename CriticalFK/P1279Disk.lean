import CriticalFK.P1279Camp
import CriticalFK.P1205Plan

/-! P1279: freshness in the disks, said on the views in one ball. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205 Lib.N25_2

/-- The slot number `j` of the disk with boundary phase `e`, in a window. -/
def slotM (R : ℕ) (B : Set S10.Wall) (e : Bool) (j : ℕ) : Measure (Fld (fieldBall R)) :=
  ((gffLaw (fieldBall R) fun _ => diskBoundary false e).restrict
    {h | (signedDiskSystem (fieldBall R) (diskBoundary false e) h j).isSome}).restrict
      {h | selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j ∈ B}

/-- The view of this slot. -/
def slotV (R n : ℕ) (e : Bool) (j : ℕ) (h : Fld (fieldBall R)) : View n :=
  viewOf n (dRho R n) (mark j (signedDiskSample (fieldBall R) (diskBoundary false e) h))

section
variable {R n : ℕ} {B : Set S10.Wall}

theorem measurable_sample (hF : S43.U6_1a) (R : ℕ) (e : Bool) :
    Measurable (signedDiskSample (fieldBall R) (diskBoundary false e)) :=
  measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 _

theorem measurable_slotV (hF : S43.U6_1a) (hn : n ≤ R) (e : Bool) (j : ℕ) :
    Measurable (slotV R n e j) :=
  (measurable_viewOf (measurable_dRho hn)).comp ((measurable_mark j).comp (measurable_sample hF R e))

/-- The counted views are the sum of the slots. -/
theorem dCamp_map (hF : S43.U6_1a) (hn : n ≤ R) (hB : MeasurableSet B) :
    (dCamp R B).map (viewOf n (dRho R n)) = Measure.sum fun j : ℕ =>
      (1 / 2 : ℝ≥0∞) • (slotM R B false j).map (slotV R n false j) +
      (1 / 2 : ℝ≥0∞) • (slotM R B true j).map (slotV R n true j) := by
  have hv := measurable_viewOf (measurable_dRho (R := R) hn)
  have hB' : MeasurableSet (Prod.snd ⁻¹' B : Set ((Fld (fieldBall R) × WallSystem) × S10.Wall)) :=
    measurable_snd hB
  have hs (j : ℕ) : MeasurableSet {x : Fld (fieldBall R) × WallSystem | (x.2 j).isSome} :=
    (measurableSet_wallSlot j).preimage measurable_snd
  unfold dCamp camp
  rw [Measure.restrict_sum _ hB', Measure.map_sum hv.aemeasurable]
  congr 1
  funext j
  have hm := measurable_mark (A := Fld (fieldBall R)) j
  have key (e : Bool) : ((((((gffLaw (fieldBall R) fun _ => diskBoundary false e).map
      (signedDiskSample (fieldBall R) (diskBoundary false e))).restrict
        {x | (x.2 j).isSome}).map (mark j)).restrict (Prod.snd ⁻¹' B)).map (viewOf n (dRho R n))) =
      (slotM R B e j).map (slotV R n e j) := by
    have h1 := measurable_sample hF R e
    rw [Measure.restrict_map h1 (hs j), Measure.map_map hm h1, Measure.restrict_map (hm.comp h1) hB',
      Measure.map_map hv (hm.comp h1)]
    rfl
  rw [mixedDiskSamples, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    Measure.map_add _ _ hv, Measure.map_smul _ hv.aemeasurable, Measure.map_smul _ hv.aemeasurable,
    key, key]

/-- Almost sure facts at every wall of a disk. -/
theorem disk_good (hF : S43.U6_1a) (hn : n ≤ R) (e : Bool) :
    ∀ᵐ h ∂gffLaw (fieldBall R) fun _ => diskBoundary false e, ∀ W,
      Occurs (signedDiskSystem (fieldBall R) (diskBoundary false e) h) W →
        W ∈ seen n → ∃ k, Reads P1223.good n k (dRho R n h, W) := by
  have h0 : tsupport (0 : PlaneTest) ⊆ points (fieldBall n) := by
    have : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [this]; exact empty_subset _
  have h1 : ∀ᵐ x ∂P1084.diskPalmPhase R (diskBoundary false e), x.2 ∈ seen n →
      DiskRead P1223.good R n 0 0 x :=
    ae_diskRead_phase hF P1223.measurable_good P1223.ae_good hn _ h0 h0
  have h2 (s : List ℕ) := ae_of_ae_map
    (P1084.measurable_nodeSample hF R (diskBoundary false e) s).aemeasurable
      (Measure.ae_sum_iff.1 h1 s)
  have h3 : ∀ᵐ h ∂gffLaw (fieldBall R) fun _ => diskBoundary false e, ∀ s : List ℕ,
      s ≠ [] ∧ ActiveNode (fieldBall R) (diskBoundary false e) h s →
        nodeWall (fieldBall R) (diskBoundary false e) h s ∈ seen n →
        DiskRead P1223.good R n 0 0 (P1084.nodeSample R (diskBoundary false e) s h) :=
    ae_all_iff.2 fun s => (ae_restrict_iff' (P1084.measurableSet_nodeActive hF R _ s)).1 (h2 s)
  filter_upwards [h3] with h hh W hW hs
  obtain ⟨s, hs1, hs2, rfl⟩ := (occurs_signedDiskSystem _ _ _ _).1 hW
  exact (hh s ⟨hs1, hs2⟩ hs).reads

theorem occurs_selected {S : WallSystem} {j : ℕ} (h : (S j).isSome) :
    Occurs S (selectedWall S j) := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
  exact ⟨j, by rw [selectedWall, hW]; rfl⟩

theorem measurableSet_slotB (hF : S43.U6_1a) (hB : MeasurableSet B) (e : Bool) (j : ℕ) :
    MeasurableSet
      {h | selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j ∈ B} :=
  (((measurable_selectedWall j).comp measurable_snd).comp (measurable_sample hF R e)) hB

theorem measurableSet_slotOn (hF : S43.U6_1a) (e : Bool) (j : ℕ) :
    MeasurableSet {h | (signedDiskSystem (fieldBall R) (diskBoundary false e) h j).isSome} :=
  (measurable_snd.comp (measurable_sample hF R e)) (measurableSet_wallSlot j)

/-- The view of a slot shows the lift normalized in the disk. -/
theorem slot_shows (hF : S43.U6_1a) (hn : n ≤ R) (hB : MeasurableSet B) (hBn : B ⊆ seen n)
    (e : Bool) (j : ℕ) :
    Shows (slotM R B e j) (slotV R n e j)
      (fun h => selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j)
      (fun h => normal (fieldBall R)
        (selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j) h)
      (fun h => signedDiskSystem (fieldBall R) (diskBoundary false e) h) ∧
    ∀ᵐ h ∂slotM R B e j, Bornology.IsBounded (points (inner
      (selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j))) := by
  have hU := fieldBall_boundedDisk R
  have h1 := ae_restrict_of_ae (s := {h | selectedWall
      (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j ∈ B}) (ae_restrict_of_ae
    (s := {h | (signedDiskSystem (fieldBall R) (diskBoundary false e) h j).isSome})
      ((disk_good hF hn e).and ((ae_signedDiskSystem_valid_phase hF hU false e).and
        (ae_signedDiskSystem_avoids_pole hF hU (diskBoundary false e)))))
  have h2 : ∀ᵐ h ∂slotM R B e j,
      (signedDiskSystem (fieldBall R) (diskBoundary false e) h j).isSome ∧
      selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j ∈ B :=
    (ae_restrict_of_ae (ae_restrict_mem (measurableSet_slotOn hF e j))).and
      (ae_restrict_mem (measurableSet_slotB hF hB e j))
  have h3 : ∀ᵐ h ∂slotM R B e j, _ := h1
  refine ⟨?_, ?_⟩
  · filter_upwards [h3, h2] with h ⟨a1, a2, a3⟩ ⟨b1, b2⟩
    have ho := occurs_selected b1
    have hv := (a2.1 _ ho).1
    have hp := a3 _ ho
    exact ⟨rfl, rfl, a2, normal_local (fieldBall_mono hn) (boundedDisk_inner hv hp) h _
      (a1 _ ho (hBn b2)), inner_le_ball hv hp (hBn b2)⟩
  · filter_upwards [h3, h2] with h ⟨a1, a2, a3⟩ ⟨b1, b2⟩
    have ho := occurs_selected b1
    exact (boundedDisk_inner (a2.1 _ ho).1 (a3 _ ho)).2

end

end CriticalFK.P1279
