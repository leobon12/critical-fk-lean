import CriticalFK.P609Core
import CriticalFK.P609Fresh
import CriticalFK.P988Law
import CriticalFK.P468TreeRims

/-! P1027: region and field of a cell of the disk in a chart of the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1027
open CriticalFK.P25 CriticalFK.P609 CriticalFK.P38
open CriticalFK.S44 (toHalf)

/-- The cell of the disk is carried to the region of the chart. -/
theorem image_cell {f : SphereMap} (hf : Gd f) {W : Window} (hW : points W = P460.dsk '' V f) :
    TT' '' onSphere W = f '' half := by
  rw [hf.pt_V]
  show TT' '' (pt '' points W) = _
  rw [hW, image_image, image_image]
  refine image_congr fun z hz => ?_
  have hz' := hf.V_sub hz
  rw [T_pt (P88.mem_disk.1 (P460.dsk_mem hz')), P460.toHalf_dsk hz']

/-- The region of a good chart is open in the sphere. -/
theorem region_open {f : SphereMap} (hf : Gd f) : IsOpen (f '' half) := by
  rw [hf.pt_V]; exact OnePoint.isOpenMap_coe _ hf.V_open

theorem half_open : IsOpen (half : Set Sph) := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

theorem region_frontier {f : SphereMap} (hf : Gd f) : frontier (f '' half) = f '' frontier half :=
  P468.mapped_frontier hf Subset.rfl half_open (region_open hf)

/-- The field on the cell, read in the chart. -/
theorem field_cell {f : SphereMap} (hf : Gd f) {W : Window} (hW : points W = P460.dsk '' V f) (hWU : W ≤ dWin)
    (u : HField) : pullAdd hWin (fun z => P460.dsk (localCoord f z)) (fun _ => 0) (restrictField W (Dk u)) = pr f u := by
  have ht := P460.toHalf_onto
  have hc := hf.conf
  have hd := P460.hdsk
  have hgd : DifferentiableOn ℂ (fun z => P460.dsk (localCoord f z)) (points hWin) :=
    hd.1.comp hf.diff fun z hz => (hf.coe hz).1
  have hgi : InjOn (fun z => P460.dsk (localCoord f z)) (points hWin) :=
    hd.2.injOn.comp hf.injOn fun z hz => (hf.coe hz).1
  have hgm : MapsTo (fun z => P460.dsk (localCoord f z)) (points hWin) (points W) := fun z hz => by
    rw [hW]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hgm' : MapsTo (fun z => P460.dsk (localCoord f z)) (points hWin) (points dWin) := fun z hz => hWU (hgm hz)
  rw [← Lib.N21_2.pullAdd_id_restrict hWU,
    Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (fun z hz => hWU hz) continuousOn_const
      hgd hgi hgm continuousOn_const]
  show pullAdd hWin (fun z => P460.dsk (localCoord f z)) (fun _ => (0 : ℝ) + 0) (pullAdd dWin toHalf (fun _ => 0) u) = _
  rw [Lib.N4_6FieldCompose.pullAdd_comp ht.1 ht.2.injOn ht.2.mapsTo continuousOn_const
      hgd hgi hgm' (continuousOn_const (c := (0 : ℝ) + 0))]
  refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z _ => by simp
  exact P460.toHalf_dsk (hf.coe hz).1

/-- An almost sure property of the free field holds for the field of the tree. -/
theorem ae_snd {k : Kn} (hk : k.Vk) (h0 : k.val = (0, 0)) {N : Kernel Om HField} (hN : Ker k one N)
    {p : HField → Prop} (h : ∀ᵐ u ∂P460.zeroLaw, p u) : ∀ᵐ q ∂(TK k one).P ⊗ₘ N, p q.2 := by
  have e : ((TK k one).P ⊗ₘ N).map Prod.snd = P460.zeroLaw := P988.marginal hk hN h0
  rw [← e] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

end CriticalFK.P1027
