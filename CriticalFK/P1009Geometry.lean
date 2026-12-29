import CriticalFK.P1009Outline
import CriticalFK.P613NestedGeometry

/-! Jordan interiors under maps defined only on the open disk. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P1009
open S49 ST3 P719 P889 InteractingSLE.WangWu

theorem disk_pole {L : Loop} (hL : L.trace ⊆ S43.disk 1) : pole ∉ L.trace :=
  fun h => OnePoint.infty_notMem_image_coe (hL h)

theorem flat_trace_disk {L : Loop} (hL : L.trace ⊆ S43.disk 1) :
    flat L.trace ⊆ D := by
  intro z hz
  obtain ⟨w, hw, he⟩ := hL hz
  exact OnePoint.coe_injective he ▸ hw

theorem closure_inside_disk {L : Loop} (hs : L.IsSimple)
    (hL : L.trace ⊆ S43.disk 1) :
    closure (jordanIn (flat L.trace)) ⊆ D := by
  have hK : IsCompact (flat L.trace) := (P611.pole_compact hs).1 (disk_pole hL)
  obtain ⟨z, hz, hm⟩ :=
    hK.exists_isMaxOn (P611.flat_nonempty hs) continuous_norm.continuousOn
  have hb : flat L.trace ⊆ closedBall (0 : ℂ) ‖z‖ := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    exact hm hw
  exact (closure_minimal (Lib.N48_1Fin.jordanIn_ball (norm_nonneg z) hb)
    isClosed_closedBall).trans
      (closedBall_subset_ball (mem_ball_zero_iff.1 (flat_trace_disk hL hz)))

theorem full_inside_disk {L : Loop} (hs : L.IsSimple)
    (hL : L.trace ⊆ S43.disk 1) : flat (loopInterior L) ⊆ D := by
  rw [P613.flat_inner_eq hs (disk_pole hL)]
  exact subset_closure.trans (closure_inside_disk hs hL)

theorem full_interior_image {f : ℂ → ℂ} (hf : DiskMap f)
    {L M : Loop} (hL : L.IsSimple) (hLd : L.trace ⊆ S43.disk 1)
    (hM : M.IsSimple) (hMd : M.trace ⊆ S43.disk 1)
    (he : L.trace = pt '' (f '' flat M.trace)) :
    f '' flat (loopInterior M) = flat (loopInterior L) := by
  have hJ : LQGMetric.JordanMap.IsJordanCurve (flat M.trace) :=
    P39.planeTrace_jordan hM (disk_pole hMd)
  have hJ' : LQGMetric.JordanMap.IsJordanCurve (flat L.trace) :=
    P39.planeTrace_jordan hL (disk_pole hLd)
  have ht := flat_trace_image he
  have hcl := closure_inside_disk hM hMd
  rw [P613.flat_inner_eq hM (disk_pole hMd),
    P613.flat_inner_eq hL (disk_pole hLd), ht]
  rw [ht] at hJ'
  apply Lib.N64_8Fin.image_in hJ hJ' (hf.cont.mono hcl)
  · exact Lib.N11_4Tfr.isOpen_image (isOpen_jordanIn hJ)
      (hf.cont.mono (subset_closure.trans hcl))
      (hf.inj.mono (subset_closure.trans hcl))
  · apply disjoint_left.2
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have hwcl := mem_closure_jordanIn hJ hw
    exact hz.1 (hf.inj (hcl hwcl) (hcl (subset_closure hz)) heq ▸ hw)

theorem surrounds_iff {f : ℂ → ℂ} (hf : DiskMap f)
    {L M : Loop} (hM : M.IsSimple) (hMd : M.trace ⊆ S43.disk 1)
    (hi : f '' flat (loopInterior M) = flat (loopInterior L)) :
    S08.surroundsZero L ↔ S08.surroundsZero M := by
  change (0 : ℂ) ∈ flat (loopInterior L) ↔ (0 : ℂ) ∈ flat (loopInterior M)
  have hz : (0 : ℂ) ∈ D := by simp [D]
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := hi.symm ▸ h
    have hw0 := hf.inj (full_inside_disk hM hMd hw) hz (he.trans hf.zero.symm)
    exact hw0 ▸ hw
  · intro h
    have hh : f 0 ∈ flat (loopInterior L) := hi ▸ mem_image_of_mem f h
    simpa only [hf.zero] using hh

theorem punctured_trace {L : Loop} (hL : L.trace ⊆ S43.disk 1)
    (h0 : S08.surroundsZero L) : L.trace ⊆ pt '' points pWin := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := hL hx
  have hw0 : w ≠ 0 := fun he => h0 (Or.inl (he ▸ hx))
  refine ⟨w, ?_, rfl⟩
  rw [P615.points_ringWin]
  exact ⟨norm_pos_iff.mpr hw0, mem_ball_zero_iff.1 hw⟩

theorem punctured_interior_image {f : ℂ → ℂ} (hf : DiskMap f)
    {L M : Loop} (hM : M.IsSimple) (hMd : M.trace ⊆ S43.disk 1)
    (hi : f '' flat (loopInterior M) = flat (loopInterior L)) :
    f '' inside M = inside L := by
  have hz : (0 : ℂ) ∈ D := by simp [D]
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hi ▸ mem_image_of_mem f hu.1, ?_⟩
    intro he
    exact hu.2 (hf.inj (full_inside_disk hM hMd hu.1) hz (he.trans hf.zero.symm))
  · intro hw
    obtain ⟨u, hu, he⟩ := hi.symm ▸ hw.1
    refine ⟨u, ⟨hu, ?_⟩, he⟩
    intro hu0
    exact hw.2 (he.symm.trans ((congrArg f hu0).trans hf.zero))

theorem interior_transport : InteriorTransport := by
  intro y z f hf hy hz e he j hj
  have hi := full_interior_image hf (hy.1.1 _) (hy.2 _) (hz.1.1 _) (hz.2 _) (he j)
  have hj0 := (surrounds_iff hf (hz.1.1 _) (hz.2 _) hi).mp hj.2.2
  exact ⟨⟨hz.1.1 j, punctured_trace (hz.2 j) hj0, hj0⟩,
    punctured_interior_image hf (hz.1.1 _) (hz.2 _) hi⟩

end CriticalFK.P1009

#print axioms CriticalFK.P1009.interior_transport
