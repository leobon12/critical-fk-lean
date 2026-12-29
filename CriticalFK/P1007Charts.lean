import CriticalFK.P889Transport

/-! The mutually inverse marked charts on the open disk and half-plane. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1007
open S49 P719 P889

theorem mem_disk {u : ℂ} : u ∈ D ↔ ‖u‖ < 1 := by
  change dist u 0 < 1 ↔ ‖u‖ < 1
  rw [dist_zero_right]

theorem points_disk : points dWin = D := by
  exact Metric.isOpen_ball.interior_eq

/-- The finite-coordinate formula for the spherical disk chart. -/
def diskCoord (w z : ℂ) : ℂ :=
  P612.rootPhase w * Lib.N34_5FinDsk.mob w z

theorem diskChart_pt {w z : ℂ} (hw : w ∈ H) (hz : z ∈ H) :
    P612.diskChart w hw (pt z) = pt (diskCoord w z) :=
  Lib.N34_5Fin.rmob_pt hw (P612.rootPhase_ne hw) hz.le

theorem diskCoord_mem {w z : ℂ} (hw : w ∈ H) (hz : z ∈ H) :
    diskCoord w z ∈ D := by
  apply mem_disk.2
  rw [diskCoord, norm_mul, P612.rootPhase_norm hw, one_mul]
  exact Lib.N34_5FinDsk.norm_mob hw hz

theorem conf_diskCoord {w : ℂ} (hw : w ∈ H) :
    Conf (diskCoord w) hWin dWin := by
  refine ⟨fun z hz => ?_, fun z hz y hy he => ?_, fun z hz => ?_⟩
  · exact ((Lib.N34_5FinDsk.hasDeriv_mob hw hz.le).differentiableAt.const_mul
      (P612.rootPhase w)).differentiableWithinAt
  · apply OnePoint.coe_injective
    apply (P612.diskChart w hw).injective
    change P612.diskChart w hw (pt z) = P612.diskChart w hw (pt y)
    rw [diskChart_pt hw hz, diskChart_pt hw hy, he]
  · rw [points_disk]
    exact diskCoord_mem hw hz

theorem diskCoord_rootH {w u : ℂ} (hw : w ∈ H) (hu : u ∈ D) :
    diskCoord w (rootH w u) = u := by
  apply OnePoint.coe_injective
  change pt (diskCoord w (rootH w u)) = pt u
  rw [← diskChart_pt hw (P612.rootH_mem hw (mem_disk.1 hu))]
  exact P612.diskChart_rootH hw (mem_disk.1 hu)

theorem rootH_diskCoord {w z : ℂ} (hw : w ∈ H) (hz : z ∈ H) :
    rootH w (diskCoord w z) = z := by
  apply OnePoint.coe_injective
  apply (P612.diskChart w hw).injective
  change P612.diskChart w hw (pt (rootH w (diskCoord w z))) = P612.diskChart w hw (pt z)
  rw [P612.diskChart_rootH hw (mem_disk.1 (diskCoord_mem hw hz)), diskChart_pt hw hz]

theorem conf_rootH_disk {w : ℂ} (hw : w ∈ H) :
    Conf (rootH w) dWin hWin := by
  have hd : ∀ u ∈ points dWin, u ∈ D := fun u hu => points_disk ▸ hu
  refine ⟨fun u hu => ?_, fun u hu v hv he => ?_,
    fun u hu => P612.rootH_mem hw (mem_disk.1 (hd u hu))⟩
  · exact (P603.rootH_deriv (P603.den_ne hw (mem_disk.1 (hd u hu)))).differentiableAt.differentiableWithinAt
  · exact (diskCoord_rootH hw (hd u hu)).symm.trans
      ((congrArg (diskCoord w) he).trans (diskCoord_rootH hw (hd v hv)))

theorem rootH_zero {w : ℂ} (hw : w ∈ H) : rootH w 0 = w := by
  apply OnePoint.coe_injective
  change pt (rootH w 0) = pt w
  rw [← P612.rootChart_pt hw (by simp)]
  exact P612.rootChart_zero hw

theorem diskCoord_self (w : ℂ) : diskCoord w w = 0 := by
  simp [diskCoord, Lib.N34_5FinDsk.mob]

theorem chart_pt {x : S44.Duo} {v : S44.Node} (hv : P468.Charted x v)
    {z : ℂ} (hz : z ∈ H) : v.chart (pt z) = pt (localCoord v.chart z) := by
  obtain ⟨y, _, he⟩ := hv.maps (mem_image_of_mem pt hz)
  change v.chart (pt z) = pt (value (v.chart (pt z)))
  rw [← he]
  rfl

end CriticalFK.P1007

#print axioms CriticalFK.P1007.conf_diskCoord
#print axioms CriticalFK.P1007.conf_rootH_disk
