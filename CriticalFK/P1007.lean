import CriticalFK.P1007Base
import CriticalFK.P1007Charts

/-! The actual marked cell inclusion is conformal and transports its field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1007
open S49 P719 P889 P603

theorem cellIncl_eq {s : Side} {σ : List ℕ} {p : MDuo}
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v) (hz : p.2 ∈ v.region) :
    EqOn (cellIncl s σ p)
      (diskCoord p.2 ∘ localCoord v.chart ∘ rootH (content s σ p).2) D := by
  have hc := P468.cell_charted hv
  have hp := hc.region_subset hz
  have hw := (content_mark hv hz).1
  intro u hu
  rw [cellIncl_open hp hw hv (mem_disk.1 hu),
    chart_pt hc (P612.rootH_mem hw (mem_disk.1 hu)),
    diskChart_pt hp (hc.conf.maps (P612.rootH_mem hw (mem_disk.1 hu)))]
  rfl

/-- Conformality holds across the mark, before restricting to the puncture. -/
theorem cellIncl_disk {s : Side} {σ : List ℕ} {p : MDuo}
    (hAt : p ∈ At s σ) :
    Conf (cellIncl s σ p) dWin dWin ∧ cellIncl s σ p 0 = 0 := by
  obtain ⟨v, hv, hz⟩ := hAt
  have hc := P468.cell_charted hv
  have hp := hc.region_subset hz
  have hw := content_mark hv hz
  have he := cellIncl_eq hv hz
  rw [← points_disk] at he
  have hf := (conf_diskCoord hp).comp (hc.conf.comp (conf_rootH_disk hw.1))
  refine ⟨⟨hf.diff.congr he, hf.inj.congr he.symm, hf.maps.congr he.symm⟩, ?_⟩
  rw [he (by rw [points_disk]; exact mem_disk.2 (by simp))]
  change diskCoord p.2 (localCoord v.chart (rootH (content s σ p).2 0)) = 0
  rw [rootH_zero hw.1, hw.2, diskCoord_self]

theorem cellIncl_map (s : Side) (σ : List ℕ) (p : MDuo)
    (hAt : p ∈ At s σ) : DiskMap (cellIncl s σ p) := by
  obtain ⟨hf, h0⟩ := cellIncl_disk hAt
  refine ⟨⟨hf.diff.mono p_le_d, hf.inj.mono p_le_d, ?_⟩,
    ?_, ?_, h0⟩
  swap
  · simpa only [points_disk] using hf.diff.continuousOn
  swap
  · simpa only [points_disk] using hf.inj
  intro u hu
  apply mem_p.2
  refine ⟨?_, mem_disk.1 (points_disk ▸ hf.maps (p_le_d hu))⟩
  apply norm_pos_iff.2
  intro he
  have hu0 := hf.inj (p_le_d hu)
    (show (0 : ℂ) ∈ points dWin by rw [points_disk]; exact mem_disk.2 (by simp))
    (he.trans h0.symm)
  exact p_ne hu hu0

/-- The parent root chart cancels the disk chart on the whole open disk. -/
theorem rootH_cellIncl {s : Side} {σ : List ℕ} {p : MDuo}
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v) (hz : p.2 ∈ v.region) :
    EqOn (rootH p.2 ∘ cellIncl s σ p)
      (localCoord v.chart ∘ rootH (content s σ p).2) D := by
  have hc := P468.cell_charted hv
  have hp := hc.region_subset hz
  have hw := (content_mark hv hz).1
  intro u hu
  change rootH p.2 (cellIncl s σ p u) = _
  rw [cellIncl_eq hv hz hu]
  exact rootH_diskCoord hp (hc.conf.maps (P612.rootH_mem hw (mem_disk.1 hu)))

theorem cellIncl_field (s : Side) (σ : List ℕ) (p : MDuo)
    (hAt : p ∈ At s σ) :
    chg 2 pWin (rootH (content s σ p).2) (content s σ p).1.1 =
      chg 2 pWin (cellIncl s σ p) (chg 2 pWin (rootH p.2) p.1.1) := by
  obtain ⟨v, hv, hz⟩ := hAt
  have hc := P468.cell_charted hv
  have hp := hc.region_subset hz
  have hw := (content_mark hv hz).1
  have he : (content s σ p).1.1 = v.duo.1 := by
    simp only [content, hv, Option.elim_some, Reader.level]
  rw [he, hc.field, chg_comp 2 hc.conf (P603.conf_rootH hw),
    chg_comp 2 (P603.conf_rootH hp) (cellIncl_map s σ p ⟨v, hv, hz⟩).conf]
  apply MoT.S13C0.chg_congr p.1.1
  intro u hu
  exact (rootH_cellIncl hv hz (points_disk ▸ p_le_d hu)).symm

theorem Gap1_of : CriticalFK.P889.Gap1 :=
  Gap1_assemble cellIncl_map cellIncl_field

end CriticalFK.P1007

#print axioms CriticalFK.P1007.Gap1_of
