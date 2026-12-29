import CriticalFK.P723
import CriticalFK.P38MeshBound
import CriticalFK.P201Loops

/-! P723: the final theorem `P626.Gap5`, and
`P626.Gap4` as a by-product of the same transfer. The nested law is no hypothesis:
P38 and P201 have proved it. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P723
open S49 ST3 P626

variable {c : ℂ} {L : Loop}

theorem innerRegular_rot (h1 : ‖c‖ = 1) (hc : c ≠ 0) (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) {h : PField}
    (H : InnerRegular h (L.map (mulS c hc))) :
    InnerRegular (chg 2 pWin (fun z => c * z) h) L := by
  intro p b hb
  have hp := pole_of_sub hsub
  have cb : Conf b pWin pWin := ringChart_conf hb (disk_inside_subset hs hsub)
  have hb' := ringChart_mul hb hc
  rw [← mul_inside (hc := hc) hs hp, ← flat_mul (hc := hc), ← mul_trace] at hb'
  rw [chg_comp 2 (P612.rotation_conf h1) cb]
  exact H _ _ hb'

theorem innerRegular_add {h : PField} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) {w : ℂ → ℝ} (hw : ContinuousOn w (points pWin))
    (H : InnerRegular h L) : InnerRegular (h + regular pWin w) L := by
  intro p b hb
  have cb : Conf b pWin pWin := ringChart_conf hb (disk_inside_subset hs hsub)
  have wb : ContinuousOn (fun z => w (b z)) (ring 0 ∪ S04.boundaryCircle) := by
    refine hw.comp hb.cont ?_
    rintro z (hz | hz)
    · exact cb.maps (P625.points_ring _ ▸ hz)
    · obtain ⟨y, hy, he⟩ := hsub (hb.edge ▸ mem_image_of_mem b hz : b z ∈ flat L.trace)
      exact OnePoint.coe_injective he ▸ hy
  rw [S03S2.chg_add 2 cb h hw, regularLength_add_iff zero_lt_one wb]
  exact H p b hb

theorem inner_of_scaled (hs : L.IsSimple) (hp : pole ∉ L.trace) {h : Fld deletedPlane}
    (H : Scaled InnerRegular h L) : InnerRegular h L := by
  obtain ⟨c, hc, hsub, hP⟩ := H
  intro p b hb
  have hb' := ringChart_mul hb hc
  rw [← mul_inside (hc := hc) hs hp, ← flat_mul (hc := hc), ← mul_trace] at hb'
  have cb' : Conf (fun z => c * b z) pWin pWin :=
    ringChart_conf hb' (disk_inside_subset (mul_simple hs) hsub)
  have hh := hP _ _ hb'
  have e : chg 2 pWin (fun z => c * b z) (chg 2 pWin (fun z => c⁻¹ * z) h) = chg 2 pWin b h := by
    rw [chg_comp 2 (conf_scale (inv_ne_zero hc)) cb']
    exact S03S2.chg_congr' 2 (fun z _ => inv_mul_cancel_left₀ hc _) h
  rwa [e] at hh

theorem nestedDisk : S43.NestedDisk := P38.NestedDisk_of P201.U6_1a_new

/-- `P626.Gap4`, a by-product. -/
theorem Gap4_of (hE : S49.E1_polar) : P626.Gap4 := by
  intro hl H
  have ht := transfer nestedDisk hE hl (P := InnerRegular)
    (fun c hc h1 h L hs hsub => innerRegular_rot h1 hc hs hsub)
    (fun h L w hs hsub hw => innerRegular_add hs hsub hw) H
  filter_upwards [ht] with x hx
  intro i hs hp h0
  exact inner_of_scaled hs hp (hx i hs hp h0)

/-- **`P626.Gap5`.** -/
theorem Gap5_of (hE : S49.E1_polar) : P626.Gap5 := Gap5_repaired_of hE nestedDisk

end CriticalFK.P723
#print axioms CriticalFK.P723.nestedDisk
#print axioms CriticalFK.P723.Gap4_of
#print axioms CriticalFK.P723.Gap5_of
