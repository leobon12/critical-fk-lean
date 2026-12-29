import CriticalFK.P612CriticalLocal
import CriticalFK.P612InnerRotation
import CriticalFK.P625Geometry
import IGBlueprint.Lib.N21_2PullRestrict

/-! P612: the common part of two logarithmic charts of a rotated disk. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real
namespace CriticalFK.P612
open S49 P603

def overlapAngles (c : ℝ) : Set ℝ := Jc ∩ (fun x : ℝ => x + c) ⁻¹' Jc

def overlapSlab (c : ℝ) : Window :=
  ⟨{z : ℂ | 0 < z.im ∧ z.re ∈ overlapAngles c},
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))).preimage
        Complex.continuous_re)⟩

theorem overlap_flat (c : ℝ) : FlatEdge (overlapSlab c) (overlapAngles c) := by
  have ho : IsOpen (overlapAngles c) := isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))
  refine ⟨ho, fun x hx => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage Complex.continuous_re)
    (x : ℂ) (by simpa using hx)
  refine ⟨r, hr, ?_⟩
  ext z
  change (0 < z.im ∧ z.re ∈ overlapAngles c) ∧ z ∈ Metric.ball (x : ℂ) r ↔
    z ∈ Metric.ball (x : ℂ) r ∧ 0 < z.im
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hb h.1⟩, h.1⟩⟩

theorem overlap_le_slab (c : ℝ) : overlapSlab c ≤ slab 0 := by
  intro z hz
  exact mem_slab.2 ⟨hz.1, abs_lt.2 hz.2.1⟩

theorem overlap_le_translated (c : ℝ) : overlapSlab c ≤ translatedWindow (slab 0) c := by
  intro z hz
  change z + c ∈ points (slab 0)
  rw [mem_slab]
  simpa using And.intro hz.1 (abs_lt.2 hz.2.2)

theorem restrict_chg {U V W : Window} (γ : ℝ) {f : ℂ → ℂ}
    (hw : W ≤ V) (hf : Conf f V U) (h : Fld U) :
    restrictField W (chg γ V f h) = chg γ W f h :=
  Lib.N21_2.restrictField_pullAdd hw hf.diff hf.inj hf.maps (hf.corr_cont γ) h

theorem E_add (z : ℂ) (c : ℝ) : E (z + c) = E c * E z := by
  simp only [E, mul_add, Complex.exp_add]
  exact mul_comm _ _

theorem slab_rotation_agree (h : PField) (c : ℝ) :
    restrictField (overlapSlab c) (slabF 2 (chg 2 pWin (fun z => E c * z) h)) =
      restrictField (overlapSlab c)
        (chg 2 (translatedWindow (slab 0) c) (fun z : ℂ => z + c) (slabF 2 h)) := by
  have hc := rotation_conf (norm_Er c)
  rw [slabF, chg_comp 2 hc conf_E,
    restrict_chg 2 (overlap_le_slab c) (hc.comp conf_E), slabF,
    chg_comp 2 conf_E (conf_translate (slab 0) c),
    restrict_chg 2 (overlap_le_translated c) (conf_E.comp (conf_translate (slab 0) c))]
  apply S03S2.chg_congr'
  intro z _
  exact (E_add z c).symm

theorem slab_rotation_local (h : PField) (c : ℝ)
    (hn : S04.boundaryCritical (slab 0) Jc (slabF 2 h) ≠ 0)
    (hn' : S04.boundaryCritical (slab 0) Jc
      (slabF 2 (chg 2 pWin (fun z => E c * z) h)) ≠ 0) :
    (S04.boundaryCritical (slab 0) Jc
      (slabF 2 (chg 2 pWin (fun z => E c * z) h))).restrict (overlapAngles c) =
    (S04.boundaryCritical (translatedWindow (slab 0) c) ((fun x : ℝ => x + c) ⁻¹' Jc)
      (chg 2 (translatedWindow (slab 0) c) (fun z : ℂ => z + c) (slabF 2 h))).restrict
        (overlapAngles c) := by
  apply critical_local_nonzero (overlap_le_slab c) (overlap_le_translated c)
    (overlap_flat c) isOpen_Ioo (isOpen_Ioo.preimage (by fun_prop))
    inter_subset_left inter_subset_right (slab_rotation_agree h c) hn'
  intro he
  have ht := boundaryCritical_translate c (slabF 2 h) (I := Jc) isOpen_Ioo
  simp only [Jc] at ht
  rw [he, Measure.map_zero] at ht
  exact hn ht.symm

end CriticalFK.P612
