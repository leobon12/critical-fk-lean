import CriticalFK.P612AnglePatches

/-! P612: exact rotation covariance for two nonzero diffuse circle lengths. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical Real
namespace CriticalFK.P612
open S49 P603
attribute [local fun_prop] P603.continuous_E

def criticalAngles (h : PField) : Measure ℝ :=
  S04.boundaryCritical (slab 0) Jc (slabF 2 h)

theorem circleLen_angles (h : PField) : circleLen 2 h =
    ENNReal.ofReal (S04.boundaryScale 2) • (criticalAngles h).map (fun x : ℝ => E x) := by
  simp only [circleLen, S04.boundaryInitial, ite_true, criticalAngles, slabF, Jc, E]
  rfl

theorem criticalAngles_ne_zero {h : PField} (hp : 0 < perim 2 h) : criticalAngles h ≠ 0 := by
  intro he
  rw [perim, circleLen_angles, he, Measure.map_zero, smul_zero] at hp
  simpa using hp

theorem E_sub (x c : ℝ) : E ((x - c : ℝ) : ℂ) = (E c)⁻¹ * E x := by
  apply mul_left_cancel₀ (show E (c : ℂ) ≠ 0 from Complex.exp_ne_zero _)
  rw [mul_inv_cancel_left₀ (show E (c : ℂ) ≠ 0 from Complex.exp_ne_zero _)]
  rw [← E_add]
  congr 1
  push_cast
  ring

theorem shifted_critical_map (h : PField) (c : ℝ) :
    (S04.boundaryCritical (translatedWindow (slab 0) c) ((fun x : ℝ => x + c) ⁻¹' Jc)
      (chg 2 (translatedWindow (slab 0) c) (fun z : ℂ => z + c) (slabF 2 h))).map
        (fun x : ℝ => E x) =
      ((criticalAngles h).map (fun x : ℝ => E x)).map (fun z => (E c)⁻¹ * z) := by
  have hm := boundaryCritical_translate c (slabF 2 h) (I := Jc) isOpen_Ioo
  have hm' := congrArg (fun μ : Measure ℝ => μ.map (fun x : ℝ => x - c)) hm
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hm'
  simp only [Function.comp_def, add_sub_cancel_right, Measure.map_id'] at hm'
  rw [hm', Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  exact E_sub x c

theorem circle_rotation_patch (h : PField) (c : ℝ) (n : ℤ)
    (hp : 0 < perim 2 h) (hp' : 0 < perim 2 (chg 2 pWin (fun z => E c * z) h)) :
    (circleLen 2 (chg 2 pWin (fun z => E c * z) h)).restrict (anglePatch c n) =
      ((circleLen 2 h).map (fun z => (E c)⁻¹ * z)).restrict (anglePatch c n) := by
  let d := angleShift c n
  let k := chg 2 pWin (fun z => E c * z) h
  let μ := S04.boundaryCritical (translatedWindow (slab 0) d)
    ((fun x : ℝ => x + d) ⁻¹' Jc)
      (chg 2 (translatedWindow (slab 0) d) (fun z : ℂ => z + d) (slabF 2 h))
  have hd : E (d : ℂ) = E c := E_angleShift c n
  have hn := criticalAngles_ne_zero hp
  have hn' := criticalAngles_ne_zero hp'
  have hm : μ ≠ 0 := by
    intro hz
    have ht := boundaryCritical_translate d (slabF 2 h) (I := Jc) isOpen_Ioo
    change μ.map (fun x : ℝ => x + d) = criticalAngles h at ht
    rw [hz, Measure.map_zero] at ht
    exact hn ht.symm
  have hl := slab_rotation_local h d hn (by simpa only [criticalAngles, hd] using hn')
  change (criticalAngles (chg 2 pWin (fun z => E d * z) h)).restrict (overlapAngles d) =
    μ.restrict (overlapAngles d) at hl
  rw [hd] at hl
  have hs := (P471.critical_spec_of_ne_zero hn').1
  have hs' := (P471.critical_spec_of_ne_zero hm).1
  change (criticalAngles k) Jcᶜ = 0 at hs
  change μ ((fun x : ℝ => x + d) ⁻¹' Jc)ᶜ = 0 at hs'
  have hI : MeasurableSet (overlapAngles d) :=
    (overlap_flat d).1.measurableSet
  have he : ((criticalAngles k).map (fun x : ℝ => E x)).restrict (anglePatch c n) =
      (μ.map (fun x : ℝ => E x)).restrict (anglePatch c n) := by
    rw [anglePatch, map_restrict_image_patch (by fun_prop) angle_inj hs hI inter_subset_left,
      map_restrict_image_patch (by fun_prop) (angle_inj_shift d) hs' hI inter_subset_right, hl]
  have heμ : μ.map (fun x : ℝ => E x) =
      ((criticalAngles h).map (fun x : ℝ => E x)).map (fun z => (E c)⁻¹ * z) := by
    simpa only [hd] using shifted_critical_map h d
  rw [circleLen_angles, circleLen_angles, Measure.map_smul _ (by fun_prop),
    Measure.restrict_smul, Measure.restrict_smul, ← heμ]
  exact congrArg (fun ν : Measure ℂ => ENNReal.ofReal (S04.boundaryScale 2) • ν) he

end CriticalFK.P612
