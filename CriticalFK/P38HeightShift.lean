import CriticalFK.P38S43Readout
import CriticalFK.P201Cells

/-! Constant-height covariance of two-valued sets. Both the field and the
physical labels are shifted; the closed set and its cells stay fixed. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

def layerHeightShift (d : ℝ) (A : Layer) : Layer :=
  ⟨A.closed, fun n => A.label n + d⟩

@[simp] theorem layerHeightShift_trace (d : ℝ) (A : Layer) :
    (layerHeightShift d A).trace = A.trace := rfl

@[simp] theorem layerHeightShift_label (d : ℝ) (A : Layer) (n : ℕ) :
    (layerHeightShift d A).label n = A.label n + d := rfl

@[simp] theorem layerHeightShift_cellIndex (U : Window) (d : ℝ) (A : Layer) (n : ℕ) :
    CellIndex U (layerHeightShift d A) n ↔ CellIndex U A n := Iff.rfl

@[simp] theorem layerHeightShift_cell (U : Window) (d : ℝ) (A : Layer) (n : ℕ) :
    cell U (layerHeightShift d A) n = cell U A n := rfl

@[simp] theorem layerHeightShift_valid (U : Window) (d : ℝ) (A : Layer) :
    ValidLayer U (layerHeightShift d A) ↔ ValidLayer U A := Iff.rfl

theorem measurable_layerHeightShift (d : ℝ) : Measurable (layerHeightShift d) := by
  apply P201.meas_layer
  · intro n
    exact P201.meas_hit (P201.bl n).isOpen
  · intro n
    exact (P201.meas_lab n).add_const d

def layerHeightEquiv (d : ℝ) : Layer ≃ᵐ Layer where
  toFun := layerHeightShift d
  invFun := layerHeightShift (-d)
  left_inv A := by cases A; simp [layerHeightShift]
  right_inv A := by cases A; simp [layerHeightShift]
  measurable_toFun := measurable_layerHeightShift d
  measurable_invFun := measurable_layerHeightShift (-d)

def fieldHeightEquiv (U : Window) (d : ℝ) : Fld U ≃ᵐ Fld U where
  toFun T := T + regular U (fun _ => d)
  invFun T := T - regular U (fun _ => d)
  left_inv T := add_sub_cancel_right T _
  right_inv T := sub_add_cancel T _
  measurable_toFun := Lib.N25_2.measurable_add_fld _
  measurable_invFun := Lib.N25_2.measurable_sub_fld _

theorem fieldHeightEquiv_apply (U : Window) (d : ℝ) (T : Fld U) (φ : Test U) :
    fieldHeightEquiv U d T φ = T φ + d * ∫ z, φ z := by
  change T φ + regular U (fun _ => d) φ = _
  rw [Lib.N25_2.regular_apply (P202.locInt_const _ _), integral_const_mul]

theorem regular_const_add (U : Window) (c d : ℝ) :
    regular U (fun _ => c + d) = regular U (fun _ => c) + regular U (fun _ => d) := by
  apply Lib.N25_2.fld_ext
  intro φ
  change _ = regular U (fun _ => c) φ + regular U (fun _ => d) φ
  simp only [Lib.N25_2.regular_apply (P202.locInt_const _ _), integral_const_mul]
  ring

theorem gff_map_fieldHeightEquiv {U : Window} (hU : LQGMetric.ZBAdmissible U) (c d : ℝ) :
    (gffLaw U (fun _ => c)).map (fieldHeightEquiv U d) = gffLaw U (fun _ => c + d) := by
  apply Lib.N27_1Fin.map_eq_gff hU (P202.locInt_const _ _)
  apply (Lib.N25_2.gff_iff (P202.locInt_const _ _)).2
  refine ⟨P202.isProbability_gff hU c, (fieldHeightEquiv U d).measurable, ?_⟩
  have he : (fun T : Fld U => fieldHeightEquiv U d T - regular U (fun _ => c + d)) =
      fun T => T - regular U (fun _ => c) := by
    funext T
    change T + regular U (fun _ => d) - _ = _
    rw [regular_const_add]
    abel
  rw [he]
  exact Lib.N25_2.isZeroBoundaryGFF_gffLaw hU (P202.locInt_const _ _)

def couplingHeightEquiv (U : Window) (d : ℝ) : (Fld U × Layer) ≃ᵐ (Fld U × Layer) :=
  (fieldHeightEquiv U d).prodCongr (layerHeightEquiv d)

theorem layerMean_heightShift {U : Window} {A : Layer} {z : ℂ}
    (hz : z ∈ points U \ A.trace) (d : ℝ) :
    layerMean U (layerHeightShift d A) z = layerMean U A z + d := by
  obtain ⟨i, hi⟩ := P202.exists_cell hz
  rw [P202.layerMean_of_mem (show z ∈ points (cell U (layerHeightShift d A) i) from hi),
    P202.layerMean_of_mem hi]
  rfl

#print axioms gff_map_fieldHeightEquiv

end CriticalFK.P38
