import CriticalFK.P38CellTransfer
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Transfer of nonnegative expectations through a random first cell.
The transfer uses the conditional field law and joint measurability in
the observed layer. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

theorem lintegral_graph_fibre {U : Window} {μ : Measure (Fld U)} {F : Fld U → Layer}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hF : Measurable F) (hP : P = μ.map (fun k => (k, F k)))
    {f : Layer × Fld U → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ k, f (F k, k) ∂μ = ∫⁻ x, ∫⁻ k, f (x.2, k) ∂P202.fibre U P x.2 ∂P := by
  calc
    _ = ∫⁻ x, f (x.2, x.1) ∂P := by
      rw [hP]
      exact (lintegral_map (hf.comp measurable_swap) (measurable_id.prodMk hF)).symm
    _ = ∫⁻ p, f p ∂P.map Prod.swap :=
      (lintegral_map hf measurable_swap).symm
    _ = ∫⁻ A, ∫⁻ k, f (A, k) ∂P202.fibre U P A ∂P.map Prod.snd := by
      rw [← P202.fibre_joint, Measure.lintegral_compProd hf]
    _ = _ := lintegral_map hf.lintegral_kernel_prod_right' measurable_snd

theorem lintegral_graph_le_of_fibre {U : Window} {μ : Measure (Fld U)} {F : Fld U → Layer}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hF : Measurable F) (hP : P = μ.map (fun k => (k, F k)))
    {f g : Layer × Fld U → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ x ∂P, (∫⁻ k, f (x.2, k) ∂P202.fibre U P x.2) ≤
      ∫⁻ k, g (x.2, k) ∂P202.fibre U P x.2) :
    (∫⁻ k, f (F k, k) ∂μ) ≤ ∫⁻ k, g (F k, k) ∂μ := by
  rw [lintegral_graph_fibre hF hP hf, lintegral_graph_fibre hF hP hg]
  exact lintegral_mono_ae h

/-- A jointly measurable function of a subdomain, a boundary height, and
the restricted field. The inclusion guard excludes junk restrictions. -/
def MeasurableLocalFunction (f : (V : Window) → ℝ → Fld V → ℝ≥0∞) : Prop :=
  ∀ W : Window, Measurable fun p : Window × ℝ × Fld W =>
    if p.1 ≤ W then f p.1 p.2.1 (restrictField p.1 p.2.2) else 0

theorem measurable_localFunction_at {f : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (V : Window) (c : ℝ) : Measurable (f V c) := by
  have hm := (hf V).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
    Measurable fun k : Fld V => ((V, c, k) : Window × ℝ × Fld V))
  change Measurable (fun k : Fld V =>
    if V ≤ V then f V c (restrictField V k) else 0) at hm
  simpa only [le_refl, ite_true, P202.restrict_self] using hm

def cellFunction (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (U : Window) (i : ℕ) (p : Layer × Fld U) : ℝ≥0∞ :=
  if CellIndex U p.1 i then
    f (cell U p.1 i) (p.1.label i) (restrictField (cell U p.1 i) p.2) else 0

theorem measurable_cellFunction {f : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (U : Window) (i : ℕ) :
    Measurable (cellFunction f U i) := by
  have hA : Measurable fun p : Layer × Fld U => (U, p.1) :=
    measurable_const.prodMk measurable_fst
  have hc := (P202.measurable_cell i).comp hA
  have hl : Measurable fun p : Layer × Fld U => p.1.label i :=
    (P202.measurable_label_apply i).comp measurable_fst
  have hm := (hf U).comp (hc.prodMk (hl.prodMk measurable_snd))
  have hm' : Measurable fun p : Layer × Fld U =>
      f (cell U p.1 i) (p.1.label i) (restrictField (cell U p.1 i) p.2) := by
    change Measurable (fun p : Layer × Fld U => if cell U p.1 i ≤ U then
      f (cell U p.1 i) (p.1.label i) (restrictField (cell U p.1 i) p.2) else 0) at hm
    simpa only [P202.cell_le', ite_true] using hm
  exact hm'.ite (hA (P202.measurableSet_cellIndex i)) measurable_const

theorem cellFunction_expectation_le (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hU : P25.BoundedDisk U) (hUB : U ≤ B)
    {f g : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (hg : MeasurableLocalFunction g)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → V ≤ B → ∀ c : ℝ,
      (∫⁻ k, f V c k ∂gffLaw V (fun _ => c)) ≤ ∫⁻ k, g V c k ∂gffLaw V (fun _ => c))
    (c : ℝ) (i : ℕ) :
    (∫⁻ k, cellFunction f U i (rootLayer U c k, k) ∂gffLaw U (fun _ => c)) ≤
      ∫⁻ k, cellFunction g U i (rootLayer U c k, k) ∂gffLaw U (fun _ => c) := by
  let P := (gffLaw U (fun _ => c)).map (fun k => (k, rootLayer U c k))
  have hP := (rootLayer_map hF hU c).2
  have : IsProbabilityMeasure P := hP.1
  apply lintegral_graph_le_of_fibre (measurable_rootLayer hF U c) (P := P) rfl
    (measurable_cellFunction hf U i) (measurable_cellFunction hg U i)
  filter_upwards [hP.2.2.1, P202.fibre_cell (P202.admissible_of_dirichlet (Or.inl hU)) hP]
    with x hx hcell
  by_cases hi : CellIndex U x.2 i
  · have hV := boundedDisk_cell hU hx.1 hx.2.2.1 hi
    have hb := hfresh (cell U x.2 i) hV ((P202.cell_le' U x.2 i).trans hUB) (x.2.label i)
    rw [← hcell i hi] at hb
    have hmf := measurable_localFunction_at hf (cell U x.2 i) (x.2.label i)
    have hmg := measurable_localFunction_at hg (cell U x.2 i) (x.2.label i)
    have hres := Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i)
    have hef := lintegral_map hmf hres (μ := P202.fibre U P x.2)
    have heg := lintegral_map hmg hres (μ := P202.fibre U P x.2)
    rw [hef, heg] at hb
    simpa only [cellFunction, if_pos hi] using hb
  · simp only [cellFunction, if_neg hi, lintegral_zero, le_refl]

#print axioms cellFunction_expectation_le

end CriticalFK.P38
