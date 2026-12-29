import CriticalFK.P38ExpectedNode
import CriticalFK.P38PointBranch
import CriticalFK.P38TreeEnergy

/-! Fresh-domain expectation inequalities along the branch of a fixed point.
The branch is selected from the actual tree, so a deterministic-domain null set
is never applied directly at a random domain. Instead we sum the measurable
node inequalities over the unique node of each generation containing the point. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

def pointGuard (z : ℂ) (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (V : Window) (c : ℝ) (k : Fld V) : ℝ≥0∞ :=
  if z ∈ points V then f V c k else 0

theorem measurable_pointGuard (z : ℂ)
    {f : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) : MeasurableLocalFunction (pointGuard z f) := by
  classical
  intro W
  have hz : MeasurableSet {p : Window × ℝ × Fld W | z ∈ points p.1} :=
    (measurable_fst.prodMk measurable_const) MoT.S05M2.meas_mem
  have hh : Measurable (fun p : Window × ℝ × Fld W =>
      if z ∈ points p.1 then
        (if p.1 ≤ W then f p.1 p.2.1 (restrictField p.1 p.2.2) else 0) else 0) :=
    (hf W).ite hz measurable_const
  convert hh using 1
  funext p
  simp only [pointGuard]
  split_ifs <;> rfl

def pointFunction (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (z : ℂ) (n : ℕ) (U : Window) (c : ℝ) (k : Fld U) : ℝ≥0∞ :=
  f (pointState U c k z n).1 (pointState U c k z n).2
    (restrictField (pointState U c k z n).1 k)

theorem pointFunction_eq_levelSum
    (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    {U : Window} {c : ℝ} {k : Fld U} {z : ℂ} {n : ℕ}
    (hv : ActiveNode U c k (pointAddress U c k z n) ∧
      z ∈ points (pointState U c k z n).1) :
    pointFunction f z n U c k =
      ∑' s : TreeLevel n, nodeFunction (pointGuard z f) s.1 U c k := by
  let t : TreeLevel n := ⟨pointAddress U c k z n, pointAddress_length U c k z n⟩
  symm
  calc
    _ = nodeFunction (pointGuard z f) t.1 U c k := by
      apply tsum_eq_single t
      intro s hst
      by_cases ha : ActiveNode U c k s.1
      · have hz : z ∉ points (nodeState U c k s.1).1 := by
          intro hz
          apply hst
          exact Subtype.ext (point_node_unique (s.2.trans t.2.symm) hz hv.2)
        simp only [nodeFunction, if_pos ha, pointGuard, if_neg hz]
      · simp only [nodeFunction, if_neg ha]
    _ = _ := by
      change (if ActiveNode U c k (pointAddress U c k z n) then
        pointGuard z f (pointState U c k z n).1 (pointState U c k z n).2
          (restrictField (pointState U c k z n).1 k) else 0) = _
      simp only [if_pos hv.1, pointGuard, if_pos hv.2, pointFunction]

theorem pointFunction_lintegral_eq_tsum (hF : TwoValuedFamilySpec twoValuedFamily)
    {f : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) {U : Window} (hU : P25.BoundedDisk U)
    (c : ℝ) {z : ℂ} (hz : z ∈ points U) (n : ℕ) :
    (∫⁻ k, pointFunction f z n U c k ∂gffLaw U (fun _ => c)) =
      ∑' s : TreeLevel n, ∫⁻ k, nodeFunction (pointGuard z f) s.1 U c k
        ∂gffLaw U (fun _ => c) := by
  calc
    _ = ∫⁻ k, ∑' s : TreeLevel n, nodeFunction (pointGuard z f) s.1 U c k
        ∂gffLaw U (fun _ => c) := by
      apply lintegral_congr_ae
      filter_upwards [ae_pointAddress_valid hF hU c hz] with k hk
      exact pointFunction_eq_levelSum f (hk n)
    _ = _ := lintegral_tsum fun s =>
      (measurable_localFunction_at
        (measurable_nodeFunction hF (measurable_pointGuard z hf) s.1) U c).aemeasurable

theorem pointFunction_expectation_le (hF : TwoValuedFamilySpec twoValuedFamily)
    {B : Window} {z : ℂ} {f g : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (hg : MeasurableLocalFunction g)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → V ≤ B → z ∈ points V → ∀ c : ℝ,
      (∫⁻ k, f V c k ∂gffLaw V (fun _ => c)) ≤
        ∫⁻ k, g V c k ∂gffLaw V (fun _ => c))
    {U : Window} (hU : P25.BoundedDisk U) (hUB : U ≤ B)
    (c : ℝ) (hz : z ∈ points U) (n : ℕ) :
    (∫⁻ k, pointFunction f z n U c k ∂gffLaw U (fun _ => c)) ≤
      ∫⁻ k, pointFunction g z n U c k ∂gffLaw U (fun _ => c) := by
  rw [pointFunction_lintegral_eq_tsum hF hf hU c hz,
    pointFunction_lintegral_eq_tsum hF hg hU c hz]
  apply ENNReal.tsum_le_tsum
  intro s
  refine nodeFunction_expectation_le hF (measurable_pointGuard z hf)
    (measurable_pointGuard z hg) ?_ s.1 U hU hUB c
  intro V hV hVB d
  by_cases hv : z ∈ points V
  · simpa only [pointGuard, if_pos hv] using hfresh V hV hVB hv d
  · simp only [pointGuard, if_neg hv, lintegral_zero, le_refl]

#print axioms pointFunction_expectation_le

end CriticalFK.P38
