import CriticalFK.P25Exist

/-! P609: dilations as charts, and a splitting with other dilations of its charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P609
open CriticalFK.P25

theorem dil_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt (a * z) := rfl
theorem dil_pole (a : ℝ) : dilation a pole = pole := rfl
theorem dil_co (a : ℝ) (z : ℂ) : localCoord (dilation a) z = a * z := rfl

theorem mul_H {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ H) : (a : ℂ) * z ∈ H := by
  show 0 < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos ha hz

theorem dil_cont {a : ℝ} (ha : 0 < a) : Continuous (dilation a) :=
  OnePoint.continuous_map (continuous_const.mul continuous_id) (by
    rw [coclosedCompact_eq_cocompact]; exact tendsto_cocompact_mul_left₀ (Complex.ofReal_ne_zero.2 ha.ne'))

theorem dil_comp (a b : ℝ) : dilation a ∘ dilation b = dilation (a * b) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * ((b : ℂ) * z)) = pt (((a * b : ℝ) : ℂ) * z)
    push_cast; rw [mul_assoc]

theorem dil_one : dilation 1 = id := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; simp

theorem dil_inj {a : ℝ} (ha : 0 < a) : Function.Injective (dilation a) :=
  Function.LeftInverse.injective (g := dilation a⁻¹) fun x => by
    show (dilation a⁻¹ ∘ dilation a) x = x
    rw [dil_comp, inv_mul_cancel₀ ha.ne', dil_one]; rfl

theorem gd_dil {a : ℝ} (ha : 0 < a) : Gd (dilation a) where
  cont := (dil_cont ha).continuousOn
  inj := (dil_inj ha).injOn
  maps := by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, mul_H ha hz, rfl⟩
  diff := (differentiable_id.const_mul (a : ℂ)).differentiableOn

theorem V_dil {a : ℝ} (ha : 0 < a) : V (dilation a) = H := by
  refine Subset.antisymm (gd_dil ha).V_sub fun z hz => ⟨((a⁻¹ : ℝ) : ℂ) * z, mul_H (inv_pos.2 ha) hz, ?_⟩
  show (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

theorem V_comp_dil (f : SphereMap) {a : ℝ} (ha : 0 < a) : V (f ∘ dilation a) = V f := by
  rw [V_comp (gd_dil ha), V_dil ha]; rfl

theorem two_dil (x y : ℝ) {a : ℝ} (ha : 0 < a) (z : ℂ) : two x y ((a : ℂ) * z) = two x y z := by
  unfold two; rw [Complex.arg_real_mul z ha]

/-- The splitting with other dilations of the charts. -/
def dls (S : Spl) (δ : Ix → ℝ) : Spl := { S with kid := fun i c => S.kid i c ∘ dilation (δ i) }

theorem dls_reg {S : Spl} {δ : Ix → ℝ} (hδ : ∀ i, 0 < δ i) (c : Curve) : (dls S δ).reg c = S.reg c :=
  iUnion_congr fun i => iUnion_congr fun _ => V_comp_dil _ (hδ i)

theorem dls_ok {S : Spl} {x : ℝ × ℝ} {B : ℝ} (h : S.Ok x B) {δ : Ix → ℝ} (hδ : ∀ i, 0 < δ i) : (dls S δ).Ok x B where
  prob := h.prob
  mok := h.mok
  mkid i z := h.mkid i _
  gd i c := (h.gd i c).comp (gd_dil (hδ i))
  disj c i j hij hi hj := by
    show Disjoint (V (S.kid i c ∘ dilation (δ i))) (V (S.kid j c ∘ dilation (δ j)))
    rw [V_comp_dil _ (hδ i), V_comp_dil _ (hδ j)]; exact h.disj c i j hij hi hj
  hit z hz := by simp only [dls_reg hδ]; exact h.hit z hz
  bd := h.bd
  bx := h.bx
  mM := h.mM
  val := by
    filter_upwards [h.val] with c hc i hi z hz
    have h1 := hc i hi _ (mul_H (hδ i) hz)
    rw [two_dil _ _ (hδ i)] at h1
    exact h1
  id Φ := by simp only [dls_reg hδ]; exact h.id Φ

end CriticalFK.P609
