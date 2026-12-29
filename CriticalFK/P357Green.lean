import CriticalFK.P201GreenC
import CriticalFK.P201Cells

/-! The Green variance of a test on a window all of whose components are small. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
  LQGMetric.MarkovGauss LQGMetric.MarkovHarm QuantumZipper.GermZeroOne InteractingSLE.GFF
open scoped RealInnerProductSpace ENNReal
namespace CriticalFK.P357
open P201

/-- The constant of Poincaré's inequality for the unit scale. -/
def pc : ℝ := 8 * Real.pi

theorem pc_pos : 0 < pc := by unfold pc; positivity

/-- Poincaré's inequality in a disk, with its scale. -/
theorem poincare_ball {a : ℂ} {r : ℝ} (hr : 0 < r) {U : Set ℂ} (hU : U ⊆ Metric.ball a r) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace U) : ∫ z, f z ^ 2 ≤ (pc * r ^ 2) * dirichletEnergyOn U f := by
  set b : ℂ := ((2 * r : ℝ) : ℂ) with hb
  have hbn : ‖b‖ = 2 * r := by rw [hb, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h0 : ∀ z, f z ≠ 0 → ‖z - a‖ < r := fun z hz => by
    have := hU (hf.2.2 (subset_tsupport f hz)); rwa [Metric.mem_ball, dist_eq_norm] at this
  have h1 := Lib.N25_2.integral_sq_translate_le (hf.1.of_le (by exact_mod_cast le_top)) hf.2.1 0 b
  have hE : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = (2 * Real.pi) * dirichletEnergyOn U f := by
    have : dirichletEnergyOn U f = (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
      unfold dirichletEnergyOn; congr 1
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have h0 : f =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.1 fun hts => hz (hf.2.2 hts)
      rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
    rw [this]; field_simp
  rw [zero_sub, norm_neg, hbn, hE] at h1
  have hc : Continuous f := hf.1.continuous
  have hcs : HasCompactSupport fun u => (f (u + 0) - f (u + b)) ^ 2 := by
    have a1 : HasCompactSupport fun u => f (u + 0) := by simpa using hf.2.1
    have a2 : HasCompactSupport fun u => f (u + b) :=
      hf.2.1.comp_homeomorph (Homeomorph.addRight b)
    exact (a1.sub a2).comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hcs' : HasCompactSupport fun u => f u ^ 2 :=
    hf.2.1.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  refine le_trans (integral_mono ((hc.pow 2).integrable_of_hasCompactSupport hcs')
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) hcs) fun u => ?_)
    (h1.trans_eq (by unfold pc; ring))
  show f u ^ 2 ≤ (f (u + 0) - f (u + b)) ^ 2
  rw [add_zero]
  by_cases hu : f u = 0
  · rw [hu]; nlinarith [sq_nonneg (f (u + b))]
  · have : f (u + b) = 0 := by
      by_contra h
      have a1 := h0 _ hu
      have a2 := h0 _ h
      have : ‖b‖ ≤ ‖u + b - a‖ + ‖u - a‖ := by simpa using norm_sub_le (u + b - a) (u - a)
      linarith
    rw [this, sub_zero]

section
variable {U : Window} (hU : Bornology.IsBounded (points U))
include hU

/-- The variance on a window inside a disk. -/
theorem gv_ball {W : Window} (hW : W ≤ U) (φ : Test U) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hs : (W : Set ℂ) ⊆ Metric.ball a r) :
    gv (W : Set ℂ) φ ≤ (pc * r ^ 2) * ∫ z in (W : Set ℂ), φ z ^ 2 := by
  have hC : 0 < pc * r ^ 2 := by have := pc_pos; positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, hf, h⟩ := dual_ge hU hW φ hε
  have i1 := poincare_ball hr hs hf
  generalize pc * r ^ 2 = C at *
  generalize gv (W : Set ℂ) φ = g at *
  have hfi : Integrable fun z => f z ^ 2 := sq_int hf.1.continuous hf.2.1
  have hc : Continuous (φ : ℂ → ℝ) := φ.continuous
  have hφs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  generalize (φ : ℂ → ℝ) = p at *
  have hφi : Integrable fun z => p z ^ 2 := sq_int hc hφs
  have i2 := young W.isOpen.measurableSet hC hfi hφi (zs_int hf hc) fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
  have i3 : C⁻¹ * ∫ z, f z ^ 2 ≤ dirichletEnergyOn (W : Set ℂ) f := by
    rw [inv_mul_le_iff₀ hC]; exact i1
  linarith

/-- The first cells of a window. -/
def pu (W : Window) : ℕ → Window
  | 0 => ⊥
  | n + 1 => pu W n ⊔ cel W n

omit hU in
theorem mem_pu {W : Window} {n : ℕ} {z : ℂ} : z ∈ pu W n ↔ ∃ i < n, z ∈ cel W i := by
  induction n with
  | zero => simp [pu]
  | succ n ih =>
      show z ∈ (pu W n : Set ℂ) ∪ cel W n ↔ _
      rw [mem_union]
      constructor
      · rintro (h | h)
        · obtain ⟨i, hi, hz⟩ := ih.1 h; exact ⟨i, hi.trans n.lt_succ_self, hz⟩
        · exact ⟨n, n.lt_succ_self, h⟩
      · rintro ⟨i, hi, hz⟩
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
        · exact Or.inl (ih.2 ⟨i, h, hz⟩)
        · exact Or.inr hz

/-- **The variance on a window with small components.** -/
theorem gv_cells {W : Window} (hW : W ≤ U) (φ : Test U) {r : ℝ} (hr : 0 < r)
    (hs : ∀ n, idx W n → ∃ a, (cel W n : Set ℂ) ⊆ Metric.ball a r) :
    gv (W : Set ℂ) φ ≤ (pc * r ^ 2) * ∫ z, φ z ^ 2 := by
  have hC : 0 < pc * r ^ 2 := by have := pc_pos; positivity
  have hφi : Integrable fun z => φ z ^ 2 := sq_int φ.continuous φ.hasCompactSupport
  have hle : ∀ n, pu W n ≤ W := fun n z hz => by
    obtain ⟨i, -, h⟩ := mem_pu.1 hz; exact cel_le _ _ h
  have hcel : ∀ n, gv (cel W n : Set ℂ) φ ≤ (pc * r ^ 2) * ∫ z in (cel W n : Set ℂ), φ z ^ 2 := by
    intro n
    by_cases hn : idx W n
    · obtain ⟨a, ha⟩ := hs n hn
      exact gv_ball hU ((cel_le _ _).trans hW) φ hr ha
    · have e : cel W n = ⊥ := ite_eq_right hn
      have := gv_ball hU (W := cel W n) ((cel_le _ _).trans hW) φ (a := 0) hr (by rw [e]; simp)
      exact this
  have key : ∀ n, gv (pu W n : Set ℂ) φ ≤ (pc * r ^ 2) * ∫ z in (pu W n : Set ℂ), φ z ^ 2 := by
    intro n
    induction n with
    | zero => exact gv_ball hU (W := pu W 0) ((hle 0).trans hW) φ (a := 0) hr (by simp [pu])
    | succ n ih =>
        have hd : Disjoint (pu W n : Set ℂ) (cel W n) := disjoint_left.2 fun z h1 h2 => by
          obtain ⟨i, hi, h3⟩ := mem_pu.1 h1
          have := (mem_cel.1 h3).2.1.symm.trans (mem_cel.1 h2).2.1
          omega
        have e : (pu W (n + 1) : Set ℂ) = (pu W n : Set ℂ) ∪ cel W n := rfl
        rw [e, gv_union hU hd ((hle n).trans hW) ((cel_le _ _).trans hW) φ,
          setIntegral_union hd (cel W n).isOpen.measurableSet hφi.integrableOn hφi.integrableOn, mul_add]
        exact add_le_add ih (hcel n)
  have hu : (⋃ n, (pu W n : Set ℂ)) = W := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, h⟩; exact hle n h
    · intro hz; exact ⟨ix W z + 1, mem_pu.2 ⟨_, Nat.lt_succ_self _, mem_cel_ix hz⟩⟩
  have hm : Monotone (pu W) := monotone_nat_of_le_succ fun n => le_sup_left
  have h1 := gv_iSup hU hm (fun n => (hle n).trans hW) φ
  rw [hu] at h1
  refine le_of_tendsto' h1 fun n => (key n).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact setIntegral_le_integral hφi (ae_of_all _ fun z => sq_nonneg _)

end
end CriticalFK.P357
