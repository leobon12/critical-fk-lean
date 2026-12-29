import CriticalFK.S21DefsWitness
import CriticalFK.P666ScaleCore
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! P583: the error sequences and the sizes of the scales (p.209). -/
noncomputable section
open Filter Topology
namespace CriticalFK.P583

/-- Number of labels per unit of `N`. -/
def labelErr (d : ℕ) (b g : ℝ) (N K : ℕ) : ℝ := 3 * d / N + 2 * d * b / (g * K)

theorem labelErr_uniform (d : ℕ) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) {N K : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hK : Tendsto K atTop atTop) :
    S21.UniformError fun n => labelErr d b g (N n) (K n) := by
  refine ⟨fun n => by unfold labelErr; positivity, ?_⟩
  have h1 : Tendsto (fun n => 3 * (d:ℝ) / (N n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have h2 : Tendsto (fun n => 2 * (d:ℝ) * b / (g * (K n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hK).const_mul_atTop hg)
  simpa [labelErr] using h1.add h2

theorem labels_le {d N K J p : ℕ} {b g : ℝ} (hb : 0 < b) (hg : 0 < g) (hN : 0 < N)
    (hK : 0 < K) (hJ : J = ⌊b * N / g⌋₊) (hp : p ≤ J / K + 1) :
    (d : ℝ) + 2 * (p * d) ≤ labelErr d b g N K * N := by
  have h1 : (p : ℝ) ≤ b * N / g / K + 1 := by
    have h2 : (p : ℝ) ≤ ((J / K : ℕ) : ℝ) + 1 := by exact_mod_cast hp
    have h3 : ((J / K : ℕ) : ℝ) ≤ J / K := Nat.cast_div_le
    have h4 : (J : ℝ) ≤ b * N / g := by rw [hJ]; exact Nat.floor_le (by positivity)
    have h5 : (J : ℝ) / K ≤ b * N / g / K := by gcongr
    linarith
  have h6 : labelErr d b g N K * N = d + 2 * ((b * N / g / K + 1) * d) := by
    unfold labelErr
    field_simp; ring
  rw [h6]
  gcongr

/-- The error of the sum of the payments. -/
def payErr (B x : ℝ) : ℝ := |x * B + (x * Real.log (1+x) - 2 * (x * Real.log x))|

theorem payErr_uniform (B : ℝ) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    S21.UniformError fun n => payErr B (x n) := by
  refine ⟨fun n => abs_nonneg _, ?_⟩
  have h1 : ContinuousAt (fun x : ℝ => Real.log (1+x)) 0 :=
    ContinuousAt.log (by fun_prop) (by norm_num)
  have h2 : ContinuousAt (payErr B) 0 :=
    ((continuousAt_id.mul continuousAt_const).add ((continuousAt_id.mul h1).sub
      (Real.continuous_mul_log.continuousAt.const_mul 2))).abs
  have h3 := h2.tendsto.comp hx
  simpa [payErr, Function.comp_def] using h3

/-- The exponent of `frame_payment` is `o(N+V)`. -/
theorem exponent_le {C₀ x q r₉ D tol N V g S m d' b : ℝ} (hC : 0 ≤ C₀) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : 0 ≤ q) (h9 : 0 ≤ r₉) (hD : 0 ≤ D) (hN : 0 ≤ N) (hg : 1 ≤ g)
    (hS : 0 ≤ S) (hV : V = g * S) (hm0 : 0 ≤ m) (hd : 0 ≤ d') (hm : d' + 2 * m ≤ x * N)
    (hb : b ≤ tol * (N + g * S)) :
    C₀ * (d' + 2 * m) + ((m * Real.log (1/x) + x * (D * (2 * m + q * (r₉ * S)))) +
      (x * b + m * Real.log (1 + 1/x))) ≤
      payErr (C₀ + D * (2 + q * r₉) + tol) x * (N + V) := by
  have hSV : S ≤ V := by rw [hV]; nlinarith
  have hT : 0 ≤ N + V := by linarith
  have hxN : x * N ≤ x * (N + V) := mul_le_mul_of_nonneg_left (by linarith) hx.le
  have hmT : m ≤ x * (N + V) := by linarith
  have hmT' : m ≤ N + V := by nlinarith
  have l1 : Real.log (1/x) = -Real.log x := by rw [one_div, Real.log_inv]
  have l2 : Real.log (1 + 1/x) = Real.log (1+x) - Real.log x := by
    rw [← Real.log_div (by linarith) hx.ne']; congr 1; field_simp; ring
  have p1 : 0 ≤ Real.log (1/x) := Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
  have p2 : 0 ≤ Real.log (1 + 1/x) :=
    Real.log_nonneg (by linarith [show 0 < 1/x by positivity])
  have a1 : C₀ * (d' + 2 * m) ≤ C₀ * (x * (N + V)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have a2 : m * Real.log (1/x) ≤ x * (N+V) * Real.log (1/x) := mul_le_mul_of_nonneg_right hmT p1
  have a3 : m * Real.log (1+1/x) ≤ x * (N+V) * Real.log (1+1/x) :=
    mul_le_mul_of_nonneg_right hmT p2
  have a4 : x * (D * (2 * m + q * (r₉ * S))) ≤ x * (D * ((2 + q * r₉) * (N+V))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hD) hx.le
    have := mul_le_mul_of_nonneg_left (show S ≤ N+V by linarith) (mul_nonneg hq h9)
    linarith
  have a5 : x * b ≤ x * (tol * (N+V)) := by
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    rw [hV]; exact hb
  calc _ ≤ (x * (C₀ + D * (2 + q * r₉) + tol) + (x * Real.log (1+x) - 2 * (x * Real.log x))) *
        (N+V) := by rw [l1] at a2 ⊢; rw [l2] at a3 ⊢; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hT

/-- A large logarithm makes the width and the natural size large. -/
theorem large {r M : ℝ} (hr : 0 < r) (hM : 7 ≤ M) (h : M ≤ Real.log r) :
    M ≤ r ∧ 1 ≤ 2 / Real.pi^2 * r * Real.log r := by
  have h1 := Real.add_one_le_exp (Real.log r)
  rw [Real.exp_log hr] at h1
  refine ⟨by linarith, ?_⟩
  have h2 : Real.pi^2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have h3 : 0 < Real.pi^2 := by positivity
  rw [show 2 / Real.pi^2 * r * Real.log r = 2 * (r * Real.log r) / Real.pi^2 by ring, le_div_iff₀ h3]
  nlinarith

end CriticalFK.P583
