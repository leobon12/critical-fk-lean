import CriticalFK.P106Unique
import CriticalFK.P101TailKernel

/-! P106: the deterministic clauses of U4.4-tail: the averaging kernels, the
extension of the tail chart over the edges with all derivatives, and the slab
which the chart maps before the level `n`. -/
noncomputable section
open Set Filter Topology IGBlueprint MoT MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P106
open CriticalFK.S05

/-! ### The kernels -/

theorem bump_nonneg (x : ℝ) : 0 ≤ smoothBump x := by
  unfold smoothBump; split_ifs <;> positivity

theorem bump_zero {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : smoothBump x = 0 := ite_eq_right hx

theorem bump_cont : Continuous smoothBump := P101.smoothBump_smooth.continuous

theorem bump_compact : HasCompactSupport smoothBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => by
    by_contra h
    exact hx (bump_zero fun h' => h (Ioo_subset_Icc_self h'))

theorem bump_int : Integrable smoothBump := bump_cont.integrable_of_hasCompactSupport bump_compact

theorem bump_pos : 0 < ∫ x, smoothBump x := by
  refine bump_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero bump_compact bump_nonneg (x := 1 / 2) ?_
  unfold smoothBump
  rw [ite_eq_left (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)]
  exact (Real.exp_pos _).ne'

theorem kernel_eq {v : ℝ} (hv : 0 < v) :
    tailKernel v = fun y => v / (∫ x, smoothBump x) * smoothBump (v * y + (2 - v * v)) := by
  funext y
  unfold tailKernel
  rw [ite_eq_left hv]
  congr 2; ring

theorem kernel_nonneg {v : ℝ} (hv : 0 < v) (y : ℝ) : 0 ≤ tailKernel v y := by
  rw [kernel_eq hv]
  exact mul_nonneg (div_nonneg hv.le bump_pos.le) (bump_nonneg _)

theorem kernel_mass {v : ℝ} (hv : 0 < v) : ∫ y, tailKernel v y = 1 := by
  have h1 : (∫ y, smoothBump (v * y + (2 - v * v))) = v⁻¹ * ∫ x, smoothBump x := by
    have h2 := Measure.integral_comp_mul_left (fun x => smoothBump (x + (2 - v * v))) v
    rw [integral_add_right_eq_self smoothBump, abs_of_pos (inv_pos.2 hv), smul_eq_mul] at h2
    exact h2
  rw [kernel_eq hv, integral_const_mul, h1]
  have := bump_pos.ne'
  field_simp

theorem kernel_support {v : ℝ} (hv : 0 < v) :
    tsupport (tailKernel v) ⊆ Icc (v - 2 / v) (v - 1 / v) := by
  refine closure_minimal (fun y hy => ?_) isClosed_Icc
  have h1 : v * y + (2 - v * v) ∈ Ioo (0 : ℝ) 1 := by
    by_contra h
    refine hy ?_
    rw [kernel_eq hv]
    simp only [bump_zero h, mul_zero]
  have e2 : v * (v - 2 / v) = v * v - 2 := by field_simp
  have e1 : v * (v - 1 / v) = v * v - 1 := by field_simp
  constructor
  · refine le_of_mul_le_mul_left ?_ hv
    linarith [h1.1]
  · refine le_of_mul_le_mul_left ?_ hv
    linarith [h1.2]

/-! ### The chart -/

variable {g : Geometry}

/-- The first clause: the extension over the edges and its derivatives. -/
theorem extension_clause (γ : ℝ) (h : S04.StripField) (hg : Gen g) (t : ℝ≥0) :
    ∃ G : ℂ → ℂ, ∃ R : ℝ, ∃ ε : ℝ, 0 < ε ∧
      DifferentiableOn ℂ G {z | R < z.re ∧ -ε < z.im ∧ z.im < Real.pi + ε} ∧
      EqOn G (tailChart γ h g t) {z | R < z.re ∧ z ∈ points quantumStrip} ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ V : ℝ, ∀ z : ℂ, V < z.re → 0 ≤ z.im → z.im ≤ Real.pi →
        ‖iteratedDeriv k (fun w => G w - w) z‖ ≤ C * Real.exp (-z.re) := by
  obtain ⟨E, R, C, -, hd, hb, he⟩ := tc_tail hg (completeAt γ (fieldParent h) g t)
  refine ⟨fun z => z + E z, R, 1, one_pos, ?_, fun z hz => ?_, fun k => ?_⟩
  · exact differentiableOn_id.add (hd.mono fun z hz => hz.1)
  · rw [tailChart_eq γ h hg t hz.2, he z hz.2 hz.1]
  · obtain ⟨C', hC', hk⟩ := deriv_decay hd hb k
    refine ⟨C', hC', R + 1, fun z hz _ _ => ?_⟩
    simp only [add_sub_cancel_left]
    exact hk z hz

/-- The second clause: the slab of the kernel is mapped before the level `n`. -/
theorem slab_clause (γ : ℝ) (h : S04.StripField) (hg : Gen g) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ tsupport (tailKernel n), ∀ a ∈ Ioo (0 : ℝ) Real.pi,
      (tailChart γ h g t ((y : ℂ) + a * Complex.I)).re < n := by
  obtain ⟨E, R, C, hC, -, hb, he⟩ := tc_tail hg (completeAt γ (fieldParent h) g t)
  have h1 : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x) * (C * Real.exp 2)) atTop (𝓝 (0 * (C * Real.exp 2))) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).mul_const _
  rw [zero_mul] at h1
  have h2 := (h1.eventually_lt_const one_pos).and
    ((eventually_gt_atTop (R + 2)).and (eventually_ge_atTop 1))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h2] with n hn y hy a ha
  obtain ⟨h3, h4, h5⟩ := hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h6 := kernel_support hn0 hy
  have h7 : 2 / (n : ℝ) ≤ 2 := div_le_self (by norm_num) h5
  set z : ℂ := (y : ℂ) + a * Complex.I with hz
  have hre : z.re = y := by simp [hz]
  have him : z.im = a := by simp [hz]
  have hzs : z ∈ points quantumStrip := mem_strip.2 (by rw [him]; exact ha)
  have hzR : R < z.re := by rw [hre]; linarith [h6.1]
  rw [tailChart_eq γ h hg t hzs, he z hzs hzR, Complex.add_re, hre]
  have h8 := ((Complex.re_le_norm (E z)).trans (hb z hzR))
  rw [hre] at h8
  have h9 : C * Real.exp (-y) ≤ C * (Real.exp 2 * Real.exp (-(n : ℝ))) := by
    rw [← Real.exp_add]
    gcongr
    linarith [h6.1]
  have h10 : C * (Real.exp 2 * Real.exp (-(n : ℝ))) < 1 / n := by
    rw [lt_div_iff₀ hn0]
    calc _ = (n : ℝ) ^ 1 * Real.exp (-n) * (C * Real.exp 2) := by ring
      _ < 1 := h3
  linarith [h6.2]

end CriticalFK.P106
