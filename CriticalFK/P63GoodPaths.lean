import CriticalFK.P63RadialBasic

/-! Polynomially bounded paths and a measurable version of the planar radial field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real Classical

namespace CriticalFK.P63

open MoT MoT.S06O2 MoT.Pf.S24_N7

theorem good_zero : GoodPath (fun _ : ℝ => (0 : ℝ)) :=
  ⟨continuous_const, 0, le_rfl, by simp⟩

theorem good_add {X Y : ℝ → ℝ} (hX : GoodPath X) (hY : GoodPath Y) :
    GoodPath (fun t => X t + Y t) := by
  obtain ⟨hXc, C, hC, hX⟩ := hX
  obtain ⟨hYc, D, hD, hY⟩ := hY
  refine ⟨hXc.add hYc, C + D, add_nonneg hC hD, fun t => ?_⟩
  calc |X t + Y t| ≤ |X t| + |Y t| := abs_add_le _ _
    _ ≤ C * (1 + |t|) ^ 3 + D * (1 + |t|) ^ 3 := add_le_add (hX t) (hY t)
    _ = (C + D) * (1 + |t|) ^ 3 := by ring

theorem good_mul {X : ℝ → ℝ} (hX : GoodPath X) (c : ℝ) :
    GoodPath (fun t => c * X t) := by
  obtain ⟨hc, C, hC, h⟩ := hX
  refine ⟨hc.const_mul c, |c| * C, mul_nonneg (abs_nonneg _) hC, fun t => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)

theorem good_abs : GoodPath (fun t : ℝ => |t|) := by
  refine ⟨continuous_abs, 1, zero_le_one, fun t => ?_⟩
  simp only [abs_abs, one_mul]
  nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg t) 2,
    pow_nonneg (abs_nonneg t) 3]

theorem good_shift {X : ℝ → ℝ} (hX : GoodPath X) (s : ℝ) :
    GoodPath (fun t => X (t + s)) := by
  obtain ⟨hc, C, hC, h⟩ := hX
  refine ⟨hc.comp (continuous_id.add_const s), C * (1 + |s|) ^ 3,
    by positivity, fun t => ?_⟩
  have h1 : 1 + |t + s| ≤ (1 + |s|) * (1 + |t|) := by
    nlinarith [abs_add_le t s, abs_nonneg s, abs_nonneg t]
  calc |X (t + s)| ≤ C * (1 + |t + s|) ^ 3 := h _
    _ ≤ C * ((1 + |s|) * (1 + |t|)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) hC
    _ = (C * (1 + |s|) ^ 3) * (1 + |t|) ^ 3 := by ring

theorem good_scale {X : C(ℝ, ℝ)} (hX : GoodPath X) : GoodPath (scalePath X) := by
  simpa only [scalePath, ContinuousMap.coe_mk, div_eq_mul_inv, mul_comm]
    using good_mul hX (Real.sqrt 2)⁻¹

theorem good_chi {w : C(ℝ, ℝ)} (hw : GoodPath w) (a u : ℝ) :
    GoodPath (chi (tri a) (u, w)) := by
  exact good_add (MoT.SRO3.GoodPath.add_const (good_mul hw (Real.sqrt 2)) u)
    (by simpa only [tri, ContinuousMap.coe_mk, neg_mul] using good_mul good_abs (-a))

theorem good_ln {b : TwoSided} (hb : GoodTwo b) : GoodPath (MoT.S24N8A.ln b) := by
  have he : (prj b).1 0 = (prj b).2 0 := hb.1.1.trans (hb.2.1 0).1.symm
  have eq : (MoT.S24N8A.ln b : ℝ → ℝ) =
      fun t => if 0 ≤ t then b.1 t.toNNReal else b.2.1 0 (-t).toNNReal := by
    funext t
    exact gc_apply he t
  rw [eq]
  exact glue_good b.1.continuous (b.2.1 0).continuous hb.1.1 (hb.2.1 0).1
    hb.1.2 (hb.2.1 0).2

theorem measurableSet_goodPath : MeasurableSet {X : C(ℝ, ℝ) | GoodPath X} := by
  have eq : {X : C(ℝ, ℝ) | GoodPath X} =
      ⋃ n : ℕ, ⋂ t : ℝ, {X : C(ℝ, ℝ) | |X t| ≤ (n : ℝ) * (1 + |t|) ^ 3} := by
    ext X
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨_, C, hC, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge C
      exact ⟨n, fun t => (h t).trans (mul_le_mul_of_nonneg_right hn (by positivity))⟩
    · rintro ⟨n, hn⟩
      exact ⟨X.continuous, n, Nat.cast_nonneg _, hn⟩
  rw [eq]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  exact isClosed_iInter fun t => isClosed_le (continuous_eval_const t).abs continuous_const

theorem ae_good_muW : ∀ᵐ w : C(ℝ, ℝ) ∂muW, GoodPath w := by
  rw [← MoT.S24N8A.mp_ln.map_eq]
  exact (ae_map_iff MoT.S24N8A.mp_ln.measurable.aemeasurable measurableSet_goodPath).2
    (ae_goodTwo.mono fun b hb => good_ln hb)

/-- The zero path is used only off the measurable set of polynomially bounded paths. -/
def safePath (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := if GoodPath X then X else 0

theorem measurable_safePath : Measurable safePath :=
  Measurable.ite measurableSet_goodPath measurable_id measurable_const

theorem safePath_eq {X : C(ℝ, ℝ)} (hX : GoodPath X) : safePath X = X :=
  if_pos hX

theorem good_safePath (X : C(ℝ, ℝ)) : GoodPath (safePath X) := by
  by_cases h : GoodPath X
  · rwa [safePath_eq h]
  · rw [safePath, if_neg h]
    exact good_zero

/-- A measurable planar field, agreeing with `radField` on every good path. -/
def fl (γ : ℝ) (p : C(ℝ, ℝ) × PlaneField) : PlaneField :=
  radField γ (safePath p.1) p.2

theorem fl_eq (γ : ℝ) {X : C(ℝ, ℝ)} (hX : GoodPath X) (Y : PlaneField) :
    fl γ (X, Y) = radField γ X Y := by rw [fl, safePath_eq hX]

theorem measurable_fl (γ : ℝ) : Measurable (fl γ) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have eq : (fun p : C(ℝ, ℝ) × PlaneField => fl γ p φ) =
      fun p => p.2 φ + ∫ z, (safePath p.1 (Real.log ‖z‖) -
        Q γ * Real.log ‖z‖) * φ z := by
    funext p
    exact MoT.SRO3.radField_eval γ (good_safePath p.1) p.2 φ
  rw [eq]
  refine ((MoT.S03F1.measurable_eval φ).comp measurable_snd).add ?_
  have hl : Measurable fun p : (C(ℝ, ℝ) × PlaneField) × ℂ => Real.log ‖p.2‖ :=
    Real.measurable_log.comp measurable_snd.norm
  have hx : Measurable fun p : (C(ℝ, ℝ) × PlaneField) × ℂ =>
      safePath p.1.1 (Real.log ‖p.2‖) :=
    (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable.comp
      ((measurable_safePath.comp measurable_fst.fst).prodMk hl)
  have hr : Measurable fun p : (C(ℝ, ℝ) × PlaneField) × ℂ =>
      (safePath p.1.1 (Real.log ‖p.2‖) - Q γ * Real.log ‖p.2‖) * φ p.2 :=
    (hx.sub (hl.const_mul _)).mul (φ.continuous.measurable.comp measurable_snd)
  exact (hr.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end CriticalFK.P63
