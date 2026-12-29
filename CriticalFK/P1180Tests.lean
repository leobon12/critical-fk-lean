import CriticalFK.P209Law
import IGBlueprint.Lib.N25_1FinMove

/-! P1180: Dirichlet tests in a window which misses a wall. Moving a test by such a test changes
its variance around the wall by a number which does not depend on the wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open IGBlueprint.Lib.N25_1Fin
open LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric LQGMetric.Blueprint
open scoped RealInnerProductSpace

namespace CriticalFK.P1180
open S10 P209

/-- The Dirichlet test `-Δf/2π`. -/
def lap {V : Set ℂ} (f : zsSub V) : PlaneTest := cmTest (zsTest f.2)

theorem tsupport_lap {V : Set ℂ} (f : zsSub V) : tsupport (lap f : ℂ → ℝ) ⊆ tsupport f.1 :=
  tsupport_cmTest_subset f.2

theorem cmTest_add' (a b : PlaneTest) : cmTest (a + b) = cmTest a + cmTest b := by
  ext z
  have h := ((a.contDiff.of_le (by simp)).contDiffAt (x := z)).laplacian_add
    ((b.contDiff.of_le (by simp)).contDiffAt (x := z))
  show -(2 * Real.pi)⁻¹ * (Laplacian.laplacian (⇑a + ⇑b) : ℂ → ℝ) z =
    -(2 * Real.pi)⁻¹ * (Laplacian.laplacian (⇑a) : ℂ → ℝ) z + -(2 * Real.pi)⁻¹ * (Laplacian.laplacian (⇑b) : ℂ → ℝ) z
  rw [h, mul_add]

theorem green_sub_lap {A : Window} (hA : ZBAdmissible A) (χ : PlaneTest) (f : zsSub (points A)) :
    greenCov (points A) (χ - lap f : PlaneTest) (χ - lap f : PlaneTest) =
      greenCov (points A) χ χ - 2 * (∫ w, χ w * f.1 w) + ‖gd (up f)‖ ^ 2 := by
  have h1 : rv A (χ - lap f) = rv A χ - gd (up f) := by
    have h := rv_add hA (χ - lap f) (lap f)
    rw [sub_add_cancel] at h
    have h3 : rv A (lap f) = gd (up f) := rv_lap hA f
    rw [h, h3, add_sub_cancel_right]
  have h2 := norm_rv_sq hA (χ - lap f)
  have h4 : ⟪rv A χ, gd (up f)⟫ = ∫ w, χ w * f.1 w := inner_rv_gd hA χ f
  rw [h1, norm_sub_sq_real, h4, norm_rv_sq hA] at h2
  exact h2.symm

/-- Dirichlet tests which exhaust the part of `χ` in `V`. -/
theorem exists_exhaust {V : Window} (hV : ZBAdmissible V) (χ : PlaneTest) :
    ∃ f : ℕ → zsSub (points V),
      Tendsto (fun n => ∫ w, χ w * (f n).1 w) atTop (𝓝 (greenCov (points V) χ χ)) ∧
      Tendsto (fun n => ‖gd (up (f n))‖ ^ 2) atTop (𝓝 (greenCov (points V) χ χ)) := by
  obtain ⟨f, hf⟩ := exists_seq_rg (rv_mem V χ)
  refine ⟨f, ?_, ?_⟩
  · have h : Tendsto (fun n => ⟪rv V χ, gd (up (f n))⟫) atTop (𝓝 ⟪rv V χ, rv V χ⟫) :=
      tendsto_const_nhds.inner hf
    rw [inner_rv_rv hV] at h
    exact h.congr fun n => inner_rv_gd hV χ (f n)
  · have h := hf.norm.pow 2
    rwa [norm_rv_sq hV] at h

theorem inner_gd {f g : zsSub ((⊤ : Window) : Set ℂ)}
    (h : ∀ z, z ∈ tsupport f.1 → g.1 z = 0) : ⟪gd f, gd g⟫ = 0 := by
  have h1 := inner_pr_gd (cmTest0 (zsTest f.2)) g
  have h2 : ⟪gd f, gd g⟫ = ∫ z, lap f z * g.1 z := h1
  rw [h2]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  show lap f z * g.1 z = 0
  by_cases hz : z ∈ tsupport f.1
  · rw [h z hz, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun hn => hz (tsupport_lap f hn), zero_mul]

/-- The two parts of a moved test, and the value of the prescription. -/
theorem duo_move {W : S10.Wall} (hW : W.Valid) {V : Window}
    (hVW : ∀ z ∈ points V, pt z ∉ W.loop.trace) {χ : PlaneTest}
    (hχ : ∀ z ∈ tsupport (χ : ℂ → ℝ), pt z ∉ W.loop.trace) :
    ∃ m v : ℝ,
      (∃ α β : PlaneTest, tsupport (α : ℂ → ℝ) ⊆ points (sideWindow W .left) ∧
        tsupport (β : ℂ → ℝ) ⊆ points (sideWindow W .right) ∧ χ = α + β ∧
        duo W α β = charGaussian m v) ∧
      ∀ f : zsSub (points V), ∃ α β : PlaneTest,
        tsupport (α : ℂ → ℝ) ⊆ points (sideWindow W .left) ∧
        tsupport (β : ℂ → ℝ) ⊆ points (sideWindow W .right) ∧ χ - lap f = α + β ∧
        duo W α β = charGaussian m (v - 2 * (∫ w, χ w * f.1 w) + ‖gd (up f)‖ ^ 2) := by
  obtain ⟨α, β, hα, hβ, he⟩ := exists_parts hW hχ
  have hdis : ∀ z, z ∈ points (sideWindow W .left) → z ∈ points (sideWindow W .right) → False := by
    intro z h1 h2
    rw [points_sideWindow hW] at h1 h2
    exact (wall_sides hW).disj.le_bot ⟨h1, h2⟩
  refine ⟨_, _, ⟨α, β, hα, hβ, he, rfl⟩, fun f => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_parts hW (φ := zsTest f.2)
    fun z hz => hVW z (f.2.2.2 hz)
  let fa : zsSub (points (sideWindow W .left)) := ⟨a, a.contDiff, a.hasCompactSupport, ha⟩
  let fb : zsSub (points (sideWindow W .right)) := ⟨b, b.contDiff, b.hasCompactSupport, hb⟩
  have hf : up f = up fa + up fb := Subtype.ext (funext fun z =>
    congrArg (fun T : PlaneTest => T z) hab)
  have hl : lap f = lap fa + lap fb := by
    have h1 : zsTest f.2 = (a + b : PlaneTest) := hab
    show cmTest (zsTest f.2) = _
    rw [h1]
    exact cmTest_add' a b
  have hsa : tsupport (α - lap fa : PlaneTest) ⊆ points (sideWindow W .left) :=
    (tsupport_sub _ _).trans (union_subset hα ((tsupport_lap fa).trans ha))
  have hsb : tsupport (β - lap fb : PlaneTest) ⊆ points (sideWindow W .right) :=
    (tsupport_sub _ _).trans (union_subset hβ ((tsupport_lap fb).trans hb))
  refine ⟨α - lap fa, β - lap fb, hsa, hsb, by rw [he, hl]; abel, ?_⟩
  have hm : ∀ (φ : PlaneTest) {U : Set ℂ} (g : zsSub U),
      ∫ z, (φ - lap g : PlaneTest) z = ∫ z, φ z := fun φ U g => by
    have h1 : ∫ z, (φ z - lap g z) = (∫ z, φ z) - ∫ z, lap g z :=
      integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
        ((lap g).continuous.integrable_of_hasCompactSupport (lap g).hasCompactSupport)
    have h2 : ∫ z, lap g z = 0 := mass_lap g
    rw [h2, sub_zero] at h1
    exact h1
  have hint : ∀ φ ψ : PlaneTest, Integrable fun z => φ z * ψ z := fun φ ψ =>
    integrable_test_mul φ ψ.continuous
  have hz1 : ∀ z, α z * b z = 0 := fun z => by
    by_cases h : z ∈ tsupport (α : ℂ → ℝ)
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => hdis z (hα h) (hb h2), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  have hz2 : ∀ z, β z * a z = 0 := fun z => by
    by_cases h : z ∈ tsupport (β : ℂ → ℝ)
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => hdis z (ha h2) (hβ h), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  have hcross : ∫ w, χ w * f.1 w = (∫ w, α w * a w) + ∫ w, β w * b w := by
    rw [← integral_add (hint α a) (hint β b)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h1 : f.1 z = a z + b z := congrArg (fun T : PlaneTest => T z) hab
    have h2 : χ z = α z + β z := congrArg (fun T : PlaneTest => T z) he
    show χ z * f.1 z = α z * a z + β z * b z
    rw [h1, h2]
    linear_combination hz1 z + hz2 z
  have horth : ⟪gd (up fa), gd (up fb)⟫ = 0 := inner_gd fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h2 => hdis z (ha hz) (hb h2)
  have hen : ‖gd (up f)‖ ^ 2 = ‖gd (up fa)‖ ^ 2 + ‖gd (up fb)‖ ^ 2 := by
    rw [hf, map_add, norm_add_sq_real, horth]; ring
  unfold duo
  rw [hm, hm, green_sub_lap (sideWindow_adm hW _), green_sub_lap (sideWindow_adm hW _), hcross, hen]
  congr 1
  show greenCov _ α α - 2 * (∫ w, α w * a w) + _ + (greenCov _ β β - 2 * (∫ w, β w * b w) + _) = _
  ring

end CriticalFK.P1180
