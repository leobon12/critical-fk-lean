import CriticalFK.P57BoundaryFactorization
import CriticalFK.P57BoundaryKernelLimits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

lemma eventually_phi_bound (hQ : S31.B3_UniformTail) {b n : ℝ}
    (hb : 0 ≤ b) (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (mX : Measurable X) :
    ∀ᶠ p : ℝ × ℝ in criticalFilter,
      AEStronglyMeasurable (fun ω => phi b n p.1 p.2 (X ω)) P ∧
      ∀ ω, |phi b n p.1 p.2 (X ω)| ≤ 12 * Real.exp (criticalExponent * b) * Real.exp (n) := by
  filter_upwards [critical_eventually n] with p hp
  refine ⟨((measurable_cond hp.2 b (some p.1)).comp mX).aestronglyMeasurable, ?_⟩
  intro ω
  have hh := phi_bounds hQ hb hn hp.2 hp.1 (X ω)
  rw [abs_of_nonneg hh.1]
  exact hh.2

lemma eventually_phiSH_bound (hS : S31.B4_Survival) {b n : ℝ}
    (hb : 0 ≤ b) (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (mX : Measurable X) :
    ∀ᶠ T : ℝ in atTop,
      AEStronglyMeasurable (fun ω => phiSH b n T (X ω)) P ∧
      ∀ ω, |phiSH b n T (X ω)| ≤
        (12 * Real.sqrt (2 / Real.pi)) * Real.exp (criticalExponent * b) * Real.exp (n) := by
  filter_upwards [eventually_ge_atTop (2 * n)] with T hT
  refine ⟨((measurable_cond (by linarith : n ≤ T) b none).comp mX).aestronglyMeasurable, ?_⟩
  intro ω
  have hh := phiSH_bounds hS hb hn hT (X ω)
  rw [abs_of_nonneg hh.1]
  exact hh.2

theorem C1_FarLimits_of (hA : CriticalFK.S31.A2_BrownianSplitting)
    (hQ : CriticalFK.S31.B3_UniformTail) (hJ : CriticalFK.S31.B3_JointLimit)
    (hS : CriticalFK.S31.B4_Survival) (hSH : CriticalFK.S31.B4_SHLimit) :
    CriticalFK.S32.C1_FarLimits := by
  intro z r K t₀ ha b hb n hn x hx y hy hxy
  haveI := probability_of_splitting hA ha hx
  letI : criticalFilter.IsCountablyGenerated := by unfold criticalFilter; infer_instance
  have hn1 : 1 ≤ n := ha.2.2.2.1.trans hn
  have mx := measurable_circle (U := S01.diskWindow z r) x n
  have my := measurable_circle (U := S01.diskWindow z r) y n
  have fx := eventually_phi_bound hQ hb.le hn1 (S01.diskLaw z r) mx
  have fy := eventually_phi_bound hQ hb.le hn1 (S01.diskLaw z r) my
  have sx := eventually_phiSH_bound hS hb.le hn1 (S01.diskLaw z r) mx
  have sy := eventually_phiSH_bound hS hb.le hn1 (S01.diskLaw z r) my
  have flx := fun h : Fld (S01.diskWindow z r) => phi_tendsto hJ hn1 b (circle h x n)
  have fly := fun h : Fld (S01.diskWindow z r) => phi_tendsto hJ hn1 b (circle h y n)
  have slx := fun h : Fld (S01.diskWindow z r) => phiSH_tendsto hSH hn1 b (circle h x n)
  have sly := fun h : Fld (S01.diskWindow z r) => phiSH_tendsto hSH hn1 b (circle h y n)
  have hf := C1_Factorization_of hA z r K t₀ ha b hb n hn x hx y hy hxy
  refine ⟨?_, ?_, ?_⟩
  · apply (integral_product_tendsto fx fy flx fly).congr'
    filter_upwards [(critical_eventually n).prod_mk (critical_eventually n)] with p hp
    exact (hf p.1.1 hp.1.1 p.2.1 hp.2.1 p.1.2 hp.1.2 p.2.2 hp.2.2).1.symm
  · have hl := integral_product_tendsto sx fy slx fly
    have he : (∫ h, (phiInf b n (circle h x n) / Real.sqrt (2 * Real.pi)) *
        phiInf b n (circle h y n) ∂S01.diskLaw z r) =
        pairLimit z r b n x y / Real.sqrt (2 * Real.pi) := by
      unfold pairLimit
      rw [← integral_div]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun h => by dsimp; ring
    rw [he] at hl
    apply hl.congr'
    filter_upwards [(eventually_ge_atTop n).prod_mk (critical_eventually n)] with p hp
    exact (hf 0 (by constructor <;> positivity) p.2.1 hp.2.1 p.1 hp.1 p.2.2 hp.2.2).2.1.symm
  · have hl := integral_product_tendsto sx sy slx sly
    have he : (∫ h, (phiInf b n (circle h x n) / Real.sqrt (2 * Real.pi)) *
        (phiInf b n (circle h y n) / Real.sqrt (2 * Real.pi)) ∂S01.diskLaw z r) =
        pairLimit z r b n x y / (2 * Real.pi) := by
      unfold pairLimit
      rw [← integral_div]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun h => by
        dsimp
        rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by positivity)]
    rw [he] at hl
    apply hl.congr'
    filter_upwards [(eventually_ge_atTop n).prod_mk (eventually_ge_atTop n)] with p hp
    exact (hf 0 (by constructor <;> positivity) 0 (by constructor <;> positivity) p.1 hp.1 p.2 hp.2).2.2.symm

end CriticalFK.P57.Boundary
