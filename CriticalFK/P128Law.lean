import CriticalFK.P128Edge
import CriticalFK.P128Tilt

/-! P128. Below `γ = 2` the coarse mass at a centre `x` in `[-1,1]`, under the endpoint tilt at `x`,
has the moments of the coarse mass at the centre `0`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04

/-- The average, read off from the observed field. -/
def avgObs (t : ℝ) (k : Fld obs) : ℝ := quantumCircle k 0 (Real.exp (-t))

/-- The coarse mass, read off from the observed field. -/
def massObs (γ t a b : ℝ) (k : Fld obs) : ℝ≥0∞ :=
  ((ENNReal.ofReal (gap γ))⁻¹ * edgeLen γ obsEdge (restrictField obsHalf k)
    (Ioo (a * Real.exp (-t)) (b * Real.exp (-t)))) /
  ENNReal.ofReal (Real.exp ((γ / 2) * (avgObs t k - Q γ * t)))

lemma measurable_avgObs (t : ℝ) : Measurable (avgObs t) :=
  (Lib.N76_1Readings.measurable_quantumCircle obs).comp
    (measurable_id.prodMk (measurable_const (a := ((0 : ℂ), Real.exp (-t)))))

lemma obsHalf_le : obsHalf ≤ obs := fun _ hz => And.left hz

lemma measurable_massObs (γ t a b : ℝ) : Measurable (massObs γ t a b) := by
  have h1 : Measurable fun k : Fld obs => edgeLen γ obsEdge (restrictField obsHalf k)
      (Ioo (a * Real.exp (-t)) (b * Real.exp (-t))) :=
    (Measure.measurable_coe measurableSet_Ioo).comp
      ((S03A2M.edge_borel γ flat_obs).1.comp (Lib.N2_3R.measurable_restrictField obsHalf_le))
  exact (h1.const_mul _).div
    (((((measurable_avgObs t).sub_const _).const_mul _).exp).ennreal_ofReal)

lemma avg_seen (x : ℝ) (h : PlaneField) {t : ℝ} (ht : 0 ≤ t) :
    semicircleAverage h t x = avgObs t (seen x h) := by
  have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact (circle_seen x h (Real.exp_pos _) (by linarith)).symm

lemma mass_seen {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ h ∂pinnedLaw, ∀ a b : ℝ, -3 ≤ a * Real.exp (-t) → b * Real.exp (-t) ≤ 3 →
      coarseMass γ t x a b h = massObs γ t a b (seen x h) := by
  filter_upwards [edge_seen hγ x] with h hh a b ha hb
  unfold coarseMass massObs
  rw [avg_seen x h ht, ← hh _ _ ha hb]
  simp only [boundaryInitial, boundaryBelow, ite_eq_right hγ.2.ne, Measure.smul_apply, smul_eq_mul]

lemma variance_seen {x : ℝ} (hx : x ∈ enlargedInterval) {t : ℝ} (ht : 0 ≤ t) :
    averageVariance t x = averageVariance t 0 := by
  have hm : Measurable fun k : Fld obs => avgObs t k ^ 2 := (measurable_avgObs t).pow_const 2
  have e : ∀ x, averageVariance t x = ∫ k, avgObs t k ^ 2 ∂pinnedLaw.map (seen x) := fun x => by
    rw [integral_map (measurable_seen x).aemeasurable hm.aestronglyMeasurable]
    simp only [averageVariance, avg_seen x _ ht]
  rw [e x, e 0, seen_law hx]

lemma measurable_density (lam t x : ℝ) : Measurable fun h : PlaneField => ENNReal.ofReal
    (Real.exp (lam * semicircleAverage h t x - lam ^ 2 * averageVariance t x / 2)) :=
  (((P95.measurable_average t x).const_mul lam |>.sub_const _).exp).ennreal_ofReal

lemma tilt_ac (lam t x : ℝ) : gaussianTilt lam t x ≪ pinnedLaw :=
  withDensity_absolutelyContinuous _ _

/-- **The moments of the coarse mass do not depend on the centre.** -/
theorem coarse_law {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {x : ℝ} (hx : x ∈ enlargedInterval) {t : ℝ}
    (ht : 0 ≤ t) (lam : ℝ) {a b : ℝ} (ha : -3 ≤ a * Real.exp (-t)) (hb : b * Real.exp (-t) ≤ 3)
    (s : ℝ) :
    ∫⁻ h, coarseMass γ t x a b h ^ s ∂gaussianTilt lam t x =
      ∫⁻ h, coarseMass γ t 0 a b h ^ s ∂gaussianTilt lam t 0 := by
  let F : Fld obs → ℝ≥0∞ := fun k => ENNReal.ofReal
    (Real.exp (lam * avgObs t k - lam ^ 2 * averageVariance t 0 / 2)) * massObs γ t a b k ^ s
  have hF : Measurable F :=
    ((((measurable_avgObs t).const_mul lam |>.sub_const _).exp).ennreal_ofReal).mul
      ((measurable_massObs γ t a b).pow_const s)
  have e : ∀ x ∈ enlargedInterval, ∫⁻ h, coarseMass γ t x a b h ^ s ∂gaussianTilt lam t x =
      ∫⁻ k, F k ∂pinnedLaw.map (seen x) := fun x hx => by
    have h1 : ∫⁻ h, coarseMass γ t x a b h ^ s ∂gaussianTilt lam t x =
        ∫⁻ h, massObs γ t a b (seen x h) ^ s ∂gaussianTilt lam t x := by
      refine lintegral_congr_ae ?_
      filter_upwards [(tilt_ac lam t x).ae_le (mass_seen hγ x ht)] with h hh
      rw [hh a b ha hb]
    have h2 : Measurable fun h => massObs γ t a b (seen x h) ^ s :=
      ((measurable_massObs γ t a b).pow_const s).comp (measurable_seen x)
    rw [h1, gaussianTilt, lintegral_withDensity_eq_lintegral_mul _ (measurable_density lam t x) h2,
      lintegral_map hF (measurable_seen x)]
    refine lintegral_congr fun h => ?_
    simp only [Pi.mul_apply, F, Function.comp_apply, avg_seen x h ht, variance_seen hx ht]
  rw [e x hx, e 0 (by constructor <;> norm_num), seen_law hx]

end CriticalFK.P128
