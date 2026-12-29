import CriticalFK.P40Reference
import IGBlueprint.Lib.N76_1FinChart

noncomputable section
open Set Metric MeasureTheory ProbabilityTheory QuantumZipper LQGMetric GaussianLQG IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P40
open IGBlueprint.Lib IGBlueprint.Lib.N76_1EnergyCompare
open N76_1CircleIndex N76_1TargetSmooth N76_1TargetBuffer N76_1ProbeRegular N76_1CoupledProbe
  N76_1GaussianVariance N76_1ClosureMesh

lemma wholePlane_neutral_law (p : TestC) (hp : ∫ z, p z = 0) :
    S01.wholePlaneLaw.map (fun h => h p) = gaussianReal 0 (logCov p p).toNNReal := by
  let q : TestC0 := ⟨p, hp⟩
  have hh := wholePlaneLaw_normalized.1
  have hg := hh.gaussian.hasGaussianLaw_eval q
  have he := hg.map_eq_gaussianReal
  rw [hh.centered q, ← covariance_self hg.aemeasurable, hh.covariance_eq q q] at he
  exact he

theorem log_energy_bound {U : Window} (p q : Test U)
    (hp : ∫ z,p z=1) (hq : ∫ z,q z=1) (hp0 : ∀ z,0≤p z) (hq0 : ∀ z,0≤q z)
    [IsProbabilityMeasure (weight volume p)] [IsProbabilityMeasure (weight volume q)]
    (hpr : IsRegular (weight volume p)) (hqr : IsRegular (weight volume q))
    {m D : ℝ} (hm : 0 < m) (hD : 0 < D) (hsmall : D*m≤1)
    (hpb : ∀ u : ℂ,∀ r : ℝ,0<r → r≤1 → ((weight volume p) (ball u r)).toReal≤(6/m)*r)
    (hqb : ∀ u : ℂ,∀ r : ℝ,0<r → r≤1 → ((weight volume q) (ball u r)).toReal≤(6/m)*r)
    {P : Measure (ℂ × ℂ)} (hP1 : P.map Prod.fst=weight volume p) (hP2 : P.map Prod.snd=weight volume q)
    (hdisp : P {z | D<‖z.1-z.2‖}=0) :
    logCov (p-q:Test U) (p-q:Test U)≤14*Real.sqrt (D/m) := by
  let p' : TestC := ⟨p,p.contDiff,p.hasCompactSupport,subset_univ _⟩
  let q' : TestC := ⟨q,q.contDiff,q.hasCompactSupport,subset_univ _⟩
  change logCov (p'-q':TestC) (p'-q':TestC) ≤ _
  rw [logCov_sub_self,←logCov_density_eq p' p' hp0 hp0,←logCov_density_eq p' q' hp0 hq0,
    ←logCov_density_eq q' p' hq0 hp0,←logCov_density_eq q' q' hq0 hq0]
  exact (coupling_logEnergy_bound hpr hqr hm hD hsmall hpb hqb hP1 hP2 hdisp)

theorem index_log_variance {U : Window} {R B a m : ℝ} {n : ℕ}
    (ha : 0<a) (hm : 0 < m) (x y : good U R B a m n) {D : ℝ} (hD : 0<D)
    (hsmall : D*(m*(1/2:ℝ)^n)≤1) (hdist : 2*dist x y≤D) :
    logCov (test ha x-test ha y) (test ha x-test ha y)≤14*Real.sqrt (D/(m*(1/2:ℝ)^n)) := by
  let d := m*(1/2:ℝ)^n
  have hd : 0<d := by dsimp [d];positivity
  let A := good U R B a m n
  have hB (x : A) (z : ℂ) (hz : ‖z‖=1) : ‖circleEval x.val z‖≤B := by
    let u : UnitCircle := ⟨z,by simpa [mem_sphere,dist_zero_right] using hz⟩
    change ‖circleEval x.val u.val‖≤B
    rw [circleEval_coe]
    simpa [mem_closedBall,dist_zero_right] using (x.property.2.1 u).1
  have hLow (x : A) (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) : d*‖z-w‖≤‖circleEval x.val z-circleEval x.val w‖ := by
    let u : UnitCircle := ⟨z,by simpa [mem_sphere,dist_zero_right] using hz⟩
    let v : UnitCircle := ⟨w,by simpa [mem_sphere,dist_zero_right] using hw⟩
    change d*‖u.val-v.val‖≤‖circleEval x.val u.val-circleEval x.val v.val‖
    rw [circleEval_coe,circleEval_coe]
    exact x.property.2.2.1 u v
  have hpair (z : ℂ) (hz : ‖z‖=1) :
      ‖circleEval x.val z-circleEval y.val z‖+|x.val.2-y.val.2|≤D := by
    let u : UnitCircle := ⟨z,by simpa [mem_sphere,dist_zero_right] using hz⟩
    change ‖circleEval x.val u.val-circleEval y.val u.val‖+|x.val.2-y.val.2|≤D
    rw [circleEval_coe,circleEval_coe]
    exact (curve_width_dist x.val y.val u).trans hdist
  obtain ⟨P,hP1,hP2,hdisp⟩ := exists_probe_coupling (measurable_circleEval x.val) (measurable_circleEval y.val)
    x.property.1.1 y.property.1.1 hpair
  have hμ (x : A) : IsProbabilityMeasure (weight volume (test ha x)) := by
    change IsProbabilityMeasure (weight volume (targetKernel x.val.2 ((circleUnif 0 1).map (circleEval x.val))))
    rw [←probe_law (measurable_circleEval x.val) x.property.1.1]
    letI : IsProbabilityMeasure base := base_probability
    infer_instance
  letI := hμ x
  letI := hμ y
  have hmass (x : A) : ∫ z,test ha x z=1 := targetKernel_integral x.property.1.1 _
  have hpos (x : A) (z : ℂ) : 0≤test ha x z := targetKernel_nonneg x.property.1.1 _ z
  have hreg (x : A) : IsRegular (weight volume (test ha x)) :=
    probe_regular (measurable_circleEval x.val) x.property.1.1 hd (hB x) (hLow x)
  have hball (x : A) (z : ℂ) (r : ℝ) (hr : 0<r) (_ : r≤1) :
      ((weight volume (test ha x)) (ball z r)).toReal≤(6/d)*r :=
    probe_ball (measurable_circleEval x.val) x.property.1.1 hd (hLow x) z hr
  exact log_energy_bound (test ha x) (test ha y) (hmass x) (hmass y) (hpos x) (hpos y)
    (hreg x) (hreg y) hd hD hsmall (hball x) (hball y) hP1 hP2 hdisp

end CriticalFK.P40
