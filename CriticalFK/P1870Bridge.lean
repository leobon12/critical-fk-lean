import CriticalFK.P35Window

/-! P1870: Brownian motion from a point up to the time T is the bridge with a Gaussian end point, as an identity of integrals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open MoT MoT.S04L1 MoT.Pf.S24_N7 CriticalFK.P35

/-- Affine change of variables on the line. -/
theorem lintegral_affine {a : ℝ} (ha : a ≠ 0) (c : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal |a| * ∫⁻ θ : ℝ, F (c + θ * a) = ∫⁻ y : ℝ, F y := by
  have h1 : ∫⁻ y : ℝ, F y = ∫⁻ y : ℝ, F (c + y) := (lintegral_add_left_eq_self F c).symm
  have hm : Measurable fun y : ℝ => F (c + y) := hF.comp (measurable_const_add c)
  have h2 := Real.smul_map_volume_mul_right ha
  rw [h1]
  conv_rhs => rw [← h2]
  rw [lintegral_smul_measure, lintegral_map hm (measurable_mul_const a), smul_eq_mul]

/-- The heat kernel. -/
def heat (T : ℝ≥0) (z : ℝ) : ℝ≥0∞ := gaussianPDF 0 T z

theorem measurable_heat (T : ℝ≥0) : Measurable (heat T) := measurable_gaussianPDF 0 T

theorem heat_pos {T : ℝ≥0} (hT : 0 < T) (z : ℝ) : heat T z ≠ 0 := (gaussianPDF_pos 0 hT.ne' z).ne'

theorem dens_heat {T : ℝ≥0} (hT : 0 < T) (θ : ℝ) (w : MoT.HalfPath) :
    MoT.Pf.S24_N7.dens θ T w * heat T (w T) = heat T (w T - θ * T) := by
  have hT0 : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  unfold MoT.Pf.S24_N7.dens heat gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
  congr 3
  field_simp
  ring

theorem tilt (θ : ℝ) (T : ℝ≥0) {F : MoT.HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (addDrift θ T w) ∂MoT.wiener = ∫⁻ w, MoT.Pf.S24_N7.dens θ T w * F w ∂MoT.wiener := by
  rw [← lintegral_map hF (meas_addDrift θ T), ← wiener_tilt,
    lintegral_withDensity_eq_lintegral_mul _ (MoT.Pf.S24_N7.meas_dens θ T) hF]
  rfl

theorem stop_drift {T : ℝ≥0} (hT : 0 < T) (x θ : ℝ) (w : MoT.HalfPath) :
    stopPath T (up x (addDrift θ T w)) = stopPath T (brid T x (x + w T + θ * T) w) := by
  have hT0 : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  ext t
  set s := min t T with hs
  have hsT : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 (min_le_right _ _)
  change x + (w s + θ * min (s : ℝ) T) =
    (1 - (s : ℝ) / T) * x + (s : ℝ) / T * (x + w T + θ * T) + w s - (s : ℝ) / T * w T
  rw [min_eq_left hsT]
  field_simp; ring

/-- Abstract form of the change of the end point: H is the reading of the path moved by the drift θ, K the bridge. -/
theorem right_side {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {a : ℝ} (ha : a ≠ 0) {e : Ω → ℝ}
    {H K : ℝ → Ω → ℝ≥0∞} (mH : Measurable (Function.uncurry H)) (mK : Measurable (Function.uncurry K))
    (h : ∀ θ w, H θ w = K (e w + θ * a) w) :
    ENNReal.ofReal |a| * ∫⁻ θ : ℝ, ∫⁻ w, H θ w ∂μ = ∫⁻ y : ℝ, ∫⁻ w, K y w ∂μ := by
  have m0 : Measurable fun w => ∫⁻ θ : ℝ, H θ w := mH.lintegral_prod_left'
  rw [lintegral_lintegral_swap mH.aemeasurable, lintegral_lintegral_swap mK.aemeasurable, ← lintegral_const_mul _ m0]
  refine lintegral_congr fun w => ?_
  have m4 : Measurable fun y : ℝ => K y w := mK.comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_affine ha (e w) m4]
  simp only [h]

theorem left_side {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {T : ℝ≥0} (hT : 0 < T) {e : Ω → ℝ}
    (he : Measurable e) {H : Ω → ℝ≥0∞} (mH : Measurable H) :
    ENNReal.ofReal |(T : ℝ)| * ∫⁻ θ : ℝ, ∫⁻ w, H w * heat T (e w - θ * T) ∂μ = ∫⁻ w, H w ∂μ := by
  have hT0 : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  have mh := measurable_heat T
  have m1 : Measurable (Function.uncurry fun (θ : ℝ) (w : Ω) => H w * heat T (e w - θ * T)) :=
    (mH.comp measurable_snd).mul (mh.comp ((he.comp measurable_snd).sub (measurable_fst.mul_const _)))
  have m0 : Measurable fun w => ∫⁻ θ : ℝ, H w * heat T (e w - θ * T) := m1.lintegral_prod_left'
  rw [lintegral_lintegral_swap m1.aemeasurable, ← lintegral_const_mul _ m0]
  refine lintegral_congr fun w => ?_
  have g : Measurable fun θ : ℝ => heat T (e w - θ * T) := mh.comp ((measurable_id.mul_const _).const_sub _)
  have h1 : ENNReal.ofReal |(T : ℝ)| * ∫⁻ θ : ℝ, heat T (e w - θ * T) = 1 := by
    have := lintegral_affine (neg_ne_zero.2 hT0) (e w) mh
    rw [abs_neg] at this
    simp only [mul_neg, ← sub_eq_add_neg] at this
    rw [this]; exact lintegral_gaussianPDF_eq_one 0 hT.ne'
  rw [lintegral_const_mul _ g, mul_left_comm, h1, mul_one]

theorem measurable_brid_right (T : ℝ≥0) (x : ℝ) : Measurable fun q : ℝ × MoT.HalfPath => brid T x q.1 q.2 := by
  have h : Measurable fun q : ℝ × MoT.HalfPath => ((x, q.2), q.1) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  exact (measurable_brid T).comp h

theorem measurable_updrift (T : ℝ≥0) (x : ℝ) : Measurable fun q : ℝ × MoT.HalfPath => up x (addDrift q.1 T q.2) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h : Measurable fun q : ℝ × MoT.HalfPath => q.2 t := (measurable_eval t).comp measurable_snd
  change Measurable fun q : ℝ × MoT.HalfPath => x + (q.2 t + q.1 * min (t : ℝ) T)
  exact (h.add (measurable_fst.mul_const _)).const_add x

/-- **Brownian motion is a mixture of bridges.** -/
theorem wiener_bridge {T : ℝ≥0} (hT : 0 < T) (x : ℝ) {G : MoT.HalfPath → ℝ≥0∞} (hG : Measurable G)
    (hloc : ∀ w, G (stopPath T w) = G w) :
    ∫⁻ w, G (up x w) ∂MoT.wiener = ∫⁻ y, heat T (y - x) * ∫⁻ w, G (brid T x y w) ∂MoT.wiener := by
  have hT0 : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  have mh := measurable_heat T
  have mup : Measurable fun w => G (up x w) := hG.comp (measurable_up2.comp measurable_prodMk_left)
  have mT : Measurable fun w : MoT.HalfPath => w T := measurable_eval T
  have mGU : Measurable fun q : ℝ × MoT.HalfPath => G (up x (addDrift q.1 T q.2)) := hG.comp (measurable_updrift T x)
  have mGB : Measurable fun q : ℝ × MoT.HalfPath => G (brid T x q.1 q.2) := hG.comp (measurable_brid_right T x)
  have s1 : ∀ θ : ℝ, ∫⁻ w, G (up x w) * heat T (w T - θ * T) ∂MoT.wiener =
      ∫⁻ w, G (up x (addDrift θ T w)) * heat T (w T + θ * T) ∂MoT.wiener := fun θ => by
    have h := tilt θ T (F := fun w => G (up x w) * heat T (w T)) (mup.mul (mh.comp mT))
    have e : ∀ w : MoT.HalfPath, addDrift θ T w T = w T + θ * T := fun w => by
      change w T + θ * min (T : ℝ) T = _; rw [min_self]
    simp only [e] at h
    rw [h]
    refine lintegral_congr fun w => ?_
    rw [← dens_heat hT]; ring
  have r1 : ∀ y : ℝ, heat T (y - x) * ∫⁻ w, G (brid T x y w) ∂MoT.wiener =
      ∫⁻ w, heat T (y - x) * G (brid T x y w) ∂MoT.wiener := fun y => by
    have p1 : Measurable fun w : MoT.HalfPath => (y, w) := measurable_const.prodMk measurable_id
    exact (lintegral_const_mul _ (mGB.comp p1)).symm
  simp only [r1]
  rw [← left_side hT mT mup]
  simp only [s1]
  refine right_side hT0 (e := fun w => x + w T) (H := fun θ w => G (up x (addDrift θ T w)) * heat T (w T + θ * T))
    (K := fun y w => heat T (y - x) * G (brid T x y w)) ?_ ?_ fun θ w => ?_
  · exact mGU.mul (mh.comp ((mT.comp measurable_snd).add (measurable_fst.mul_const _)))
  · exact (mh.comp (measurable_fst.sub_const x)).mul mGB
  · rw [← hloc (up x _), stop_drift hT, hloc, mul_comm]
    congr 2; ring

end CriticalFK.P1870
