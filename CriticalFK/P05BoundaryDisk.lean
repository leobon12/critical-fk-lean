import CriticalFK.P05BoundaryWholePlane
import CriticalFK.P05DiskRegularity
import CriticalFK.P05CeilingTransport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open LQGMetric DFGPS
open IGBlueprint IGBlueprint.Lib.N76_1Fin
namespace CriticalFK.P05.Boundary

lemma continuous_circle_log_correction (K : Set ℂ) (R : ℝ) :
    Continuous (fun p : K × Ioo (0 : ℝ) R => slope * Real.log (1 / (p.2 : ℝ))) := by
  have hc : Continuous (fun p : K × Ioo (0 : ℝ) R => Real.log (p.2 : ℝ)) :=
    (by fun_prop : Continuous (fun p : K × Ioo (0 : ℝ) R => (p.2 : ℝ))).log
      (fun p => p.2.2.1.ne')
  simpa only [one_div, Real.log_inv, Pi.neg_apply] using hc.neg.const_mul slope

/-- Transfer the whole-plane ceiling to a bounded Dirichlet window by the exact
law of concentric increments, then restore the continuous coarse field. -/
theorem bounded_window_ceiling (U : Window) (hU : Bornology.IsBounded (points U))
    {K : Set ℂ} (hK : IsCompact K) (hline : ∀ x ∈ K, x.im = 0) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1)
    (hKR : ∀ x ∈ K, closedBall x R ⊆ points U) :
    ∀ᵐ g ∂gffLaw U 0, ∃ C : ℝ, ∀ x ∈ K, ∀ ε ∈ Ioo (0 : ℝ) R,
      quantumCircle g x ε - slope * Real.log (1 / ε) ≤ C := by
  classical
  by_cases hKn : K.Nonempty
  swap
  · have he : K = ∅ := not_nonempty_iff_eq_empty.1 hKn
    exact ae_of_all _ fun g => ⟨0, by simp [he]⟩
  let T := K × Ioo (0 : ℝ) R
  have : Nonempty T := ⟨⟨⟨hKn.choose, hKn.choose_spec⟩,
    ⟨R / 2, by constructor <;> linarith [hR.1]⟩⟩⟩
  obtain ⟨v, hv⟩ := exists_dense_seq T
  obtain ⟨Ω, mΩ, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  obtain ⟨H, hH, hm⟩ := exists_measurable_circle_version hh
  have hgood := ae_circleGood_bounded U hU
  have hraw : ∀ᵐ g ∂gffLaw U 0, RawGood g := hgood.mono fun _ hg => hg.1
  let X : Fld U → ℕ → ℝ := fun g n =>
    quantumCircle g (v n).1 (v n).2 - quantumCircle g (v n).1 R
  let Y : Ω → ℕ → ℝ := fun ω n => H (v n).2 (v n).1 ω - H R (v n).1 ω
  let c : ℕ → ℝ := fun n => slope * Real.log (1 / ((v n).2 : ℝ))
  have hadm := zbAdmissible_of_isBounded hU
  have hlaw : (gffLaw U 0).map X = P.map Y :=
    dirichlet_increment_law hh hH hm hadm hraw
      (fun n => (v n).1) (fun n => (v n).2) (fun _ => R)
      (fun n => (v n).2.2.1) (fun n => (v n).2.2.2.le)
      (fun n => hKR _ (v n).1.2)
  have hXm : Measurable X := by
    apply measurable_pi_iff.2
    intro n
    exact ((IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U).comp
      (measurable_id.prodMk (measurable_const (a := ((v n).1.val, (v n).2.val))))).sub
      ((IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U).comp
        (measurable_id.prodMk (measurable_const (a := ((v n).1.val, R)))))
  have hYm : Measurable Y := measurable_pi_iff.2 fun n =>
    (hm _ (v n).2.2.1 _).sub (hm R hR.1 _)
  have hYb : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, Y ω n - c n ≤ C := by
    filter_upwards [whole_plane_increment_ceiling hh hH hm hK hline hR.1] with ω hω
    obtain ⟨C, hC⟩ := hω
    exact ⟨C, fun n => hC _ (v n).1.2 _ ⟨(v n).2.2.1, (v n).2.2.2.trans hR.2⟩⟩
  filter_upwards [ceiling_of_law_eq X Y hXm hYm hlaw c hYb, hgood] with g hg hgc
  obtain ⟨C, hC⟩ := hg
  have hext : ∀ p : T,
      (quantumCircle g p.1 p.2 - quantumCircle g p.1 R) -
        slope * Real.log (1 / (p.2 : ℝ)) ≤ C :=
    ceiling_of_dense hv (continuous_circle_increment hgc hR.1 hKR)
      (continuous_circle_log_correction K R) hC
  obtain ⟨B, hB⟩ := circle_coarse_bounded hgc hK hR.1 hKR
  refine ⟨C + B, fun x hx ε hε => ?_⟩
  have hh := hext (⟨x, hx⟩, ⟨ε, hε⟩)
  have hb := hB x hx
  linarith

end CriticalFK.P05.Boundary
