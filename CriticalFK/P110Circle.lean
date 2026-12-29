import CriticalFK.P90Strip
import CriticalFK.S04DefsLimits
import MoT.S03S2F
import CriticalFK.P52Circle
import CriticalFK.P53ConformalClass
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N25_6TerminalLocalField
import MoT.S03A2G

/-! P110: all interior circle averages of the lateral field of the strip converge at the same time. The strip is
exhausted by the sets which the exponential map sends into the disks of centre `iT` and radius `T`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P110
open CriticalFK.S04 Lib.N76_1Fin Lib.N76_1CirclePatch

/-- The disk of centre `i T` and radius `T`, `T = n + 1`. -/
def bigDisk (n : ℕ) : Window := ballW (((n : ℝ) + 1 : ℝ) * Complex.I) ((n : ℝ) + 1)

theorem mem_bigDisk {n : ℕ} {w : ℂ} : w ∈ points (bigDisk n) ↔ Complex.normSq w < 2 * ((n : ℝ) + 1) * w.im := by
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show w ∈ Metric.ball _ _ ↔ _
  rw [Metric.mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) h0.le, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> nlinarith

theorem bigDisk_le (n : ℕ) : bigDisk n ≤ hWin := fun w hw => by
  have h1 := mem_bigDisk.1 hw
  have h2 := Complex.normSq_nonneg w
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine S03F1.mem_half.2 ?_
  by_contra h
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 (not_lt.1 h))]

/-- The part of the strip over the disk. -/
def bigPart (n : ℕ) : Window :=
  ⟨points quantumStrip ∩ Complex.exp ⁻¹' points (bigDisk n),
    quantumStrip.isOpen.inter ((bigDisk n).isOpen.preimage Complex.continuous_exp)⟩

theorem bigPart_le (n : ℕ) : bigPart n ≤ quantumStrip := fun _ h => h.1

theorem conf_bigPart (n : ℕ) : Conf Complex.exp (bigPart n) (bigDisk n) :=
  ⟨Complex.differentiable_exp.differentiableOn, S06O2.conf_exp.inj.mono (bigPart_le n), fun _ h => h.2⟩

theorem bigPart_cover {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ points quantumStrip) : ∃ n, K ⊆ points (bigPart n) := by
  have hc : ContinuousOn (fun z => Complex.normSq (Complex.exp z) / (2 * (Complex.exp z).im)) K := by
    refine ContinuousOn.div (Complex.continuous_normSq.comp Complex.continuous_exp).continuousOn
      (continuous_const.mul (Complex.continuous_im.comp Complex.continuous_exp)).continuousOn fun z hz => ?_
    have : 0 < (Complex.exp z).im := S03F1.mem_half.1 (S06O2.conf_exp.maps (hs hz))
    positivity
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hc).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, fun z hz => ⟨hs hz, mem_bigDisk.2 ?_⟩⟩
  have hp : 0 < (Complex.exp z).im := S03F1.mem_half.1 (S06O2.conf_exp.maps (hs hz))
  have h1 : Complex.normSq (Complex.exp z) / (2 * (Complex.exp z).im) < (n : ℝ) + 1 :=
    (hC (mem_image_of_mem _ hz)).trans_lt (hn.trans (lt_add_one _))
  rw [div_lt_iff₀ (by positivity)] at h1
  linarith

/-- The lateral law seen in a disk is dominated by the zero boundary field plus continuous functions. -/
theorem dom_lat (n : ℕ) : DomGFF (bigDisk n) ((gaussField hWin latH).map (restrictField (bigDisk n))) := by
  obtain ⟨R, mR, h⟩ := S03S2.lat_half
  have h1 := S03S2.dom_free .half (S03S2.free_pinned .half S03F1.semi_pin.1).2 (bigDisk_le n)
  rw [Measure.map_id] at h1
  have hu : ∀ k : HField, ContinuousOn (fun z : ℂ => -(R k (Real.log ‖z‖))) (points hWin) := fun k =>
    ((S03S2.log_cont (R k)).mono fun z hz => S03S2.half_nz hz).neg
  rw [h]
  have : LocallyCompactSpace (points (bigDisk n)) := (bigDisk n).isOpen.locallyCompactSpace
  have : IsProbabilityMeasure (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) :=
    (S03S2.free_pinned .half S03F1.semi_pin.1).1.1
  refine S03S2.domGFF_iff.2 (S03S2.dom_cell (h := fun k : HField => k) (bigDisk n).isOpen.measurableSet (bigDisk_le n)
    subset_rfl aemeasurable_id (fun z => (S03S2.meas_path mR _).neg) hu (fun k => (hu k).mono (bigDisk_le n)) ?_)
  rw [Measure.map_id']
  exact S03S2.domGFF_iff.1 h1

theorem good_pull (n : ℕ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (bigDisk n)}
    (hZ : GFF P Z (fun _ => 0)) : ∀ᵐ ω ∂P, CircleGood (S03F1.comp (bigPart n) Complex.exp (Z ω)) := by
  have hb : Bornology.IsBounded (points (bigDisk n)) := Metric.isBounded_ball
  have h1 := step_chart (bigDisk n) hb
  have hG := Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded hb) (S03S2.zero_loc (bigDisk n))
  have h2 : P.map Z = gffLaw (bigDisk n) 0 := by
    have := (S03S2.gff_iff_zb.1 hZ).2.map_eq (S03S2.gff_iff_zb.1 hG).2
    rwa [Measure.map_id] at this
  rw [← h2] at h1
  refine (ae_of_ae_map hZ.2.1.aemeasurable h1).mono fun ω h => ?_
  have hc := conf_bigPart n
  exact (raw_pull h hc.diff hc.inj hc.maps continuousOn_const).circleGood

theorem good_part (n : ℕ) : ∀ᵐ Y ∂gaussField hWin latH,
    CircleGood (S03F1.comp (bigPart n) Complex.exp (restrictField (bigDisk n) Y)) := by
  have : LocallyCompactSpace (points (bigDisk n)) := (bigDisk n).isOpen.locallyCompactSpace
  refine ae_of_ae_map (p := fun h => CircleGood (S03F1.comp (bigPart n) Complex.exp h))
    (Lib.N2_3R.measurable_restrictField (bigDisk_le n)).aemeasurable ?_
  exact S03A2.dom_event (A := points (bigDisk n)) (E := id)
    (Good := fun h => CircleGood (S03F1.comp (bigPart n) Complex.exp h)) (bigDisk n).isOpen.measurableSet subset_rfl
    subset_closure measurable_id
    (fun h u hu hh => by
      show CircleGood (S03F1.comp (bigPart n) Complex.exp (h + regular _ u))
      rw [S03S2.comp_add (conf_bigPart n) h hu]
      exact P52.circleGood_add hh (hu.comp (conf_bigPart n).diff.continuousOn (conf_bigPart n).maps))
    (fun Ω _ P Z hZ => good_pull n hZ) (S03S2.domGFF_iff.1 (dom_lat n))

/-- Circle averages which are good on an exhaustion are good. -/
theorem circleGood_glue {U : Window} {h : Fld U} (V : ℕ → Window) (hV : ∀ n, V n ≤ U)
    (hc : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∃ n, K ⊆ points (V n))
    (H : ∀ n, CircleGood (restrictField (V n) h)) : CircleGood h := by
  have ev : ∀ (n : ℕ) (z : ℂ) (r : ℝ), (z, r) ∈ circleDomain (V n) →
      (fun k => restrictField (V n) h (circleTest (U := V n) z r k)) =ᶠ[atTop] fun k => h (circleTest (U := U) z r k) := by
    intro n z r hz
    filter_upwards [eventually_ball hz.1 hz.2] with k hk
    rw [Lib.N2_3R.restrictField_apply (hV n)]
    congr 1; ext w
    rw [S03F1.asTest_apply (hV n), circleTest_apply hz.1 hk, circleTest_apply hz.1 (hk.trans (hV n))]
  have qe : ∀ (n : ℕ) (z : ℂ) (r : ℝ), (z, r) ∈ circleDomain (V n) →
      Tendsto (fun k => h (circleTest (U := U) z r k)) atTop (𝓝 (quantumCircle (restrictField (V n) h) z r)) :=
    fun n z r hz => ((H n).1 z r hz).congr' (ev n z r hz)
  have qe' : ∀ (n : ℕ) (z : ℂ) (r : ℝ), (z, r) ∈ circleDomain (V n) →
      quantumCircle h z r = quantumCircle (restrictField (V n) h) z r := by
    intro n z r hz
    refine scalarLimit_eq ((qe n z r hz).congr' ?_)
    filter_upwards [eventually_ball hz.1 (hz.2.trans (hV n))] with k hk
    unfold circleTerm
    exact (ite_eq_left ⟨hz.1, hk⟩).symm
  refine ⟨fun z r hz => ?_, fun p hp => ?_⟩
  · obtain ⟨n, hn⟩ := hc _ (isCompact_closedBall z r) hz.2
    rw [qe' n z r ⟨hz.1, hn⟩]
    exact qe n z r ⟨hz.1, hn⟩
  · obtain ⟨ρ, hρ, hs⟩ := exists_larger hp
    obtain ⟨n, hn⟩ := hc _ (isCompact_closedBall p.1 ρ) hs
    have hm : p ∈ circleDomain (V n) := ⟨hp.1, (Metric.closedBall_subset_closedBall hρ.le).trans hn⟩
    have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q ∈ circleDomain (V n) := by
      have e1 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, 0 < q.2 := continuousAt_snd.eventually (Ioi_mem_nhds hp.1)
      have e2 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, dist q.1 p.1 + q.2 < ρ := by
        have : ContinuousAt (fun q : ℂ × ℝ => dist q.1 p.1 + q.2) p := by fun_prop
        refine this.eventually (Iio_mem_nhds ?_)
        simpa using hρ
      filter_upwards [e1, e2] with q h1 h2
      exact ⟨h1, (Metric.closedBall_subset_closedBall' (by linarith)).trans hn⟩
    have h2 : ContinuousAt (fun q : ℂ × ℝ => quantumCircle (restrictField (V n) h) q.1 q.2) p :=
      ((H n).2 p hm).continuousAt h1
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [h1] with q hq
    exact (qe' n q.1 q.2 hq).symm

/-- **All interior circle averages of the lateral field of the strip.** -/
theorem lat_circleGood : ∀ᵐ Y ∂gaussField hWin latH, CircleGood (S03F1.comp quantumStrip Complex.exp Y) := by
  filter_upwards [ae_all_iff.2 good_part] with Y hY
  refine circleGood_glue bigPart bigPart_le (fun K hK hs => bigPart_cover hK hs) fun n => ?_
  have h1 := hY n
  have e : S03F1.comp (bigPart n) Complex.exp (restrictField (bigDisk n) Y) =
      restrictField (bigPart n) (S03F1.comp quantumStrip Complex.exp Y) := by
    rw [P53.rest_comp S06O2.conf_exp (bigPart_le n)]
    have hc := conf_bigPart n
    exact Lib.N25_6.pullAdd_restrict_domain (bigDisk_le n) hc.diff hc.inj hc.maps continuousOn_const Y
  rwa [e] at h1

end CriticalFK.P110
