import CriticalFK.P662Gaussian
import CriticalFK.P662Events
import CriticalFK.F04CadlagLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open F04 S07 F04.Subordination

lemma scalar_good_clock {x : ℝ≥0 → ℝ≥0} (hx : MoT.Pf.S02_B3b.Path x)
    (hn : MoT.Lev.leb (closure (range x)) = 0) {r : ℝ} (hr : r ≠ 0)
    {A : Set ℝ} (hA : A.Countable) :
    ∀ᵐ w : F04.Subordination.BrownianPath ∂ MoT.Lev.wiener, ∀ q : RawPath,
      (∀ t, (q.val t).1 = r * w (x t)) → ScalarGood q A := by
  filter_upwards [brownian_clock hx.mono.monotone hr hA] with w hw q hq
  have hj (t : ℝ≥0) (ht : 0 < t) :
      jump q .left t = r * (w (x t) - w (Function.leftLim x t)) := by
    have he : sidePath (0, q) .left = fun t => r * w (x t) := funext hq
    change sidePath (0, q) .left t - Function.leftLim (sidePath (0, q) .left) t = _
    rw [he, compose_left hx.mono.monotone w ht]
    ring
  have hclock (t : ℝ≥0) (ht : 0 < t) (hj0 : jump q .left t ≠ 0) :
      Function.leftLim x t < x t := by
    apply lt_of_le_of_ne (hx.mono.monotone.leftLim_le le_rfl)
    intro he
    apply hj0
    rw [hj t ht, he, sub_self, mul_zero]
  refine ⟨fun t ht h0 => ?_, ?_, ?_⟩
  · rw [hj t ht]
    exact (hw.1 t (hclock t ht h0)).2
  · intro s hs t ht he
    apply hw.2 (hclock s hs.1 hs.2) (hclock t ht.1 ht.2)
    simpa only [hj s hs.1, hj t ht.1] using he
  · intro n
    obtain ⟨t, ht, hxt⟩ := clock_jump_between hx hn (eps_pos n)
    refine ⟨t, ht, ?_⟩
    rw [hj t ht.1]
    exact (hw.1 t hxt).1

/-- One coordinate of the raw Cauchy pair, retaining the almost sure jump facts. -/
theorem scalar_law_exists : ∃ Q : Measure RawPath,
    IsProbabilityMeasure Q ∧
    MoT.Lev.IsLevy (fun t w => (w.val t).1) Q ∧
    (∀ t, HasLaw (fun w => (w.val t).1) (cauchyMeasure 0 (cauchyTimeScale t)) Q) ∧
    (∀ A : Set ℝ, A.Countable → ∀ᵐ w ∂ Q, ScalarGood w A) := by
  obtain ⟨Ω, mΩ, P, T, hP, hT⟩ := half_stable_clock_exists
  letI := mΩ
  letI := hP
  let R := P.prod MoT.Lev.wiener
  let Y : ℝ≥0 → Ω × F04.Subordination.BrownianPath → ℝ := fun t p => (Real.pi / 2) * run T t p
  have hm : ∀ t, Measurable (Y t) := fun t => (measurable_run hT.meas t).const_mul _
  have hY : MoT.Lev.IsLevy Y R := Transfer.levy_scale (run_levy hT) _
  have hYlaw : ∀ t, HasLaw (Y t) (cauchyMeasure 0 (cauchyTimeScale t)) R := fun t =>
    scaled_run_law hT ⟨Real.pi / 2, by positivity⟩ t
  let X : (Ω × F04.Subordination.BrownianPath) → CoordinatePath := fun p t => (Y t p, 0)
  have hmX : Measurable X := Measurable.of_eval fun t => (hm t).prodMk measurable_const
  have hc : ∀ᵐ p ∂ R, IsCadlag (X p) := by
    filter_upwards [hY.cadlag] with p hp
    exact hp.continuous_comp (show Continuous (fun y : ℝ => (y, (0 : ℝ))) by fun_prop)
  obtain ⟨φ, hφ, he⟩ := CanonicalLaw.cadlag_version hmX hc
  have hmL : ∀ t, Measurable (fun w : RawPath => (w.val t).1) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have heL : ∀ᵐ p ∂ R, ∀ t, Y t p = ((φ p).val t).1 := by
    filter_upwards [he] with p hp t
    exact (congrArg (fun f : CoordinatePath => (f t).1) hp).symm
  refine ⟨R.map φ, ?_, ?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  · exact Transfer.levy_map hmL (fun w => w.property.continuous_comp continuous_fst)
      hφ (Transfer.levy_congr hY heL)
  · intro t
    exact CanonicalLaw.law_map hφ (hmL t) ((hYlaw t).congr
      (heL.mono fun p hp => (hp t).symm))
  · intro A hA
    apply ae_map_of_null hφ (scalar_null hA _)
    apply ae_prod_of_ae_ae ((scalar_null hA (R.map φ)).preimage
      ⟨hφ, Measure.AbsolutelyContinuous.rfl⟩)
    filter_upwards [MoT.Pf.S02_B3b.ae_path hT, hT.null,
      Measure.ae_ae_of_ae_prod he] with ω hω hn hrep
    filter_upwards [scalar_good_clock hω hn
      (r := (Real.pi / 2) * Real.sqrt 2) (by positivity) hA, hrep] with w hw heq
    apply hw (φ (ω, w))
    intro t
    rw [heq]
    simp only [X, Y, run]
    ring

end CriticalFK.P662
