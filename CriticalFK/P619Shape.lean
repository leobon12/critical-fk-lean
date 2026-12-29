import CriticalFK.P619Link
import CriticalFK.P482Rado
import CriticalFK.P39S08
import CriticalFK.P615Chart
import CriticalFK.P207ValidRecords
import CriticalFK.P612Charts
import CriticalFK.P189Borel
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-! P619: almost every shape of the chain comes from a simple loop; its normalized chart is continuous up to the circle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P619
open S49 S08
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)
open InteractingSLE.WangWu (jordanIn)

/-- A loop around 0 of the good kind. -/
def Fine (L : Loop) : Prop := L.IsSimple ∧ P170.Tame L
/-- A shape of a good loop. -/
def Good (a : ChainShape) : Prop := ∃ L : Loop, Fine L ∧ a.1 = normalizedMap L ∧ a.2.1 = loopSpan L

/-- A chart of a shape: the normalized Riemann map with its boundary values. -/
structure Closed (φ : ℂ → ℂ) (a : ChainShape) : Prop where
  cont : ContinuousOn φ (closedBall 0 1)
  inj : InjOn φ (closedBall 0 1)
  diff : DifferentiableOn ℂ φ (ball 0 1)
  zero : φ 0 = 0
  eq : EqOn (openExtension a.1) φ (ball 0 1)
  rim : ∀ u ∈ sphere (0 : ℂ) 1, φ u ≠ 0 ∧ |Real.log ‖φ u‖| ≤ a.2.1

/-- The Riemann map of a good loop with its boundary values, a chart of the inside. -/
theorem loop_chart {L : Loop} (h : Fine L) : ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedBall 0 1) ∧ InjOn ψ (closedBall 0 1) ∧
    DifferentiableOn ℂ ψ (ball 0 1) ∧ ψ 0 = 0 ∧ ψ '' ball 0 1 = flat (loopInterior L) ∧ ψ '' sphere 0 1 = flat L.trace ∧
    EqOn (openExtension (interiorMap L)) ψ (ball 0 1) ∧ 0 < conformalRadius L := by
  obtain ⟨hs, h0, hp⟩ := h
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by rw [← P615.flat_interior hs hp]; exact h0
  obtain ⟨φ, hc, hi, hd, hz, hb, hS, hder⟩ := P482.normalized_map hJ h0'
  have hu := P39.interiorMap_unique hJ h0' (f := φ)
    ⟨hd, hb ▸ mapsTo_image _ _, hi.mono ball_subset_closedBall, hb ▸ surjOn_image _ _⟩ hz hder
  have he : EqOn (openExtension (interiorMap L)) φ (ball 0 1) := by
    rw [P39.s08_interiorMap_eq hs hp h0, P39.openExtension_interiorMap]
    exact fun w hw => (hu hw).symm
  refine ⟨φ, hc, hi, hd, hz, by rw [hb, P615.flat_interior hs hp], by rw [hS, P615.flat_trace], he, ?_⟩
  have h1 : deriv (openExtension (interiorMap L)) 0 = deriv φ 0 :=
    (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq
  rw [conformalRadius, h1]
  exact norm_pos_iff.2 hder.ne'

theorem openExtension_smul (c : ℝ) (f : InteriorMap) (z : ℂ) : openExtension (c • f) z = (c : ℂ) * openExtension f z := by
  unfold openExtension
  split_ifs with h
  · simp
  · simp

/-- The chart of the inside of a good loop, read from its log-radius and its shape. -/
theorem seam_eq {L : Loop} (h : 0 < conformalRadius L) {a : ChainShape} (ha : a.1 = normalizedMap L) (u : ℂ) :
    S49.seamChart (logRadius L) a u = openExtension (interiorMap L) u := by
  rw [S49.seamChart, ha, normalizedMap, openExtension_smul, logRadius, Real.exp_log h, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_mul]

theorem good_closed {a : ChainShape} (h : Good a) : ∃ φ, Closed φ a := by
  obtain ⟨L, hL, h1, h2⟩ := h
  obtain ⟨ψ, hc, hi, hd, hz, -, hS, he, hr⟩ := loop_chart hL
  have hr' : ((conformalRadius L)⁻¹ : ℝ) ≠ 0 := inv_ne_zero hr.ne'
  have hr'' : (((conformalRadius L)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'
  refine ⟨fun u => (((conformalRadius L)⁻¹ : ℝ) : ℂ) * ψ u, continuousOn_const.mul hc,
    fun x hx y hy hxy => hi hx hy (mul_left_cancel₀ hr'' hxy), hd.const_mul _, by simp [hz], fun u hu => ?_, fun u hu => ?_⟩
  · rw [h1, normalizedMap, openExtension_smul, he hu]
  · have h3 : ψ u ∈ flat L.trace := hS ▸ mem_image_of_mem ψ hu
    have h4 : ψ u ≠ 0 := P170.tame_ne hL.2 h3
    refine ⟨mul_ne_zero hr'' h4, ?_⟩
    have h5 : Real.log ‖(((conformalRadius L)⁻¹ : ℝ) : ℂ) * ψ u‖ = Real.log ‖ψ u‖ - logRadius L := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
        Real.log_mul hr' (norm_ne_zero_iff.2 h4), Real.log_inv, logRadius]; ring
    rw [h5, h2]
    exact (P170.span_bound hL.2.1 hL.2.2 h3).2

/-! ## Almost every shape is good -/

theorem hole_fine {r : Rec deletedPlane} (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core) : Fine r.1.2 := by
  refine ⟨H.simple, H.around, fun hp => ?_⟩
  obtain ⟨z, -, he⟩ := H.sub hp
  exact OnePoint.coe_ne_infty z he

instance polishMap : PolishSpace InteriorMap := LQGMetric.polishSpace_continuousMap _ _

theorem uGood : LQGMetric.UMeasurableSet {a : ChainShape | Good a} := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  have h1 : MeasurableSet {x : ST3.ParametrizedLoop × ℝ | Function.Injective x.1 ∧ P170.Tame (ST3.loopOf x.1)} :=
    (P207.measurableSet_injective_circle.preimage measurable_fst).inter
      (P170.measurableSet_tame.preimage (ST3.loopOf_continuous.measurable.comp measurable_fst))
  have h2 : {a : ChainShape | Good a} = (fun x : ST3.ParametrizedLoop × ℝ =>
      ((normalizedMap (ST3.loopOf x.1), P170.spanZero (ST3.loopOf x.1), x.2) : ChainShape)) ''
        {x | Function.Injective x.1 ∧ P170.Tame (ST3.loopOf x.1)} := by
    ext a
    constructor
    · rintro ⟨L, ⟨⟨f, rfl, hf⟩, hT⟩, e1, e2⟩
      refine ⟨(f, a.2.2), ⟨hf, hT⟩, ?_⟩
      have : P170.spanZero (ST3.loopOf f) = loopSpan (ST3.loopOf f) := ite_eq_left hT.1
      exact Prod.ext e1.symm (Prod.ext (this.trans e2.symm) rfl)
    · rintro ⟨⟨f, d⟩, ⟨hf, hT⟩, rfl⟩
      exact ⟨ST3.loopOf f, ⟨⟨f, rfl, hf⟩, hT⟩, rfl, ite_eq_left (show surroundsZero (ST3.loopOf f) from hT.1)⟩
  rw [h2]
  have m1 : Measurable fun x : ST3.ParametrizedLoop × ℝ => ST3.loopOf x.1 := ST3.loopOf_continuous.measurable.comp measurable_fst
  exact LQGMetric.UMeasurableSet.image ((P170.measurable_normalizedMap.comp m1).prodMk
    ((P170.measurable_spanZero.comp m1).prodMk measurable_snd)) h1

instance cutLaw_sfinite [IsProbabilityMeasure (chainShapeLaw whole)] : SFinite cutLaw := by
  unfold cutLaw; infer_instance

/-- **Almost every shape is the shape of a good loop.** -/
theorem ae_good (hE : E3_transfer) (hC : E4_chain) : ∀ᵐ a ∂chainShapeLaw whole, Good a := by
  have := hC.1
  obtain ⟨J, hJ, -⟩ := hE
  have m0 : Measurable fun r : Rec deletedPlane => readCut r.1 := measurable_readCut.comp measurable_fst
  have h1 : ∀ᵐ r ∂J, Good (readCut r.1).2.2 := by
    filter_upwards [hJ.valid] with r hr
    exact ⟨r.1.2, hole_fine hr, rfl, ite_eq_left (show surroundsZero r.1.2 from hr.around)⟩
  have h2 : ∀ᵐ x ∂cutLaw, Good x.2.2 := by
    rw [← link hJ hC]
    have hn : NullMeasurableSet {x : CField × ℝ × ChainShape | Good x.2.2} (J.map fun r => readCut r.1) := by
      rw [link hJ hC]
      exact (uGood.preimage measurable_snd.snd).nullMeasurableSet cutLaw
    rw [ae_iff]
    exact (Measure.map_apply₀ m0.aemeasurable hn.compl).trans (ae_iff.1 h1)
  have hne : twoEnded ≠ 0 := by
    intro h0
    have h4 : twoEnded univ = heightLaw univ := by rw [twoEnded, Measure.map_apply P602.measurable_twoEndedAt MeasurableSet.univ, preimage_univ]
    rw [h0, heightLaw, ← univ_prod_univ, Measure.prod_prod] at h4
    simp at h4
  have : NeZero twoEnded := ⟨hne⟩
  obtain ⟨h, h3⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  have hpi : ENNReal.ofReal (1 / Real.pi ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by have := Real.pi_pos; positivity)).ne'
  have h5 : ∀ᵐ y ∂(volume : Measure ℝ).prod (chainShapeLaw whole), Good y.2 := (Measure.absolutelyContinuous_smul hpi).ae_le h3
  obtain ⟨t, h6⟩ := (Measure.ae_ae_of_ae_prod h5).exists
  exact h6

end CriticalFK.P619
