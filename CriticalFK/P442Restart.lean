import CriticalFK.P442Cauchy
import CriticalFK.F04StandardBorel
import Mathlib.Probability.Kernel.CondDistrib

/-! Restart of the raw pair at a fixed time, and its disintegration over the end point. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
namespace CriticalFK.P442
open F04

/-- A càdlàg path composed with a continuous nondecreasing change of time. -/
lemma cadlag_comp {E : Type*} [TopologicalSpace E] {x : ℝ≥0 → E} (hx : IsCadlag x)
    {φ : ℝ≥0 → ℝ≥0} (hc : Continuous φ) (hm : Monotone φ) : IsCadlag (fun u => x (φ u)) where
  isRightContinuous u := by
    have h1 : ContinuousWithinAt x (Ici (φ u)) (φ u) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous (φ u))
    exact ContinuousWithinAt.comp h1 hc.continuousWithinAt
      (fun v (hv : u < v) => hm (le_of_lt hv))
  tendsto_nhdsLT u := by
    by_cases h : ∃ v < u, φ v = φ u
    · obtain ⟨v, hv, he⟩ := h
      refine ⟨x (φ u), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hv] with r hr
      rw [le_antisymm (hm hr.2.le) (he ▸ hm hr.1.le)]
    · push Not at h
      obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (φ u)
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩)⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact lt_of_le_of_ne (hm (le_of_lt hv)) (h v hv)

lemma cadlag_after (T : ℝ≥0) {x : ℝ≥0 → ℝ × ℝ} (hx : IsCadlag x) :
    IsCadlag (fun u => x (T + u) - x T) := by
  have h := cadlag_comp hx (φ := fun u => T + u) (by fun_prop) (fun a b h => add_le_add le_rfl h)
  exact h.continuous_comp (continuous_id.sub continuous_const : Continuous fun y => y - x T)

/-- The path after time `T`, started again from zero. -/
def after (T : ℝ≥0) (w : X) : X := ⟨fun u => w.val (T + u) - w.val T, cadlag_after T w.2⟩

lemma measurable_after (T : ℝ≥0) : Measurable (after T) :=
  Measurable.subtype_mk (Measurable.of_eval fun _ => (measurable_val _).sub (measurable_val _))

lemma after_law (T : ℝ≥0) : PL.map (after T) = PL := by
  have hP : IsCauchyPairLaw PL := P162.rawCauchy_spec
  have hm := measurable_after T
  have m1 : ∀ t : ℝ≥0, Measurable fun w : X => (w.val t).1 := fun t => (measurable_val t).fst
  have m2 : ∀ t : ℝ≥0, Measurable fun w : X => (w.val t).2 := fun t => (measurable_val t).snd
  refine raw_cauchy_unique ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    Transfer.levy_map m1 (fun w => w.2.continuous_comp continuous_fst) hm
      (Markov.isLevy_after hP.2.1 T),
    Transfer.levy_map m2 (fun w => w.2.continuous_comp continuous_snd) hm
      (Markov.isLevy_after hP.2.2.1 T), ?_, fun t => ⟨(m1 t).aemeasurable, ?_⟩,
      fun t => ⟨(m2 t).aemeasurable, ?_⟩⟩ hP
  · refine (Transfer.independent_pair_map_iff hm (Measurable.of_eval m1) (Measurable.of_eval m2)).2 ?_
    have hg : Measurable fun (y : ℝ≥0 → ℝ) (t : ℝ≥0) => y (T + t) - y T :=
      Measurable.of_eval fun t => (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact hP.2.2.2.1.comp hg hg
  · rw [Measure.map_map (m1 t) hm]
    have h := (hP.2.1.stat T (T + t) le_self_add).map_eq
    rw [add_tsub_cancel_left] at h
    exact h.trans (hP.2.2.2.2.1 t).map_eq
  · rw [Measure.map_map (m2 t) hm]
    have h := (hP.2.2.1.stat T (T + t) le_self_add).map_eq
    rw [add_tsub_cancel_left] at h
    exact h.trans (hP.2.2.2.2.2 t).map_eq

/-- The past and the restarted path are independent. -/
lemma restart_law (T : ℝ≥0) :
    PL.map (fun w => (past T w, after T w)) = (PL.map (past T)).prod PL := by
  have hi : IndepFun (past T) (after T) PL := by
    have h := Markov.raw_past_future P162.rawCauchy_spec T
    rw [IndepFun_iff_Indep] at h ⊢
    have e : MeasurableSpace.comap (after T) inferInstance =
        MeasurableSpace.comap (fun (w : X) (u : ℝ≥0) => w.val (T + u) - w.val T)
          MeasurableSpace.pi := by
      change MeasurableSpace.comap (after T) (MeasurableSpace.comap Subtype.val _) = _
      rw [MeasurableSpace.comap_comp]; rfl
    rw [e]; exact h
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_past T).aemeasurable
    (measurable_after T).aemeasurable).1 hi, after_law]

/-- A functional of the past of one copy and of a second independent copy. -/
lemma restart_lintegral (T : ℝ≥0) {K : (Iic T → ℝ × ℝ) × X → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ a, (∫⁻ d, K (past T a, d) ∂PL) ∂PL = ∫⁻ w, K (past T w, after T w) ∂PL := by
  rw [← lintegral_map (f := K) hK ((measurable_past T).prodMk (measurable_after T)), restart_law]
  have : IsProbabilityMeasure (PL.map (past T)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_past T).aemeasurable).2 inferInstance
  rw [lintegral_prod _ hK.aemeasurable,
    lintegral_map hK.lintegral_prod_right' (measurable_past T)]

instance : Nonempty X := ⟨⟨0, IsCadlag.const⟩⟩

/-- The raw path given its value at time `T` (defined up to null sets of values). -/
def ker (T : ℝ≥0) : Kernel (ℝ × ℝ) X := condDistrib id (fun w : X => w.val T) PL

instance (T : ℝ≥0) : IsMarkovKernel (ker T) := by unfold ker; infer_instance

lemma measurable_ker (T : ℝ≥0) {A : Type*} [MeasurableSpace A] {g : A → ℝ × ℝ} (hg : Measurable g)
    {F : A × X → ℝ≥0∞} (hF : Measurable F) : Measurable (fun a => ∫⁻ d, F (a, d) ∂ker T (g a)) :=
  hF.lintegral_kernel_prod_right' (κ := (ker T).comap g hg)

/-- Disintegration over the end point. -/
lemma disintegrate {T : ℝ≥0} (hT : 0 < T) {Φ : (ℝ × ℝ) × X → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ (w.val T, w) ∂PL = ∫⁻ y, rho T y * ∫⁻ a, Φ (y, a) ∂ker T y := by
  have h := compProd_map_condDistrib (μ := PL) (X := fun w : X => w.val T) (Y := id)
    (measurable_val T).aemeasurable aemeasurable_id
  have : IsProbabilityMeasure (PL.map (fun w : X => w.val T)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_val T).aemeasurable).2 inferInstance
  have h2 : ∫⁻ w, Φ (w.val T, w) ∂PL = ∫⁻ p, Φ p ∂(PL.map fun w : X => (w.val T, id w)) := by
    rw [lintegral_map hΦ ((measurable_val T).prodMk measurable_id)]; rfl
  rw [h2, ← h, Measure.lintegral_compProd hΦ,
    lintegral_map hΦ.lintegral_kernel_prod_right' (measurable_val T)]
  exact marginal hT (measurable_ker T measurable_id hΦ)

end CriticalFK.P442
