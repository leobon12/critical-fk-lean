import CriticalFK.P662
import CriticalFK.P488Space

/-! P908: a jump of the raw Cauchy pair, and of the corner path, never lands exactly at a given height.
Given the half-stable clock, the value after a jump of the clock is a nondegenerate Gaussian variable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P908
open F04 S07 F04.Subordination P662

/-- No jump of the side `a` before `H` lands at `c`. -/
def NoLand (H : ℝ≥0∞) (w : RawPath) (a : Side) (c : ℝ) : Prop :=
  ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < H → jump w a t ≠ 0 → sidePath (0, w) a t ≠ c

lemma noLand_null (H : ℝ≥0∞) (a : Side) (c : ℝ) (μ : Measure RawPath) [SFinite μ] :
    NullMeasurableSet {w | NoLand H w a c} μ := by
  have hp : Measurable fun p : RawPath × ℝ≥0 => (((0 : ℝ≥0∞), p.1), p.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0)
    (E := {p | 0 < p.2 ∧ (p.2 : ℝ≥0∞) < H ∧ jump p.1 a p.2 ≠ 0 ∧ sidePath (0, p.1) a p.2 = c})
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd.coe_nnreal_ennreal measurable_const).inter
      ((measurableSet_eq_fun (measurable_jump a) measurable_const).compl.inter
        (measurableSet_eq_fun ((P142.measurable_side_joint a).comp hp) measurable_const))))
  convert h.compl using 1
  ext w
  simp only [NoLand, mem_ofPred_eq, mem_compl_iff, not_exists, not_and, ne_eq]

lemma clock_noLand {x : ℝ≥0 → ℝ≥0} (hx : MoT.Pf.S02_B3b.Path x) {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    ∀ᵐ w : F04.Subordination.BrownianPath ∂ MoT.Lev.wiener, ∀ q : RawPath,
      (∀ t, (q.val t).1 = r * w (x t)) → NoLand ⊤ q .left c := by
  let J := {t | Function.leftLim x t < x t}
  have hJ : J.Countable := clock_jump_countable hx.mono.monotone
  have h1 : ∀ᵐ w : F04.Subordination.BrownianPath ∂ MoT.Lev.wiener, ∀ t ∈ J, w (x t) - w 0 ≠ c / r := by
    refine (ae_ball_iff hJ).2 fun t ht => ?_
    filter_upwards [brownian_avoid (lt_of_le_of_lt (zero_le (a := Function.leftLim x t)) ht) (countable_singleton (c / r))] with w hw
    exact hw
  have h0 : ∀ᵐ w : F04.Subordination.BrownianPath ∂ MoT.Lev.wiener, w 0 = 0 := MoT.S04L1.isPreBrownianReal_wiener.eval_zero_ae_eq_zero
  filter_upwards [h1, h0] with w hw hw0 q hq t ht _ hj he
  have hjt : jump q .left t = r * (w (x t) - w (Function.leftLim x t)) := by
    have he : sidePath (0, q) .left = fun t => r * w (x t) := funext hq
    change sidePath (0, q) .left t - Function.leftLim (sidePath (0, q) .left) t = _
    rw [he, compose_left hx.mono.monotone w ht]
    ring
  have hc : t ∈ J := by
    refine lt_of_le_of_ne (hx.mono.monotone.leftLim_le le_rfl) fun e => hj ?_
    rw [hjt, e, sub_self, mul_zero]
  refine hw t hc ?_
  have h2 : r * w (x t) = c := (hq t).symm.trans he
  rw [hw0, sub_zero, ← h2, mul_div_cancel_left₀ _ hr]

/-- One coordinate of the raw pair. -/
theorem scalar_law : ∃ Q : Measure RawPath,
    IsProbabilityMeasure Q ∧
    MoT.Lev.IsLevy (fun t w => (w.val t).1) Q ∧
    (∀ t, HasLaw (fun w => (w.val t).1) (cauchyMeasure 0 (cauchyTimeScale t)) Q) ∧
    (∀ c : ℝ, ∀ᵐ w ∂ Q, NoLand ⊤ w .left c) := by
  obtain ⟨Ω, mΩ, P, T, hP, hT⟩ := half_stable_clock_exists
  let := mΩ
  let := hP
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
  · intro c
    apply ae_map_of_null hφ (noLand_null ⊤ .left c _)
    apply ae_prod_of_ae_ae ((noLand_null ⊤ .left c (R.map φ)).preimage
      ⟨hφ, Measure.AbsolutelyContinuous.rfl⟩)
    filter_upwards [MoT.Pf.S02_B3b.ae_path hT, Measure.ae_ae_of_ae_prod he] with ω hω hrep
    filter_upwards [clock_noLand hω (r := (Real.pi / 2) * Real.sqrt 2) (by positivity) c, hrep] with w hw heq
    apply hw (φ (ω, w))
    intro t
    rw [heq]
    simp only [X, Y, run]
    ring

theorem raw_exists : ∃ P : Measure RawPath, IsRawCauchyLaw P ∧ ∀ (a : Side) (c : ℝ), ∀ᵐ w ∂ P, NoLand ⊤ w a c := by
  obtain ⟨Q, hQ, hL, hl, hg⟩ := scalar_law
  let := hQ
  have hmL : ∀ t, Measurable (fun w : RawPath => (w.val t).1) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmR : ∀ t, Measurable (fun w : RawPath => (w.val t).2) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have m1 : MeasurePreserving Prod.fst (Q.prod Q) Q := measurePreserving_fst
  have m2 : MeasurePreserving Prod.snd (Q.prod Q) Q := measurePreserving_snd
  have h1 := Transfer.levy_pullback hL hmL m1
  have h2 := Transfer.levy_pullback hL hmL m2
  let P := (Q.prod Q).map combine
  have hP : IsRawCauchyLaw P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff measurable_combine.aemeasurable).2 inferInstance
    · exact Transfer.levy_map hmL (fun w => w.property.continuous_comp continuous_fst) measurable_combine h1
    · exact Transfer.levy_map hmR (fun w => w.property.continuous_comp continuous_snd) measurable_combine h2
    · exact (Transfer.independent_pair_map_iff measurable_combine
        (Measurable.of_eval hmL) (Measurable.of_eval hmR)).2
        (indepFun_prod (Measurable.of_eval hmL) (Measurable.of_eval hmL))
    · intro t
      exact CanonicalLaw.law_map measurable_combine (hmL t) (HasLaw.comp (X := Prod.fst) (hl t) m1.hasLaw)
    · intro t
      exact CanonicalLaw.law_map measurable_combine (hmR t) (HasLaw.comp (X := Prod.snd) (hl t) m2.hasLaw)
  have : IsProbabilityMeasure P := hP.1
  refine ⟨P, hP, fun a c => ae_map_of_null measurable_combine (noLand_null ⊤ a c P) ?_⟩
  cases a
  · filter_upwards [m1.quasiMeasurePreserving.ae (hg c)] with p hp t ht hH hj
    exact hp t ht hH hj
  · filter_upwards [m2.quasiMeasurePreserving.ae (hg c)] with p hp t ht hH hj
    exact hp t ht hH hj

theorem raw_noLand {P : Measure RawPath} (hP : IsRawCauchyLaw P) (a : Side) (c : ℝ) : ∀ᵐ w ∂ P, NoLand ⊤ w a c := by
  obtain ⟨Q, hQ, hg⟩ := raw_exists
  simpa only [F04.raw_cauchy_unique hP hQ] using hg a c

theorem corner_noLand {P : Measure RawPath} (hP : IsRawCauchyLaw P) {Q : Measure CornerPath} {z : ℝ × ℝ}
    (hQ : S07.IsCornerTransform P z Q) (a : Side) (c : ℝ) :
    ∀ᵐ v ∂ Q, ∀ j : ℝ≥0, IsJump v (j, a) → sidePath v a j ≠ c := by
  have hD (H : ℝ≥0) : ∀ᵐ v ∂ Q, (H : ℝ≥0∞) < v.1 → NoLand H (P145.stopPath H v.2) a c := by
    have h := P149.corner_prefix_avoids hQ H (B := {w | NoLand H w a c}ᶜ)
      (fun μ _ => (noLand_null H a c μ).compl)
      ((raw_noLand hP a (c - coordinate a z)).mono fun w hw => not_not.mpr (by
        intro t ht htH hj he
        have htH' : t < H := ENNReal.coe_lt_coe.1 htH
        refine hw t ht ENNReal.coe_lt_top (fun h0 => hj ((P149.jump_shiftstop htH' z w a).trans h0)) ?_
        rw [← he]
        cases a <;> simp [sidePath, coordinate, P145.stopPath, P145.shiftPath,
          F04.stoppedPrefix, F04.translatedPath, min_eq_left htH'.le]))
    simpa only [Set.mem_compl_iff, mem_ofPred_eq, not_not] using h
  let D := TopologicalSpace.denseSeq ℝ≥0
  filter_upwards [ae_all_iff.2 (fun n : ℕ => hD (D n)), hQ.2.2.1] with v hvD hv t hj he
  have ht' : t < v.1.toNNReal := ENNReal.coe_lt_coe.1
    (by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using hj.2.1)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ht')
  have hnT : (D n : ℝ≥0∞) < v.1 := by
    simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using ENNReal.coe_lt_coe.2 hn.2
  refine hvD n hnT t hj.1 (ENNReal.coe_lt_coe.2 hn.1) ?_ ?_
  · rw [jump_stop hn.1]; exact hj.2.2
  · rw [← he]
    have hl : t ≤ D n := hn.1.le
    cases a <;> simp [sidePath, coordinate, P145.stopPath, F04.stoppedPrefix, min_eq_left hl]

end CriticalFK.P908
#print axioms CriticalFK.P908.corner_noLand
