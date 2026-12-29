import CriticalFK.P170KilledMean
import CriticalFK.P170Density

/-! P170: the occupation integral written with bridges. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

variable {ρ : ℂ → ℝ} {V : Set ℂ}

/-- The path up to a fixed time through its end point and a bridge. -/
theorem lint_stop_br {b : ℝ≥0} (hb : 0 < b) (z : ℂ) {K : ℂ × PathC → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ w, K (tr z w b, stopC b (tr z w)) ∂wienerC =
      ∫⁻ u, gd b (u - z) * ∫⁻ w, K (u, br z u b w) ∂wienerC := by
  let L : PathC × ℂ → PathC := fun q => ⟨fun s => z + (frac s b : ℂ) * q.2 + q.1 s, by
    have := continuous_frac b; fun_prop⟩
  have hL : Measurable L := measurable_path fun s =>
    (measurable_const.add (measurable_snd.const_mul _)).add ((measurable_evalC s).comp measurable_fst)
  let F : PathC × ℂ → ℝ≥0∞ := fun q => K (z + q.2, L q)
  have hF : Measurable F := hK.comp ((measurable_const.add measurable_snd).prodMk hL)
  have e1 (w : PathC) : K (tr z w b, stopC b (tr z w)) = F (nz b w, w b - w 0) := by
    refine congrArg K (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    change z + (w (min s b) - w 0) = z + (frac s b : ℂ) * (w b - w 0) + nz b w s
    rw [nz_apply]; ring
  have e2 (w : PathC) (v : ℂ) : F (nz b w, v) = K (z + v, br z (z + v) b w) := by
    refine congrArg K (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    change z + (frac s b : ℂ) * v + nz b w s = _
    rw [nz_apply, br_apply]; ring
  have m1 : Measurable fun q : ℂ × PathC => K (q.1, br z q.1 b q.2) :=
    hK.comp (measurable_fst.prodMk (measurable_br measurable_const measurable_fst measurable_const measurable_snd))
  have m2 : Measurable fun u => ∫⁻ w, K (u, br z u b w) ∂wienerC := m1.lintegral_prod_right' (ν := wienerC)
  have m3 : Measurable fun v => ∫⁻ w, K (z + v, br z (z + v) b w) ∂wienerC := m2.comp (measurable_const_add z)
  simp only [e1]
  rw [lint_nz hb hF]
  simp only [e2]
  have m4 : Measurable fun q : PathC × ℂ => K (z + q.2, br z (z + q.2) b q.1) :=
    m1.comp ((measurable_const.add measurable_snd).prodMk measurable_fst)
  rw [lintegral_lintegral_swap (f := fun w v => K (z + v, br z (z + v) b w)) m4.aemeasurable, lint_gauss hb m3,
    ← lintegral_add_left_eq_self (μ := (volume : Measure ℂ)) (fun u => gd b (u - z) * ∫⁻ w, K (u, br z u b w) ∂wienerC) z]
  exact lintegral_congr fun v => by rw [add_sub_cancel_left]

theorem stay_stop (V : Set ℂ) (b : ℝ≥0) (ω : PathC) : Stay V (b, stopC b ω) ↔ Stay V (b, ω) := by
  refine forall₂_congr fun s hs => ?_
  change stopC b ω s ∈ V ↔ ω s ∈ V
  rw [stopC_apply, min_eq_left hs]

/-- The mean over the bridge, on the event that it stays in `V`. -/
def brV (V : Set ℂ) (H : ℝ≥0 × PathC → ℝ≥0∞) (b : ℝ≥0) (z u : ℂ) : ℝ≥0∞ :=
  gd b (u - z) * ∫⁻ w, {p | Stay V p}.indicator H (b, br z u b w) ∂wienerC

/-- **The occupation integral through bridges.** -/
theorem occ_bridge (hρ : Continuous ρ) (hV : IsOpen V) {H : ℝ≥0 × PathC → ℝ≥0∞} (hH : Measurable H) (z : ℂ) :
    ∫⁻ w, occ ρ V H (tr z w) ∂wienerC =
      ∫⁻ b in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (ρ u) * brV V H b.toNNReal z u := by
  let HV : ℝ≥0 × PathC → ℝ≥0∞ := {p | Stay V p}.indicator H
  have hHV : Measurable HV := hH.indicator (measurable_stay hV)
  let g : ℝ × PathC → ℝ≥0∞ := fun q => ENNReal.ofReal (ρ (tr z q.2 q.1.toNNReal)) * HV (q.1.toNNReal, stopC q.1.toNNReal (tr z q.2))
  have t1 : Measurable fun q : ℝ × PathC => q.1.toNNReal := measurable_real_toNNReal.comp measurable_fst
  have t2 : Measurable fun q : ℝ × PathC => tr z q.2 := (measurable_tr z).comp measurable_snd
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp (hρ.measurable.comp (measurable_eval2.comp (t2.prodMk t1)))).mul
      (hHV.comp (t1.prodMk (stopC_joint.comp (t1.prodMk t2))))
  have e1 (w : PathC) : occ ρ V H (tr z w) = ∫⁻ b in Ioi (0 : ℝ), g (b, w) := by
    have hA : MeasurableSet {b : ℝ | Stay V (b.toNNReal, tr z w)} :=
      ((isOpen_stay hV).preimage (by fun_prop : Continuous fun b : ℝ => (b.toNNReal, tr z w))).measurableSet
    rw [occ, show {b : ℝ | b ∈ Ioi 0 ∧ Stay V (b.toNNReal, tr z w)} =
      {b : ℝ | Stay V (b.toNNReal, tr z w)} ∩ Ioi 0 from by ext b; exact and_comm,
      ← Measure.restrict_restrict hA, ← lintegral_indicator hA]
    refine lintegral_congr fun b => ?_
    by_cases h : Stay V (b.toNNReal, tr z w)
    · have h' := (stay_stop V b.toNNReal (tr z w)).2 h
      rw [indicator_of_mem (show b ∈ {b : ℝ | Stay V (b.toNNReal, tr z w)} from h)]
      simp only [g, HV]
      rw [indicator_of_mem (show (b.toNNReal, stopC b.toNNReal (tr z w)) ∈ {p | Stay V p} from h')]
    · have h' : ¬ Stay V (b.toNNReal, stopC b.toNNReal (tr z w)) := fun h1 => h ((stay_stop V _ _).1 h1)
      rw [indicator_of_notMem (show b ∉ {b : ℝ | Stay V (b.toNNReal, tr z w)} from h)]
      simp only [g, HV]
      rw [indicator_of_notMem (show (b.toNNReal, stopC b.toNNReal (tr z w)) ∉ {p | Stay V p} from h'), mul_zero]
  simp only [e1]
  rw [lintegral_lintegral_swap (f := fun w b => g (b, w)) (hg.comp measurable_swap).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
  have hb' : 0 < b.toNNReal := Real.toNNReal_pos.2 hb
  have hK : Measurable fun q : ℂ × PathC => ENNReal.ofReal (ρ q.1) * HV (b.toNNReal, q.2) :=
    (ENNReal.measurable_ofReal.comp (hρ.measurable.comp measurable_fst)).mul (hHV.comp (measurable_const.prodMk measurable_snd))
  refine (lint_stop_br hb' z hK).trans (lintegral_congr fun u => ?_)
  have m1 : Measurable fun w => HV (b.toNNReal, br z u b.toNNReal w) :=
    hHV.comp (measurable_const.prodMk (measurable_br measurable_const measurable_const measurable_const measurable_id))
  have m2 : ∫⁻ w, ENNReal.ofReal (ρ u) * HV (b.toNNReal, br z u b.toNNReal w) ∂wienerC =
    ENNReal.ofReal (ρ u) * ∫⁻ w, HV (b.toNNReal, br z u b.toNNReal w) ∂wienerC := lintegral_const_mul _ m1
  beta_reduce
  rw [m2, brV]
  ring

end CriticalFK.P170
