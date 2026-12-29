import CriticalFK.P129Transfer
import CriticalFK.P129Meas
import CriticalFK.P129Below
import MoT.S03S2F

/-! A field plus the independent random function of an expansion. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06

theorem HasExpn.neg {V : Window} {D : ℂ → ℂ → ℝ} (h : HasExpn V D) : HasExpn V fun z w => -D z w := by
  obtain ⟨ι, _, E, hE⟩ := h
  refine ⟨ι, inferInstance, ⟨E.a, fun i => !E.s i, E.e, E.nonneg, E.summ, E.cont, E.bdd⟩, fun z hz w hw => ?_⟩
  show _ = -D z w
  rw [← hE z hz w hw]
  unfold Expn.ker
  rw [← tsum_neg]
  refine tsum_congr fun i => ?_
  unfold Expn.sgn
  rcases Bool.eq_false_or_eq_true (E.s i) with h | h <;> simp [h]

theorem hasExpn_bdd {V : Window} {f : ℂ → ℝ} (hf : Continuous f) {R : ℝ} (hV : points V ⊆ Metric.closedBall 0 R) :
    HasExpn V fun z w => f z + f w := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuousOn
  exact hasExpn_sum hf.continuousOn fun z hz => hM z (hV hz)

theorem noisy {V : Window} (hV : IsConnected (points V)) {w : ℂ → ℝ≥0∞} (hw : ContinuousOn w (points V)) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fld V} (hX : Measurable X) (H : LocGFF V (P.map X))
    {ι : Type} [Countable ι] (E : Expn V ι) (b : Bool) :
    Measurable (fun p : Ω × (ι → ℝ) => X p.1 + regular V (E.fn b p.2)) ∧
    LocGFF V ((P.prod (noise ι)).map fun p => X p.1 + regular V (E.fn b p.2)) ∧
    ∀ᵐ p ∂P.prod (noise ι),
      Below (points V) (ENNReal.ofReal (Real.exp (xi0 * tot E.a p.2))) (wP V w (X p.1 + regular V (E.fn b p.2))) (wP V w (X p.1)) ∧
      Below (points V) (ENNReal.ofReal (Real.exp (xi0 * tot E.a p.2))) (wP V w (X p.1)) (wP V w (X p.1 + regular V (E.fn b p.2))) := by
  have hadd : Measurable fun p : Fld V × Fld V => p.1 + p.2 := S03S2.meas_add measurable_fst measurable_snd
  have m1 : Measurable (fun p : Ω × (ι → ℝ) => X p.1 + regular V (E.fn b p.2)) :=
    hadd.comp ((hX.comp measurable_fst).prodMk ((E.reg_meas b).comp measurable_snd))
  have m0 : Measurable fun p : Ω × (ι → ℝ) => X p.1 := hX.comp measurable_fst
  have H0 : LocGFF V ((P.prod (noise ι)).map fun p => X p.1) := by
    have : (P.prod (noise ι)).map (fun p => X p.1) = P.map X := by
      rw [show (fun p : Ω × (ι → ℝ) => X p.1) = X ∘ Prod.fst from rfl, ← Measure.map_map hX measurable_fst, Measure.map_fst_prod]
      simp
    rwa [this]
  classical
  have H1 : LocGFF V ((P.prod (noise ι)).map fun p => X p.1 + regular V (E.fn b p.2)) := by
    have e : (fun p : Ω × (ι → ℝ) => X p.1 + regular V (E.fn b p.2)) =
        fun p => X p.1 + regular V (fun z => if z ∈ points V then E.fn b p.2 z else 0) := by
      funext p
      rw [S03S2.reg_congr (W := V) (f := E.fn b p.2) (g := fun z => if z ∈ points V then E.fn b p.2 z else 0) fun z hz => (ite_eq_left hz).symm]
    rw [e]
    refine S03S2.locGFF_add m0.aemeasurable (fun z => ?_) (ae_of_all _ fun p => ?_) H0
    · by_cases hz : z ∈ points V
      · simp only [hz, ite_true]; exact (E.fn_meas b hz).comp measurable_snd
      · simp only [hz, ite_false]; exact measurable_const
    · exact (E.fn_cont b p.2).congr fun z hz => ite_eq_left hz
  refine ⟨m1, H1, ?_⟩
  have hc : ∀ p : Ω × (ι → ℝ), ContinuousOn (E.fn b p.2) (points V) := fun p => E.fn_cont b p.2
  have b1 := below_version hV (f := fun p : Ω × (ι → ℝ) => E.fn b p.2) m0 m1 H0 H1 (ae_of_all _ fun p => ⟨hc p, rfl⟩) hw
  have b2 := below_version hV (f := fun p : Ω × (ι → ℝ) => fun z => -E.fn b p.2 z) m1 m0 H1 H0 (ae_of_all _ fun p => ⟨(hc p).neg, by
    have : regular V (fun z => E.fn b p.2 z + -E.fn b p.2 z) = regular V (E.fn b p.2) + regular V (fun z => -E.fn b p.2 z) :=
      S03S2.reg_add (W := V) (S03S2.loc_cont (hc p)) (S03S2.loc_cont (hc p).neg)
    rw [add_assoc, ← this]
    have e : (fun z => E.fn b p.2 z + -E.fn b p.2 z) = fun _ => (0 : ℝ) := funext fun z => add_neg_cancel _
    rw [e]
    refine S03S2.fext fun φ => ?_
    show _ = X p.1 φ + regular V (fun _ => (0 : ℝ)) φ
    rw [S03S2.reg_apply (continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)]; simp⟩) hw
  have hx : 0 ≤ xi0 := gamma0_spec.2.2.1.le
  filter_upwards [b1, b2] with p b1 b2
  refine ⟨b1 _ _ subset_rfl fun z hz => ?_, b2 _ _ subset_rfl fun z hz => ?_⟩
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (E.fn_abs b p.2 hz)) hx))
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (E.fn_abs b p.2 hz)) hx))

end CriticalFK.P129
