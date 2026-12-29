import CriticalFK.I01StatementsActual9
import CriticalFK.I01StatementsOrdinaryShortcuts

/-! Logic-only assembly of the closed statements of 9.4 and 9.5 (task I02). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- L9.6 with its shells from the local construction and P8.1. α is fixed, P8.1 gives q, then the system is chosen. -/
theorem L9_6_actual_of (hs : L9_6_shells_actual) (hp : P8_1_ordinary_actual) : L9_6_actual := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg
  obtain ⟨α, hα, h⟩ := hs ξ D hD Ω x hu h0 h1 hg
  obtain ⟨q, hq, hc⟩ := hp Ω x α hα
  obtain ⟨y, hy, hl⟩ := h q hq
  obtain ⟨g, hg⟩ := hc y hl
  exact modification_spec ⟨(y, g), hy, hg⟩

/-- The owner's joint form of U9.5c for the actual visits. -/
theorem U9_5c_joint_pattern {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)}
    {D : ST2.DGMetric} {η₀ : ℝ} {r : VisitErrors Ω} (h : VisitErrorSpec x ξ D η₀ r) :
    S18.U9_5c_joint (visitsWith x ξ D η₀ r) (visitWitness x ξ D η₀) (visitPassage x ξ) (visitMetric x ξ D)
      (fun _ e => visitTransport x ξ D e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨r.1, r.2, fun N => ⟨(h1 N).1, (h1 N).2, measurableCore_measurable _ _⟩, h2, h3, h4, ?_, h6⟩
  intro N e he
  have hs : r.2 N ∩ (visitsWith x ξ D η₀ r).event ∩ (visitsWith x ξ D η₀ r).hit N e ⊆
      (visitsWith x ξ D η₀ r).event ∩ (visitsWith x ξ D η₀ r).hit N e := fun ω hω => ⟨hω.1.2, hω.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (h5 N e he)] with ω hω
  filter_upwards [hω.2] with ω' h'
  exact ⟨h'.1.1, h'.1.2.1, h'.1.2.2, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

/-- Integration of the per-hit domination, p.170: the input weight is at most Λ times the output weight. -/
theorem weight_transport {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R] (v : S18.VisitInput Ω)
    (Λ : ℝ≥0∞) (N : ℕ) (old new : ℕ → Ω → R) (hE : MeasurableSet v.event)
    (hh : ∀ e, MeasurableSet (v.hit N e)) (hel : ∀ e, MeasurableSet (v.eligible N e))
    (hT : ∀ e ∈ v.entries N, ∃ T : Kernel Ω Ω, S18.RetainedTransport v.inputLaw v.outputLaw (v.event ∩ v.hit N e)
      (old e) (new e) T Λ (v.eligible N e)) :
    ∫⁻ ω, v.inputWeight N ω ∂v.inputLaw ≤ Λ * ∫⁻ ω, v.outputWeight N ω ∂v.outputLaw := by
  have h1 : ∀ e ∈ v.entries N, v.inputLaw (v.event ∩ v.hit N e) ≤ Λ * v.outputLaw (v.eligible N e) := by
    intro e he
    obtain ⟨T, hM, hd, ha⟩ := hT e he
    have h2 : ((v.inputLaw.restrict (v.event ∩ v.hit N e)).bind T) (v.eligible N e) =
        v.inputLaw (v.event ∩ v.hit N e) := by
      rw [Measure.bind_apply (hel e) T.aemeasurable]
      have h3 : ∀ᵐ ω ∂v.inputLaw.restrict (v.event ∩ v.hit N e), T ω (v.eligible N e) = 1 := by
        filter_upwards [ha] with ω hω
        exact (prob_compl_eq_zero_iff (hel e)).1 (by
          have := hω.mono (fun y hy => hy.2)
          simpa [ae_iff, compl_def] using this)
      rw [lintegral_congr_ae h3]; simp
    calc v.inputLaw (v.event ∩ v.hit N e) = _ := h2.symm
      _ ≤ (Λ • v.outputLaw) (v.eligible N e) := hd _
      _ = Λ * v.outputLaw (v.eligible N e) := by simp
  unfold S18.VisitInput.inputWeight S18.VisitInput.outputWeight
  rw [lintegral_finset_sum _ (fun e _ => measurable_const.indicator (hE.inter (hh e))),
    lintegral_finset_sum _ (fun e _ => measurable_const.indicator (hel e)), Finset.mul_sum]
  refine Finset.sum_le_sum (fun e he => ?_)
  rw [lintegral_indicator_const (hE.inter (hh e)), lintegral_indicator_const (hel e)]
  calc _ ≤ ENNReal.ofReal (S18.weight v.ξ (v.label N e)) * (Λ * v.outputLaw (v.eligible N e)) := by
        gcongr; exact h1 e he
    _ = _ := by ring

end CriticalFK.I01
