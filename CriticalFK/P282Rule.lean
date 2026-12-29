import CriticalFK.S41DefsCut
import CriticalFK.P99Critical
import MoT.S15A51B
import MoT.Sk03JoinB
import MoT.S03S2F
import MoT.Pf.S18_N5Ra

/-! P282: almost every bead obeys the rule of the length for all charts, for a whole sequence of parameters below 2 at once,
for each weight and also at `γ = 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P282
open CriticalFK.S41

theorem edge_bead (γ W : ℝ) : LocGFFEdge hWin {0}ᶜ (beadLaw γ W) := by
  set c := wedgeDrift γ W with hc
  set P := noise.prod (S41.heightLaw c) with hP
  have e : beadLaw γ W = P.map fun p => p.1.2 + regular hWin fun z =>
      (p.2 + hat 2 c p.1.1 (Real.log ‖z‖)) - Q γ * Real.log ‖z‖ := rfl
  rw [e]
  refine S03S2.locGFFEdge_add (P := P) (h := fun p => p.1.2) isOpen_compl_singleton measurable_fst.snd.aemeasurable
    (fun z => ?_) ?_ ?_
  · exact (measurable_snd.add ((measurable_hat 2 c).comp (measurable_fst.fst.prodMk measurable_const))).sub_const _
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (SRO3.ae_good_sample latH)] with p hp
    have h1 : Continuous (hat 2 c p.1.1) := (SRO3.hat_good zero_le_two c hp).1
    have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine ({0}ᶜ : Set ℝ)) :=
      ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (S03S2.half_edge hz)
    exact (continuousOn_const.add (h1.comp_continuousOn hl)).sub (continuousOn_const.mul hl)
  · refine S03S2.edge_mono S03S2.edge_latH ?_
    have q1 : Measure.QuasiMeasurePreserving (Prod.snd : Noise → HField) noise (gaussField hWin latH) :=
      Measure.quasiMeasurePreserving_snd
    exact (q1.comp (Measure.quasiMeasurePreserving_fst (μ := noise) (ν := S41.heightLaw c))).absolutelyContinuous

theorem ae_rule (γ W : ℝ) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 2) : ∀ᵐ h ∂beadLaw γ W, EdgeRule η hWin {0}ᶜ h :=
  (MoT.Sk03.lem3_1 hη).2.1 hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton) (edge_bead γ W)

/-- The chart with `Q_γ` is the chart with `Q_η`, up to a constant. -/
theorem chg_change (γ η : ℝ) {a : ℝ} (ha : 0 < a) (h : HField) :
    chg γ hWin (mulChart (a : ℂ)) h = S15A51.mv η a ((Q γ - Q η) * Real.log a) h := by
  have hc := conf_mul_half ha
  have hd : ∀ z, deriv (mulChart (a : ℂ)) z = a := fun z => by
    show deriv (fun z : ℂ => (a : ℂ) * z) z = a
    rw [deriv_const_mul _ differentiableAt_fun_id]; simp
  have e : corr γ (mulChart (a : ℂ)) = fun z => corr η (mulChart (a : ℂ)) z + (Q γ - Q η) * Real.log a := by
    funext z
    unfold corr
    rw [hd, Complex.norm_real, Real.norm_of_nonneg ha.le]; ring
  unfold S15A51.mv IGBlueprint.shift chg
  rw [e]
  exact MoT.Pf.S18_N5.pullAdd_add_fun h hc.diff hc.inj hc.maps (hc.corr_cont η) continuousOn_const

end CriticalFK.P282
