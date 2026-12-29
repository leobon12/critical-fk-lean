import CriticalFK.P31FiniteJumpTimes
import CriticalFK.P31PredictableCompensation
import CriticalFK.P31CutoffConvergence
import CriticalFK.F04StrongMarkov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem realization_of_stable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P) (hm : Measurable N)
    {Y : Ω → Path} (hmY : Measurable Y)
    (he : ∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (transportAtoms r skew (N ω)))
    (hs : MoT.Lev.IsStable r (fun t ω => eval (Y ω) t) P) :
    Realization P c r skew Y (fun ω => transportAtoms r skew (N ω)) (poissonFiltration N P) := by
  have := MoT.POIA.isProbabilityMeasure hN
  have hNp := transport_poisson hc.le r skew hN
  have hmp := (measurable_transportAtoms r skew).comp hm
  have hmax := path_small_maximal hc r skew hNp hmp he
  have hi := transported_increments hc.le r skew hN hm
    (fun t => ((measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp
      ((GMCTilings.CadlagPath.measurable_eval t).comp hmY))))
    (he.mono fun ω h t => congrFun h t)
  have ha := path_atoms hc r skew hNp hmp he
  refine ⟨hmY, hmp, hNp, hs, hi, ha, ?_, ?_, hmax,
    transported_predictable_compensation hc.le r skew hN hm,
    fun δ hδ => firstLargeJump_stopping hi.adapted hδ,
    fun δ hδ => firstLargeJump_finite hc r skew hNp ha hδ,
    fun S hS => CriticalFK.F04.Markov.strong_markov_path hs.toIsLevy hi S hS,
    count_clock hc r skew hNp hmp, ?_⟩
  · filter_upwards [signed_compensated hNp hmp hc.le, he] with ω hu he T
    rw [he]
    exact hu T
  · exact fun T u hu => cutoff_convergence_in_probability hc r skew hmax T hu
  · exact fun T δ p hδ hp => poisson_power_sum hc.le r skew hNp T hδ hp

end CriticalFK.P31
