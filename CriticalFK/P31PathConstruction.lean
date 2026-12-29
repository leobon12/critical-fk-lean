import CriticalFK.P31SignedLevy
import CriticalFK.P31SignedCompensation
import CriticalFK.P31PathVersion

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma levy_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : MoT.Lev.IsLevy X P)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω) : MoT.Lev.IsLevy Z P where
  meas t := (hX.meas t).congr (h.mono fun _ he => he t)
  zero := by filter_upwards [hX.zero, h] with ω hz he using (he 0).symm.trans hz
  indep n t ht := (hX.indep n t ht).congr fun i =>
    h.mono fun _ he => by rw [he, he]
  stat s t hst :=
    (IdentDistrib.of_ae_eq ((hX.meas t).sub (hX.meas s))
      (h.mono fun _ he => by simp only [Pi.sub_apply, he])).symm.trans
      ((hX.stat s t hst).trans
        (IdentDistrib.of_ae_eq (hX.meas _) (h.mono fun _ he => he _)))
  cadlag := by
    filter_upwards [hX.cadlag, h] with ω hc he
    have hp : MoT.Lev.path X ω = MoT.Lev.path Z ω := funext he
    rwa [hp] at hc

/-- The Poisson compensation construction already gives an actual J1-valued
Lévy process, before the additional stable and quantitative properties. -/
theorem path_construction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} {r : Index} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) (hc : 0 ≤ c) :
    ∃ Y : Ω → Path, Measurable Y ∧
      (∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (N ω)) ∧
      MoT.Lev.IsLevy (fun t ω => eval (Y ω) t) P ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        TendstoUniformlyOn (fun n => compensatedSum c r skew (N ω) (cutoff n))
          (eval (Y ω)) atTop (Iic T)) := by
  obtain ⟨Y, hY, he⟩ := exists_path_version
    (fun t => (measurable_signedLimit c r skew t).comp hm) (signed_cadlag hN hm hc)
  refine ⟨Y, hY, he, levy_congr (signed_levy hN hm hc) ?_, ?_⟩
  · filter_upwards [he] with ω he t using (congrFun he t).symm
  · filter_upwards [he, signed_compensated hN hm hc] with ω he hu
    rw [he]
    exact hu

end CriticalFK.P31
