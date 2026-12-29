import CriticalFK.I01TopActual7
import CriticalFK.I01StatementsActualDensity

/-! P561: Theorem 7.17 on the actual charts (pp. 119--125). The payloads are
independent given the scales S (`AxesFactorization`); the entry modes and nuisance
trees are drawn from S alone, independently of the payloads (`U7_4_nuisance_actual`).
So the payloads keep their law when the whole outside data are given. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P561

/-- If U has the kernel K given S, and N has a kernel Q which reads S only, given
(S,U), then U has the kernel K given (S,N). -/
theorem swap_condition {S U N : Type} [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace N] (ρ : Measure S) [SFinite ρ] (K : Kernel S U) [IsMarkovKernel K]
    (Q : Kernel S N) [IsMarkovKernel Q] :
    ((ρ ⊗ₘ K) ⊗ₘ Q.comap Prod.fst measurable_fst).map (fun z => ((z.1.1, z.2), z.1.2)) =
      (ρ ⊗ₘ Q) ⊗ₘ K.comap Prod.fst measurable_fst := by
  have hm : Measurable (fun z : (S × U) × N => ((z.1.1, z.2), z.1.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf1 : Measurable fun z : (S × U) × N => f ((z.1.1, z.2), z.1.2) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hf1,
    Measure.lintegral_compProd hf1.lintegral_kernel_prod_right',
    Measure.lintegral_compProd hf, Measure.lintegral_compProd hf.lintegral_kernel_prod_right']
  refine lintegral_congr fun s => ?_
  simp only [Kernel.comap_apply]
  exact lintegral_lintegral_swap (hf.comp (by fun_prop :
    Measurable fun x : U × N => ((s, x.2), x.1))).aemeasurable

/-- U7.4 factorization, p. 125. -/
theorem U7_4_factorization_actual_of (h1 : CriticalFK.I01.AxesFactorization)
    (h2 : CriticalFK.I01.U7_4_nuisance_actual) :
    CriticalFK.I01.U7_4_factorization_actual := by
  intro Ω _ p F L h R hR c hc n
  have hd := I01.data_of h hR hc n
  obtain ⟨hs, hμ, hlaw⟩ := h1 Ω p F L h R hR c hc n
  obtain ⟨supp, -, Q, hQ, -, hJ⟩ := h2 Ω p F L h c hc n
  have := I01.finite_limitChart (c := c) h n
  have hS : Measurable fun z => (L.cut c z).1 := (h.2.2.2.2.1 c).fst
  have hU : Measurable fun z => fun b => (L.actual c b z).2 :=
    measurable_pi_iff.2 fun b => (h.2.2.2.1 c b).snd
  have hN : Measurable fun z => (I01.outsideOf c (L.cut c z)).2 :=
    ((I01.measurable_outsideOf c).comp (h.2.2.2.2.1 c)).snd
  let μ := I01.limitChartMeasure p c n
  let ρ := (μ.map fun z => ((L.cut c z).1, fun b => (L.actual c b z).2)).fst
  let K := F08.priorKernel (L.reference c) (I01.scaleParameter c) hs
  have hfst : (μ.map fun z => (((L.cut c z).1, fun b => (L.actual c b z).2),
      (I01.outsideOf c (L.cut c z)).2)).fst =
      μ.map fun z => ((L.cut c z).1, fun b => (L.actual c b z).2) := by
    rw [Measure.fst, Measure.map_map measurable_fst ((hS.prodMk hU).prodMk hN)]
    rfl
  have hact : (I01.chartExperiment p L R c n).actual =
      (ρ ⊗ₘ Q) ⊗ₘ K.comap Prod.fst measurable_fst := by
    rw [← swap_condition ρ K Q, ← hlaw, ← hfst, ← hJ,
      Measure.map_map (by fun_prop) ((hS.prodMk hU).prodMk hN)]
    rfl
  have hprior : (I01.chartExperiment p L R c n).prior = K.comap Prod.fst measurable_fst := by
    rw [S13.ChartExperiment.prior, dite_eq_left hd.1]
    rfl
  change (I01.chartExperiment p L R c n).actual = _
  rw [hprior, hact, Measure.fst_compProd]

theorem U7_4_data_actual_of : CriticalFK.I01.U7_4_data_actual := I01.U7_4_data_actual_of

theorem L7_15_reconstruction_actual_of : CriticalFK.I01.L7_15_reconstruction_actual :=
  I01.L7_15_reconstruction_actual_of

theorem L7_15_actual_of : CriticalFK.I01.L7_15_actual := I01.L7_15_actual_of

theorem U7_4_projection_sigma_actual_of : CriticalFK.I01.U7_4_projection_sigma_actual :=
  I01.U7_4_projection_sigma_actual_of

theorem ChartExperimentActual_of : CriticalFK.I01.ChartExperimentActual :=
  I01.ChartExperimentActual_of

theorem T7_17_actual_of (h1 : CriticalFK.I01.AxesFactorization)
    (h2 : CriticalFK.I01.U7_4_nuisance_actual) : CriticalFK.I01.T7_17_actual :=
  I01.T7_17_actual_of (U7_4_factorization_actual_of h1 h2)

theorem E7_2_actual_of (h1 : CriticalFK.I01.AxesFactorization)
    (h2 : CriticalFK.I01.U7_4_nuisance_actual) : CriticalFK.I01.E7_2_actual :=
  I01.E7_2_actual_of (T7_17_actual_of h1 h2)

theorem U7_4_common_versions_actual_of : CriticalFK.I01.U7_4_common_versions_actual :=
  I01.U7_4_common_versions_actual_of

theorem T7_17_common_actual_of (h1 : CriticalFK.I01.AxesFactorization)
    (h2 : CriticalFK.I01.U7_4_nuisance_actual) : CriticalFK.I01.T7_17_common_actual :=
  I01.T7_17_common_actual_of (T7_17_actual_of h1 h2)

end CriticalFK.P561
