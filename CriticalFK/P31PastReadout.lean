import CriticalFK.P31PoissonFiltration

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma transportAtoms_time_restrict (r : ℝ) (skew : Bool) (ν : Measure JumpSpace)
    {I : Set ℝ≥0} (hI : MeasurableSet I) :
    transportAtoms r skew (ν.restrict (I ×ˢ univ)) =
      (transportAtoms r skew ν).restrict (I ×ˢ univ) := by
  unfold transportAtoms
  rw [Measure.restrict_map
    (show Measurable fun z : JumpSpace => (z.1, transportSize r skew z.2) from
      measurable_fst.prodMk ((measurable_transportSize r skew).comp measurable_snd))
    (hI.prod .univ)]
  rfl

lemma halfLimit_pastAtoms (μ : Measure ℝ) (ν : Measure JumpSpace) (t : ℝ≥0) :
    halfLimit μ (pastAtoms t ν) t = halfLimit μ ν t := by
  unfold halfLimit
  congr 1
  funext n
  unfold halfTruncation pastAtoms
  rw [Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Ioi),
    prod_inter_prod, inter_self, inter_univ]

lemma signedLimit_pastAtoms (c r : ℝ) (skew : Bool) (ν : Measure JumpSpace) (t : ℝ≥0) :
    signedLimit c r skew (pastAtoms t ν) t = signedLimit c r skew ν t := by
  unfold signedLimit pastAtoms
  rw [positiveAtoms_time_restrict _ measurableSet_Iic,
    negativeAtoms_time_restrict _ measurableSet_Iic]
  rw [show (positiveAtoms ν).restrict (Iic t ×ˢ univ) = pastAtoms t (positiveAtoms ν) from rfl,
    show (negativeAtoms ν).restrict (Iic t ×ˢ univ) = pastAtoms t (negativeAtoms ν) from rfl,
    halfLimit_pastAtoms, halfLimit_pastAtoms]

lemma signedWindow_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t →
      signedWindow c r skew (t - s) ((N ω).restrict (Ioc s t ×ˢ univ)) =
        signedLimit c r skew (N ω) t - signedLimit c r skew (N ω) s := by
  filter_upwards [signed_good hN hm hc] with ω hg s t hst
  unfold signedWindow signedLimit
  rw [positiveAtoms_time_restrict _ measurableSet_Ioc,
    negativeAtoms_time_restrict _ measurableSet_Ioc,
    halfWindow_eq _ hg.1.1 hg.2.2.1 hst,
    halfWindow_eq _ hg.2.1.1 hg.2.2.2 hst, NNReal.coe_sub hst]
  ring

theorem transported_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P) (hm : Measurable N)
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = signedLimit c r skew (transportAtoms r skew (N ω)) t) :
    MoT.Lev.IsIncrFilt (poissonFiltration N P) X P where
  adapted t := by
    apply poissonFiltration_readout (hX t) t
      ((measurable_signedLimit c r skew t).comp (measurable_transportAtoms r skew))
    filter_upwards [he] with ω he
    dsimp only [Function.comp_def, pastAtoms]
    rw [he, transportAtoms_time_restrict _ _ _ measurableSet_Iic]
    exact (signedLimit_pastAtoms c r skew _ t).symm
  indep t := by
    let F : Measure JumpSpace → ℝ≥0 → ℝ := fun ν u =>
      signedWindow c r skew u ((transportAtoms r skew ν).restrict (Ioc t (t + u) ×ˢ univ))
    apply poissonFiltration_indep hN hm t (F := F)
      (measurable_pi_iff.mpr fun u => (measurable_signedWindow c r skew u).comp
        ((measurable_restrict_measure (measurableSet_Ioc.prod .univ)).comp
          (measurable_transportAtoms r skew)))
    filter_upwards [he, signedWindow_increment hc r skew (transport_poisson hc r skew hN)
      ((measurable_transportAtoms r skew).comp hm)] with ω he hi
    funext u
    dsimp only [F, futureAtoms]
    rw [transportAtoms_time_restrict _ _ _ measurableSet_Ioi,
      Measure.restrict_restrict (measurableSet_Ioc.prod .univ),
      inter_eq_left.mpr (prod_mono Ioc_subset_Ioi_self subset_rfl)]
    simpa only [add_tsub_cancel_left, he] using hi t (t + u) le_self_add
  null _ hA h0 := poissonFiltration_null N P hA h0

end CriticalFK.P31
