import CriticalFK.P887Twins
import CriticalFK.P887Parameter
import CriticalFK.I01TopActual7

/-! P887. On a free surface the kernels of (7.2) are the posterior kernels of the reference laws under the common
projector. Two reference laws which differ by a density in the parameter (7.21) have the same posterior kernel, so the
kernels of two surfaces are one kernel in converted units. Paper pp. 125, 128. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

/-- A payload with kernel κ given S, and a reading T = g(S,U): given (S,T) the payload has the posterior kernel. -/
theorem posterior_rule {Z A V G : Type} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace V]
    [MeasurableSpace G] [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace G] {μ : Measure Z}
    [IsFiniteMeasure μ] {S : Z → A} {U : Z → V} {T : Z → G} (hS : Measurable S) (hU : Measurable U)
    (hT : Measurable T) (κ : Kernel A V) [IsMarkovKernel κ] (hlaw : μ.map (fun z => (S z,U z)) = μ.map S ⊗ₘ κ)
    (g : A × V → G) (hg : Measurable g) (hgT : ∀ᵐ z ∂μ, g (S z,U z) = T z) :
    μ.map (fun z => ((S z,T z),U z)) = μ.map (fun z => (S z,T z)) ⊗ₘ F08.posterior κ g hg := by
  have h := F08.reveal_disintegration (μ.map S) κ g hg (F08.posterior κ g hg)
    (F08.parametric_disintegration κ g hg)
  rw [← hlaw] at h
  unfold F08.reveal at h
  have hr : Measurable fun z : A × V => ((z.1, g z), z.2) := (measurable_fst.prodMk hg).prodMk measurable_snd
  rw [Measure.map_map hr (hS.prodMk hU)] at h
  have e : μ.map ((fun z : A × V => ((z.1, g z), z.2)) ∘ fun z => (S z,U z)) =
      μ.map fun z => ((S z,T z),U z) := by
    refine Measure.map_congr ?_
    filter_upwards [hgT] with z hz
    simp only [Function.comp_apply, hz]
  rw [e] at h
  have e2 : (μ.map fun z => ((S z,T z),U z)).fst = μ.map fun z => (S z,T z) := by
    rw [Measure.fst, Measure.map_map measurable_fst ((hS.prodMk hT).prodMk hU)]
    rfl
  rw [e2] at h
  exact h

abbrev ParamMode := BlockParameter × (ℕ → EntryMode)

def paramMode (c : FiniteChartCode) (b : Fin c.blocks) (s : ChartCut c) : ParamMode :=
  (scaleParameter c b s.1,fun i => normalMode (s.2.1 (some b) i))

theorem paramMode_measurable (c : FiniteChartCode) (b : Fin c.blocks) : Measurable (paramMode c b) :=
  (P599.entryData_measurable c b).fst.prodMk (P599.entryData_measurable c b).snd.fst

/-- Theorem 7.17 before the continuations are revealed, for one block. -/
theorem block_free (hR : L7_15_readers) (hfac : U7_4_factorization_actual) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (hp : IsBlockExtraction p F L)
    {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) (bound : ℕ)
    [IsFiniteMeasure (L.reference c b)] :
    (limitChartMeasure p c bound).map (fun z => (paramMode c b (L.cut c z),(L.actual c b z).2)) =
      (limitChartMeasure p c bound).map (fun z => paramMode c b (L.cut c z)) ⊗ₘ
        (L.reference c b).condKernel.comap Prod.fst measurable_fst := by
  obtain ⟨R, hR⟩ := hR Ω p F L hp
  have hd := data_of hp hR hc bound
  have hf := hfac Ω p F L hp R hR c hc bound
  have hfin : IsFiniteMeasure (limitChartMeasure p c bound) := (hp.2.2.2.2.2 c bound).2.1
  let D := chartExperiment p L R c bound
  have hcut := hp.2.2.2.2.1 c
  have hO : Measurable fun z => outsideOf c (L.cut c z) := (measurable_outsideOf c).comp hcut
  have hU : Measurable fun z => fun b => (L.actual c b z).2 := measurable_pi_iff.2 fun b => (hp.2.2.2.1 c b).snd
  have hsp : Measurable (scaleParameter c b) := (hR c hc).1 b
  -- what is read from the outside data
  let a : OutsideData → ParamMode := fun X => (scaleParameter c b X.1,fun i => normalMode (X.2.1 b i))
  have ha : Measurable a := (hsp.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i =>
    P599.normalMode_measurable.comp (by fun_prop))
  have hread : ∀ s : ChartCut c, a (outsideOf c s) = paramMode c b s := by
    intro s
    simp only [a, paramMode, outsideOf, b.isLt, dite_true, Fin.eta]
  let ρ := D.actual.fst
  have hact : D.actual = (limitChartMeasure p c bound).map
      (fun z => (outsideOf c (L.cut c z), fun b => (L.actual c b z).2)) := rfl
  have hρ : ρ = (limitChartMeasure p c bound).map fun z => outsideOf c (L.cut c z) := by
    change D.actual.fst = _
    rw [hact, Measure.fst, Measure.map_map measurable_fst (hO.prodMk hU)]
    rfl
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hfr : ∀ b, IsFiniteMeasure (L.reference c b) := hd.1.1
  have hprior : D.prior = F08.priorKernel (L.reference c) D.parameter hd.1.2.1 := by
    rw [S13.ChartExperiment.prior, dite_eq_left hd.1]
    rfl
  have : IsMarkovKernel D.prior := by rw [hprior]; infer_instance
  have he : Measurable fun u : Fin c.blocks → BlockPayload => u b := measurable_pi_apply b
  have h1 : D.actual.map (Prod.map id fun u : Fin c.blocks → BlockPayload => u b) =
      ρ ⊗ₘ D.prior.map fun u => u b := by
    rw [Measure.compProd_map he]
    exact congrArg _ hf
  have : IsMarkovKernel (D.prior.map fun u => u b) := Kernel.IsMarkovKernel.map _ he
  have h2 := F08.map_condition ρ (D.prior.map fun u => u b) a ha
    ((L.reference c b).condKernel.comap Prod.fst measurable_fst) (ae_of_all _ fun X => by
      rw [Kernel.map_apply _ he, hprior, Kernel.comap_apply]
      exact (measurePreserving_eval (fun b => (L.reference c b).condKernel (scaleParameter c b X.1)) b).map_eq)
  have hza : Measurable fun z : OutsideData × BlockPayload => (a z.1,z.2) :=
    (ha.comp measurable_fst).prodMk measurable_snd
  rw [← h1, hact, Measure.map_map (measurable_id.prodMap he) (hO.prodMk hU), Measure.map_map hza
      ((measurable_id.prodMap he).comp (hO.prodMk hU)), hρ, Measure.map_map ha hO] at h2
  have e1 : ((fun z : OutsideData × BlockPayload => (a z.1,z.2)) ∘
      (Prod.map id fun u : Fin c.blocks → BlockPayload => u b) ∘ fun z =>
        (outsideOf c (L.cut c z), fun b => (L.actual c b z).2)) =
      fun z => (paramMode c b (L.cut c z),(L.actual c b z).2) := by
    funext z; exact Prod.ext (hread _) rfl
  have e2 : (a ∘ fun z => outsideOf c (L.cut c z)) = fun z => paramMode c b (L.cut c z) := by
    funext z; exact hread _
  rw [e1, e2] at h2
  exact h2

/-- Reference laws which differ by a density in the parameter and a change of units have, in one unit, the same
conditional kernel at almost every parameter of the second one. -/
theorem reference_kernel {ρ ν : Measure (BlockParameter × BlockPayload)} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r)
    (h : S13.L7_21_reference ρ ν (P597.parameterEquiv r hr) (P597.payloadEquiv r hr)) :
    ∀ᵐ s ∂ν.fst.map (convertParameter r⁻¹),
      (ν.condKernel (convertParameter r s)).map (convertPayload r⁻¹) = ρ.condKernel s := by
  obtain ⟨_, _, w, hw, -, h0, hfin, he⟩ := h
  let e := P597.parameterEquiv r hr
  let f := P597.payloadEquiv r hr
  have : IsFiniteMeasure ρ.fst := inferInstance
  have ht : IsProbabilityMeasure (F08.tilt ρ.fst w) := F08.tilt_probability _ _ h0 hfin
  have h1 : F08.tilt ρ (fun z => w z.1) = F08.tilt ρ.fst w ⊗ₘ ρ.condKernel := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    exact F08.tilt_compProd ρ.fst ρ.condKernel w hw hfin
  have hef : Measurable fun z : BlockParameter × BlockPayload => (e z.1,f z.2) := by fun_prop
  have hef' : Measurable fun z : BlockParameter × BlockPayload => (e.symm z.1,f.symm z.2) := by fun_prop
  have h2 : ν.map (fun z => (e.symm z.1,f.symm z.2)) = F08.tilt ρ.fst w ⊗ₘ ρ.condKernel := by
    rw [he, Measure.map_map hef' hef, h1]
    have : ((fun z : BlockParameter × BlockPayload => (e.symm z.1,f.symm z.2)) ∘ fun z => (e z.1,f z.2)) = id := by
      funext z; simp [e, f]
    rw [this, Measure.map_id]
  have h3 := P314.transport_compProd ν.fst ν.condKernel e.symm f.symm
  rw [ν.disintegrate ν.condKernel, h2] at h3
  let K : Kernel BlockParameter BlockPayload := (ν.condKernel.comap e.symm.symm e.symm.symm.measurable).map f.symm
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ f.symm.measurable
  have : IsFiniteMeasure (ν.fst.map e.symm) := inferInstance
  have h4 : F08.tilt ρ.fst w = ν.fst.map e.symm := by
    have := congrArg Measure.fst h3
    rwa [Measure.fst_compProd, Measure.fst_compProd] at this
  rw [h4] at h3
  have h5 : ∀ᵐ s ∂ν.fst.map e.symm, ρ.condKernel s = K s := Kernel.ae_eq_of_compProd_eq h3
  change ∀ᵐ s ∂ν.fst.map e.symm, _
  filter_upwards [h5] with s hs
  rw [hs, Kernel.map_apply _ f.symm.measurable, Kernel.comap_apply]
  rfl

end CriticalFK.P887
