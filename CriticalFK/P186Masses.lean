import CriticalFK.P186Arrays
import CriticalFK.P186Area
import CriticalFK.P186Joint
import LQGMetric.Papers.LM.T1_7V11

/-! P186: U5.17a and P5.17 (p.82), without hypotheses. Any weak limit dominates its children;
the children sum and the ancestor have the same law, hence they agree; then every array is
rebuilt from one generation view, whose law is known. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P186
open CriticalFK.S09
attribute [local instance] borelSum

variable {P : Type*} [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]

/-- Domination and the generation laws of a conserving law force conservation. -/
theorem conserves_of_views {ν ξ : Measure (MassArray P)} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] (hν : ∀ᵐ x ∂ν, ConservesChildren x)
    (hξ : ∀ᵐ x ∂ξ, DominatesChildren x)
    (hv : ∀ d, ξ.map (generationView d) = ν.map (generationView d)) :
    ∀ᵐ x ∂ξ, ConservesChildren x := by
  refine ae_all_iff.2 fun a => ?_
  let U : MassArray P → ℝ := fun x => (∑' j : ℕ, (x.2 (a ++ [j]) : ℝ≥0∞)).toReal
  let V : MassArray P → ℝ := fun x => x.2 a
  have hU : Measurable U :=
    (Measurable.tsum fun j => (measurable_mass (a ++ [j])).coe_nnreal_ennreal).ennreal_toReal
  have hV : Measurable V := (measurable_mass a).coe_nnreal_real
  have eU : U = U ∘ generationView (a.length + 1) := by
    funext x; simp [U, generationView]
  have eV : V = V ∘ generationView a.length := by
    funext x; simp [V, generationView]
  have hlaw : ∀ (W : MassArray P → ℝ) (d : ℕ), Measurable W → W = W ∘ generationView d →
      ξ.map W = ν.map W := fun W d hW e => by
    rw [e, ← Measure.map_map hW (continuous_view d).measurable, hv d,
      Measure.map_map hW (continuous_view d).measurable]
  have hUV : ν.map U = ν.map V := Measure.map_congr <| by
    filter_upwards [hν] with x hx
    simp [U, V, hx a]
  have hle : ∀ᵐ x ∂ξ, U x ≤ V x := by
    filter_upwards [hξ] with x hx
    simpa [U, V] using ENNReal.toReal_mono ENNReal.coe_ne_top (hx a)
  have heq := LQGMetric.LM.t17v_ae_eq_of_le_of_map_eq hU hV hle
    ((hlaw U _ hU eU).trans (hUV.trans (hlaw V _ hV eV).symm))
  filter_upwards [heq, hξ] with x h1 h2
  have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top (h2 a)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin ENNReal.coe_ne_top]
  simpa [U, V] using h1

/-- Two conserving laws with equal generation views are equal. -/
theorem eq_of_views {ν ξ : Measure (MassArray P)} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] (hν : ∀ᵐ x ∂ν, ConservesChildren x)
    (hξ : ∀ᵐ x ∂ξ, ConservesChildren x)
    (hv : ∀ d, ξ.map (generationView d) = ν.map (generationView d)) : ξ = ν := by
  have ht : ∀ d, ξ.map (trunc d) = ν.map (trunc d) := fun d => by
    have k : ∀ m : Measure (MassArray P), (∀ᵐ x ∂m, ConservesChildren x) →
        m.map (trunc d) = (m.map (generationView d)).map (rebuild d) := fun m hm => by
      rw [Measure.map_map (measurable_rebuild d) (continuous_view d).measurable]
      exact Measure.map_congr (hm.mono fun x hx => (rebuild_view hx).symm)
    rw [k ξ hξ, k ν hν, hv d]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hlim : ∀ (m : Measure (MassArray P)) [IsProbabilityMeasure m],
      Tendsto (fun d => ∫ x, f x ∂m.map (trunc d)) atTop (𝓝 (∫ x, f x ∂m)) := fun m _ => by
    have e : ∀ d, ∫ x, f x ∂m.map (trunc d) = ∫ x, f (trunc d x) ∂m := fun d =>
      integral_map (measurable_trunc d).aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun d => (f.continuous.measurable.comp (measurable_trunc d)).aestronglyMeasurable)
      (integrable_const _) (fun d => ae_of_all _ fun x => f.norm_coe_le_norm _)
      (ae_of_all _ fun x => (f.continuous.tendsto x).comp (tendsto_trunc x))
  have h1 := hlim ξ
  simp_rw [ht] at h1
  exact tendsto_nhds_unique h1 (hlim ν)

/-- Identification along any filter; used for sequences and for ultrafilters. -/
theorem identify {μ : ℕ → ProbabilityMeasure (MassArray P)} {ν ξ : ProbabilityMeasure (MassArray P)}
    (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure (MassArray P)), DominatesChildren x)
    (hν : ∀ᵐ x ∂(ν : Measure (MassArray P)), ConservesChildren x)
    (hv : ∀ d, Tendsto (fun n => (μ n).map (generationView d)) atTop
      (𝓝 (ν.map (generationView d))))
    {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop) (h : Tendsto μ L (𝓝 ξ)) :
    ξ = ν ∧ ∀ᵐ x ∂(ξ : Measure (MassArray P)), ConservesChildren x := by
  have hdom : ∀ᵐ x ∂(ξ : Measure (MassArray P)), DominatesChildren x := by
    have hF := isClosed_dominates (P := P)
    have h1 := InteractingSLE.Prokhorov.measure_eq_one_of_tendsto_of_isClosed h hF
      (.of_forall fun n => (prob_compl_eq_zero_iff hF.measurableSet).1 (ae_iff.1 (hμ n)))
    exact ae_iff.2 ((prob_compl_eq_zero_iff hF.measurableSet).2 h1)
  have hview : ∀ d, (ξ : Measure (MassArray P)).map (generationView d) =
      (ν : Measure (MassArray P)).map (generationView d) := fun d => by
    have h1 := ((ProbabilityMeasure.continuous_map (continuous_view (P := P) d)).tendsto ξ).comp h
    have h2 := tendsto_nhds_unique h1 ((hv d).mono_left hL)
    simpa using congrArg (fun m : ProbabilityMeasure (MassArray P) => (m : Measure (MassArray P))) h2
  have hc := conserves_of_views hν hdom hview
  have he : (ξ : Measure (MassArray P)) = ν := eq_of_views hν hc hview
  exact ⟨Subtype.ext he, hc⟩

/-- A continuous coordinate which is read from one view has tight laws. -/
theorem tight_coord {μ : ℕ → ProbabilityMeasure (MassArray P)}
    {ν : ProbabilityMeasure (MassArray P)}
    (hv : ∀ d, Tendsto (fun n => (μ n).map (generationView d)) atTop
      (𝓝 (ν.map (generationView d))))
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (g : MassArray P → E) (d : ℕ) (hg : Continuous g) (e : g = g ∘ generationView d) :
    IsTightMeasureSet (range fun n => (μ n : Measure (MassArray P)).map g) := by
  have h1 := tight_of_tendsto
    (((ProbabilityMeasure.continuous_map hg).tendsto _).comp (hv d))
  refine h1.subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨n, ?_⟩
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hg.measurable (continuous_view d).measurable, ← e]

/-- Convergence of all views makes the laws of the whole array tight. -/
theorem tight_of_views {μ : ℕ → ProbabilityMeasure (MassArray P)}
    {ν : ProbabilityMeasure (MassArray P)}
    (hv : ∀ d, Tendsto (fun n => (μ n).map (generationView d)) atTop
      (𝓝 (ν.map (generationView d)))) :
    IsTightMeasureSet (range fun n => (μ n : Measure (MassArray P))) := by
  refine IsTightMeasureSet.prodMk ?_ ?_
  · refine InteractingSLE.Prokhorov.isTightMeasureSet_pi fun a => ?_
    refine (tight_coord hv (fun x => x.1 a) (a.length + 1) (by fun_prop) (by
      funext x; simp [generationView])).subset ?_
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨n, (Measure.map_map (measurable_pi_apply a) measurable_fst).symm⟩
  · refine InteractingSLE.Prokhorov.isTightMeasureSet_pi fun a => ?_
    refine (tight_coord hv (fun x => x.2 a) a.length (by fun_prop) (by
      funext x; simp [generationView])).subset ?_
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨n, (Measure.map_map (measurable_pi_apply a) measurable_snd).symm⟩

theorem U5_17a_of : CriticalFK.S09.U5_17a := by
  intro P _ _ _ _ μ ν hμ hν hdom hcons hview _
  let μ' : ℕ → ProbabilityMeasure (MassArray P) := fun n => ⟨μ n, hμ n⟩
  let ν' : ProbabilityMeasure (MassArray P) := ⟨ν, hν⟩
  have hv : ∀ d, Tendsto (fun n => (μ' n).map (generationView d)) atTop
      (𝓝 (ν'.map (generationView d))) := fun d => by
    refine (finiteWeakly_iff _ _).1 ?_
    exact hview d
  have hmain : Tendsto μ' atTop (𝓝 ν') := by
    have hc : IsCompact (closure (range μ')) := by
      refine isCompact_closure_of_isTightMeasureSet ((tight_of_views hv).subset ?_)
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    refine hc.tendsto_nhds_of_unique_mapClusterPt
      (.of_forall fun n => subset_closure (mem_range_self n)) fun ξ _ hξ => ?_
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hξ
    exact (identify (μ := μ') (ν := ν') hdom hcons hv hU hlim).1
  refine ⟨(finiteWeakly_iff μ' ν').2 hmain, fun ξ hξ => ?_⟩
  have hp := isProbability_of_finiteWeakly hμ hξ
  have h := identify (μ := μ') (ν := ν') (ξ := ⟨ξ, hp⟩) hdom hcons hv le_rfl
    ((finiteWeakly_iff μ' ⟨ξ, hp⟩).1 hξ)
  exact ⟨congrArg Subtype.val h.1, h.2⟩

theorem P5_17_of : CriticalFK.S09.P5_17 :=
  ⟨U5_17a_of, WeakAreaTransfer_of, JointAreaConvergence_of⟩

end CriticalFK.P186
#print axioms CriticalFK.P186.U5_17a_of
#print axioms CriticalFK.P186.P5_17_of
