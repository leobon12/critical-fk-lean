import CriticalFK.S11DefsExperiment
import CriticalFK.P223Product
import CriticalFK.P223PoolsMarginal
import IGBlueprint.Lib.CurveBorel
import Mathlib.Probability.Kernel.Representation

/-! P223: a jointly measurable inverse of the charts, and samples of random measures as functions of uniform seeds. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sph_secondCountable

theorem measurable_embed' : Measurable fun p : QuantumChart × ℂ => p.1.embed p.2 := by
  have hc : Measurable fun q : QuantumChart => q.chart := by
    have h : Measurable fun q : QuantumChart => (q.disk, q.chart) := comap_measurable _
    exact h.snd
  have h2 : Measurable (Function.uncurry fun (z : ℂ) (q : QuantumChart) => q.embed z) :=
    measurable_uncurry_of_continuous_of_measurable (fun q => q.continuous_embed) fun z =>
      (continuous_eval_const (F := C(S07.ClosedDisk, Sph)) (S11.closedRetraction z)).measurable.comp hc
  exact h2.comp (measurable_snd.prodMk measurable_fst)

theorem measurable_quantum (s n : ℕ) : Measurable fun b : ComparisonBase => b.quantum s n := by
  have h : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) := comap_measurable _
  exact (measurable_pi_apply n).comp ((measurable_pi_apply s).comp h.snd.snd.snd)

/-- A dense sequence of the closed disk. -/
def dq (k : ℕ) : ℂ := (TopologicalSpace.denseSeq S07.ClosedDisk k : ℂ)

theorem dq_mem (k : ℕ) : dq k ∈ closure IGBlueprint.D := by
  rw [show closure IGBlueprint.D = Metric.closedBall 0 1 from closure_ball _ one_ne_zero]
  exact (TopologicalSpace.denseSeq S07.ClosedDisk k).2

/-- Basic neighbourhoods of the diagonal. -/
def nr (n k : ℕ) (p : QuantumChart × Sph) : Prop :=
  @dist Sph CurveBorel.sphMetric.toDist (p.1.embed (dq k)) p.2 < 1 / ((n : ℝ) + 1)

theorem ex_nr (n : ℕ) (p : QuantumChart × Sph) : ∃ k, nr n k p ∨ ∀ j, ¬ nr n j p := by
  by_cases h : ∃ k, nr n k p
  · exact h.imp fun k => Or.inl
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The jointly measurable inverse. -/
def inv' (p : QuantumChart × Sph) : ℂ := limUnder atTop fun n => dq (Nat.find (ex_nr n p))

theorem measurableSet_nr (n k : ℕ) : MeasurableSet {p | nr n k p} := by
  let _ := CurveBorel.sphMetric
  have h : Measurable fun p : QuantumChart × Sph => p.1.embed (dq k) :=
    measurable_embed'.comp (measurable_fst.prodMk measurable_const)
  exact measurableSet_lt (h.dist measurable_snd) measurable_const

theorem measurableSet_off (n : ℕ) : MeasurableSet {p | ∀ j, ¬ nr n j p} := by
  rw [show {p | ∀ j, ¬ nr n j p} = ⋂ j, {p | nr n j p}ᶜ by ext; simp]
  exact MeasurableSet.iInter fun j => (measurableSet_nr n j).compl

theorem measurable_inv' : Measurable inv' := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  exact (measurable_from_top (f := dq)).comp (measurable_find (ex_nr n) fun k =>
    (measurableSet_nr n k).union (measurableSet_off n))

theorem inv'_embed {q : QuantumChart} (h : InjOn q.embed (closure IGBlueprint.D)) {z : ℂ}
    (hz : z ∈ closure IGBlueprint.D) : inv' (q, q.embed z) = z := by
  let _ := CurveBorel.sphMetric
  have cD : closure IGBlueprint.D = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  refine Tendsto.limUnder_eq ?_
  set x : ℕ → ℂ := fun n => dq (Nat.find (ex_nr n (q, q.embed z))) with hx
  have hd : ∀ n, dist (q.embed (x n)) (q.embed z) < 1 / ((n : ℝ) + 1) := fun n => by
    refine (Nat.find_spec (ex_nr n (q, q.embed z))).resolve_right fun hn => ?_
    have ho : IsOpen {w : S07.ClosedDisk | dist (q.embed w) (q.embed z) < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt ((q.continuous_embed.comp continuous_subtype_val).dist continuous_const) continuous_const
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq S07.ClosedDisk).exists_mem_open ho
      ⟨⟨z, cD.subset hz⟩, by simp only [mem_ofPred_eq, dist_self]; positivity⟩
    exact hn k hk
  have ht : Tendsto (fun n => q.embed (x n)) atTop (𝓝 (q.embed z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine IsCompact.tendsto_nhds_of_unique_mapClusterPt (cD ▸ isCompact_closedBall (0 : ℂ) 1 : IsCompact (closure IGBlueprint.D))
    (Eventually.of_forall fun n => dq_mem _) fun y hy hc => h hy hz ?_
  have h1 : MapClusterPt (q.embed y) atTop (fun n => q.embed (x n)) := hc.continuousAt_comp q.continuous_embed.continuousAt
  have h2 : ClusterPt (q.embed y) (𝓝 (q.embed z)) := ClusterPt.mono h1 ht
  exact eq_of_nhds_neBot h2

/-! ### Sampling -/

variable {X : Type} [MeasurableSpace X]

theorem seed_prob (e : ℂ) (ν : Measure ℂ) : IsProbabilityMeasure (seedLaw e ν) := by
  unfold seedLaw
  split_ifs with h
  · exact ⟨by rw [lengthSampling, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1.ne' h.2.ne]⟩
  · infer_instance

theorem measurable_seedLaw {ν : X → Measure ℂ} (h : Measurable ν) : Measurable fun x => seedLaw 0 (ν x) := by
  have hu : Measurable fun x => ν x univ := (Measure.measurable_coe MeasurableSet.univ).comp h
  unfold seedLaw
  refine Measurable.ite ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const)) ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [lengthSampling, Measure.smul_apply, smul_eq_mul]
  exact hu.inv.mul ((Measure.measurable_coe hs).comp h)

theorem measurable_restrict {σ : X → Measure ℂ} (h : Measurable σ) (hp : ∀ x, IsProbabilityMeasure (σ x)) {A : Set (X × ℂ)}
    (hA : MeasurableSet A) : Measurable fun x => (σ x).restrict (Prod.mk x ⁻¹' A) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let κ : Kernel X ℂ := ⟨σ, h⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ) (hA.inter (measurable_snd hs))
  have e : (fun x => (σ x).restrict (Prod.mk x ⁻¹' A) s) = fun x => κ x (Prod.mk x ⁻¹' (A ∩ Prod.snd ⁻¹' s)) := funext fun x => by
    rw [Measure.restrict_apply hs, inter_comm]; rfl
  rw [e]; exact h1

/-- A random measure is sampled from one uniform seed. -/
theorem exists_sampler {σ : X → Measure ℂ} (h : Measurable σ) (hp : ∀ x, IsProbabilityMeasure (σ x)) :
    ∃ f : X → unitInterval → ℂ, Measurable (Function.uncurry f) ∧ ∀ x, (volume : Measure unitInterval).map (f x) = σ x := by
  let κ : Kernel X ℂ := ⟨σ, h⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  exact Kernel.exists_measurable_map_eq_unitInterval κ

end CriticalFK.P223
