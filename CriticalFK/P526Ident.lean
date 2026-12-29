import CriticalFK.P526Close
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! P526: convergence in probability of all pairs and of the compact graphs (p. 180). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem allPair_measurable {x : SpatialData Ω} (hx : IsCommonExtraction x) {D : ST2.DGMetric}
    (hm : Measurable (refd x D)) (c : ℝ≥0) (ε : ℝ) (j : ℕ) :
    MeasurableSet {ω | S19.AllPairError (samp x ω j) (refd x D ω) c (b (x.index j)) ε} := by
  simp only [S19.AllPairError, Set.ofPred_forall]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have h1 : Measurable fun ω => S19.primalDistance (samp x ω j) u v :=
    (P508.primalDistance_measurable _ u v).comp (samp_measurable hx j)
  have h2 : Measurable fun ω => (S19.location (samp x ω j) u, S19.location (samp x ω j) v) :=
    ((P508.location_measurable _ u).comp (samp_measurable hx j)).prodMk
      ((P508.location_measurable _ v).comp (samp_measurable hx j))
  have h3 : Measurable fun ω => refd x D ω (S19.location (samp x ω j) u, S19.location (samp x ω j) v) :=
    (ContinuousEval.continuous_eval (F := C(ST1.Sphere × ST1.Sphere, ℝ))).measurable.comp (hm.prodMk h2)
  have h4 : Measurable fun ω => |S19.primalDistance (samp x ω j) u v / b (x.index j) -
      c * refd x D ω (S19.location (samp x ω j) u, S19.location (samp x ω j) v)| :=
    ((h1.div_const _).sub (h3.const_mul _)).abs
  exact measurableSet_le h4 measurable_const

/-- All pairs are close outside events of small probability. -/
theorem allPair_small {x : SpatialData Ω} (hx : IsCommonExtraction x) {D : ST2.DGMetric}
    (hm : Measurable (refd x D)) {c : ℝ≥0} (hmod : I01.U10_10_contradiction)
    (hl : ∀ᵐ ω ∂x.law, LowerAll x D c ω) (hu : ∀ᵐ ω ∂x.law, UpperFree x D c ω) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => x.law {ω | ¬ S19.AllPairError (samp x ω j) (refd x D ω) c (b (x.index j)) ε})
      atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure x.law := hx.1.2.1
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨η', hη', hle⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' + ENNReal.ofReal η' ≤ η := by
    obtain ⟨a, ha, ha'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
    refine ⟨a/2, by have : (0:ℝ) < a := by exact_mod_cast ha
                    linarith, ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]
    exact ha'.le
  obtain ⟨r, hr, hr'⟩ := hmod (ε/4) (by linarith) η' hη'
  let F : ℕ → Set Ω := fun j => {ω | samp x ω j ∈ S19.EndpointFailure b (x.index j) r (ε/4)}
  let G : ℕ → Set Ω := fun j => {ω | S19.AllPairError (samp x ω j) (refd x D ω) c (b (x.index j)) ε}
  have hF : ∀ j, MeasurableSet (F j) := fun j =>
    samp_measurable hx j (P508.endpointFailure_measurable b _ _ _)
  have hG : ∀ j, MeasurableSet (G j) := fun j => allPair_measurable hx hm c ε j
  have h0 := small_of_ae x.law (F := fun j => (G j)ᶜ ∩ (F j)ᶜ)
    (fun j => (hG j).compl.inter (hF j).compl) (by
      filter_upwards [hl, hu] with ω h1 h2
      filter_upwards [allPair_of h1 h2 hr hε] with j hj hbad
      exact hbad.1 (hj hbad.2))
  filter_upwards [(index_tendsto hx).eventually hr',
    (ENNReal.tendsto_nhds_zero.mp h0) (ENNReal.ofReal η') (ENNReal.ofReal_pos.mpr hη')] with j h1 h2
  have h3 : x.law (F j) ≤ ENNReal.ofReal η' := by
    refine le_of_eq_of_le (law_preimage hx j (P508.endpointFailure_measurable b _ _ _)) h1
  refine le_trans ((measure_mono ?_).trans (measure_union_le (F j) ((G j)ᶜ ∩ (F j)ᶜ)))
    ((add_le_add h3 h2).trans hle)
  intro ω hω
  by_cases h : ω ∈ F j
  · exact Or.inl h
  · exact Or.inr ⟨hω, h⟩

theorem dense_small {x : SpatialData Ω} (hx : IsCommonExtraction x)
    (hf : ∀ᵐ ω ∂x.law, FlagFine x ω) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => x.law {ω | ¬ S19.VertexDense (samp x ω j) ε}) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure x.law := hx.1.2.1
  obtain ⟨T, _, hT, hcov⟩ := (isCompact_univ (X := ST1.Sphere)).finite_cover_balls
    (e := ε/2) (by linarith)
  have hTc : Countable T := hT.countable
  let N : ℕ → Set Ω := fun j => ⋃ z ∈ T, ⋂ u, {ω | ε/2 ≤ dist z (S19.location (samp x ω j) u)}
  have hN : ∀ j, MeasurableSet (N j) := fun j => by
    refine MeasurableSet.biUnion hT.countable fun z _ => MeasurableSet.iInter fun u => ?_
    exact measurableSet_le measurable_const (measurable_const.dist
      ((P508.location_measurable _ u).comp (samp_measurable hx j)))
  have h0 := small_of_ae x.law hN (by
    filter_upwards [hf] with ω hω
    filter_upwards [hω.dense (ε := ε/2) (by linarith)] with j hj hbad
    simp only [N, mem_iUnion, mem_iInter] at hbad
    obtain ⟨z, _, hz⟩ := hbad
    obtain ⟨u, hu⟩ := hj z
    exact absurd hu (not_lt.mpr (hz u)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun j => measure_mono ?_
  intro ω hω
  have hω' : ¬ ∀ z, ∃ u, dist z (S19.location (samp x ω j) u) < ε := hω
  push Not at hω'
  obtain ⟨z, hz⟩ := hω'
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp (hcov (mem_univ z))
  refine mem_iUnion₂.mpr ⟨t, ht, mem_iInter.mpr fun u => ?_⟩
  have h1 := hz u
  have h2 := dist_triangle z t (S19.location (samp x ω j) u)
  have h3 : dist z t < ε/2 := hzt
  change ε/2 ≤ dist t _
  linarith

/-- The limit metric has a deterministic modulus outside a small event. -/
theorem modulus_small {x : SpatialData Ω} (hx : IsCommonExtraction x) {D : ST2.DGMetric}
    (hm : Measurable (refd x D)) (c : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => x.law {ω | ¬ ∀ p q : ST1.Sphere × ST1.Sphere, dist p q ≤ 1 / ((m:ℝ)+1) →
      |(c:ℝ) * refd x D ω p - c * refd x D ω q| ≤ ε}) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure x.law := hx.1.2.1
  refine small_of_ae x.law (fun m => ?_) (Eventually.of_forall fun ω => ?_)
  · have hcl : IsClosed {d : ST2.SphereDistance | ∀ p q : ST1.Sphere × ST1.Sphere,
        dist p q ≤ 1 / ((m:ℝ)+1) → |(c:ℝ) * d p - c * d q| ≤ ε} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ => ?_
      refine isClosed_le ?_ continuous_const
      exact ((continuous_const.mul (continuous_eval_const p)).sub
        (continuous_const.mul (continuous_eval_const q))).abs
    exact (hm hcl.measurableSet).compl
  · have huc : UniformContinuous fun p => (c:ℝ) * refd x D ω p :=
      CompactSpace.uniformContinuous_of_continuous (by fun_prop)
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with m hm' hbad
    exact hbad fun p q hpq => (Real.dist_eq _ _ ▸ h (hpq.trans_lt hm')).le

theorem U10_10_identification_core (hP : P8_5) (hC : CompanionIdentification)
    (hD0 : ∀ ξ D, ST2.IsCriticalDG ξ D →
      ST2.CompletedMetricRealization ST2.Pcrit D (ST2.criticalMetric D))
    (hmod : I01.U10_10_contradiction) (hW : LowerAE) (hU : UpperAE) :
    I01.U10_10_identification := by
  intro Ω _ x hx ξ D hD c hc hloc
  have hprob : IsProbabilityMeasure x.law := hx.1.2.1
  have hCx := hC Ω x hx ξ D hD c
  have hm : Measurable (refd x D) := hCx.1.2.2.2
  have hA := fun ε (hε : 0 < ε) => allPair_small hx hm hmod (hW Ω x hx ξ D hD c hc hloc)
    (hU Ω x hx ξ D hD c hc hloc) (ε := ε) hε
  have hV := fun ε (hε : 0 < ε) => dense_small hx (flagFine_ae hP x hx) (ε := ε) hε
  refine ⟨fun ε hε => ?_, hCx.2, fun ε hε => ?_⟩
  · have h := (hA ε hε).add (hV ε hε)
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun j => measure_union_le _ _
  · rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by simp)
    have h1 := ENNReal.tendsto_nhds_zero.mp (modulus_small hx hm c (ε := ε/4) (by linarith)) _ hη3
    have h2 : ∀ᶠ m : ℕ in atTop, 1 / ((m:ℝ)+1) ≤ ε/8 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (by linarith)
    obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (hA (ε/4) (by linarith)) _ hη3,
      ENNReal.tendsto_nhds_zero.mp (hV (1 / ((m:ℝ)+1)) (by positivity)) _ hη3] with j h3 h4
    have hd := isDist_ae x hx D (hD0 ξ D hD)
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hm1 h3)) h4) |>.trans (ENNReal.add_thirds η).le)
    filter_upwards [hd] with ω hω hbad
    by_contra hgood
    simp only [mem_union, not_or] at hgood
    exact hbad (graphClose_of (samp x ω j) hω (b_pos _) hm2 hε (not_not.mp hgood.1.2)
      (not_not.mp hgood.2) (not_not.mp hgood.1.1))

end CriticalFK.P526
