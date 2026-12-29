import CriticalFK.S09StatementsMass
import InteractingSLE.Foundations.Measure.Tightness

/-! P186: path/mass arrays. Topology and sigma algebra of the array space,
tightness from the views, and recovery of upper masses from one generation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P186
open CriticalFK.S09

/-! ### The coproduct and the array space -/

/-- The usual sigma algebra of a coproduct is the Borel sigma algebra. -/
theorem borelSum {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] : BorelSpace (A ⊕ B) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    let _ : MeasurableSpace (A ⊕ B) := borel _
    have : BorelSpace (A ⊕ B) := ⟨rfl⟩
    have h1 : MeasurableSet (Sum.inl ⁻¹' s : Set A) := (measurableSet_sum_iff.1 hs).1
    have h2 : MeasurableSet (Sum.inr ⁻¹' s : Set B) := (measurableSet_sum_iff.1 hs).2
    have e : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext x; rcases x with x | x <;> simp
    rw [e]
    exact (IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image' h1).union
      (IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image' h2)
  · refine MeasurableSpace.generateFrom_le fun s hs => measurableSet_sum_iff.2 ?_
    exact ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩

attribute [local instance] borelSum

variable {P : Type*}

section Top
variable [TopologicalSpace P]

theorem continuous_view (d : ℕ) : Continuous (generationView (P := P) d) := by
  refine Continuous.prodMk (continuous_pi fun a => ?_) (continuous_pi fun a => ?_)
  · by_cases h : a.length < d
    · simp only [h, ite_true]
      exact (continuous_apply a).comp continuous_fst
    · simp [h, continuous_const]
  · by_cases h : a.length = d
    · simp only [h, ite_true]
      exact (continuous_apply a).comp continuous_snd
    · simp [h, continuous_const]

theorem isClosed_dominates : IsClosed {x : MassArray P | DominatesChildren x} := by
  have e : {x : MassArray P | DominatesChildren x} =
      ⋂ a : List ℕ, ⋂ s : Finset ℕ, {x | ∑ j ∈ s, x.2 (a ++ [j]) ≤ x.2 a} := by
    ext x
    simp only [DominatesChildren, ENNReal.tsum_eq_iSup_sum, iSup_le_iff, mem_ofPred_eq, mem_iInter]
    exact forall_congr' fun a => forall_congr' fun s => by norm_cast
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun s => isClosed_le ?_ ?_
  · exact continuous_finsetSum s fun j _ => (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_snd

end Top

/-! ### Upper masses are sums over one deeper generation -/

/-- Sum of the masses `k` generations below a node. -/
def deepSum (m : List ℕ → ℝ≥0) : ℕ → List ℕ → ℝ≥0∞
  | 0, a => m a
  | k + 1, a => ∑' j : ℕ, deepSum m k (a ++ [j])

/-- The first `d` generations of paths and the first `d + 1` generations of masses. -/
def trunc (d : ℕ) (x : MassArray P) : MassArray P :=
  (fun a => if a.length < d then x.1 a else Sum.inl (),
   fun a => if a.length ≤ d then x.2 a else 0)

/-- Rebuild the truncated array from a single generation view. -/
def rebuild (d : ℕ) (x : MassArray P) : MassArray P :=
  (x.1, fun a => if a.length ≤ d then (deepSum x.2 (d - a.length) a).toNNReal else 0)

theorem deepSum_view {d : ℕ} {x : MassArray P} (hx : ConservesChildren x) :
    ∀ (k : ℕ) (a : List ℕ), a.length + k = d → deepSum (generationView d x).2 k a = x.2 a := by
  intro k
  induction k with
  | zero => intro a ha; simp only [add_zero] at ha; simp [deepSum, generationView, ha]
  | succ k ih =>
    intro a ha
    rw [← hx a]
    exact tsum_congr fun j => ih (a ++ [j]) (by simp; omega)

theorem rebuild_view {d : ℕ} {x : MassArray P} (hx : ConservesChildren x) :
    rebuild d (generationView d x) = trunc d x := by
  refine Prod.ext rfl (funext fun a => ?_)
  by_cases h : a.length ≤ d
  · simp only [rebuild, trunc, h, ite_true]
    rw [deepSum_view hx _ _ (by omega), ENNReal.toNNReal_coe]
  · simp [rebuild, trunc, h]

theorem tendsto_trunc [TopologicalSpace P] (x : MassArray P) : Tendsto (fun d => trunc d x) atTop (𝓝 x) := by
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun a => ?_) (tendsto_pi_nhds.2 fun a => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop a.length] with d hd
    simp [hd]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop a.length] with d hd
    simp [hd]

variable [MeasurableSpace P]

theorem measurable_mass (a : List ℕ) : Measurable fun x : MassArray P => x.2 a :=
  (measurable_pi_apply a).comp measurable_snd

theorem measurable_deepSum (k : ℕ) (a : List ℕ) :
    Measurable fun x : MassArray P => deepSum x.2 k a := by
  induction k generalizing a with
  | zero => exact (measurable_mass a).coe_nnreal_ennreal
  | succ k ih => exact Measurable.tsum fun j => ih (a ++ [j])

theorem measurable_rebuild (d : ℕ) : Measurable (rebuild (P := P) d) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun a => ?_)
  by_cases h : a.length ≤ d
  · simpa [h] using (measurable_deepSum (d - a.length) a).ennreal_toNNReal
  · simp [h]

theorem measurable_trunc (d : ℕ) : Measurable (trunc (P := P) d) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun a => ?_) (measurable_pi_iff.2 fun a => ?_)
  · by_cases h : a.length < d
    · simp only [h, ite_true]
      exact (measurable_pi_apply a).comp measurable_fst
    · simp [h]
  · by_cases h : a.length ≤ d
    · simp only [h, ite_true]
      exact measurable_mass a
    · simp [h]

/-! ### Weak convergence of probability laws and tightness -/

theorem finiteWeakly_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E) :
    FiniteWeakly (fun n => (μ n : Measure E)) ν ↔ Tendsto μ atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun h f => h.2.2 f f.continuous f.isBounded_range, fun h =>
    ⟨fun _ => inferInstance, inferInstance, fun f hf hb => ?_⟩⟩
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  exact h (BoundedContinuousFunction.ofNormedAddCommGroup f hf M fun x => hM _ (mem_range_self x))

theorem isProbability_of_finiteWeakly {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (h : FiniteWeakly μ ν) : IsProbabilityMeasure ν := by
  have := h.2.1
  have h1 := h.2.2 (fun _ => 1) continuous_const
    ((Bornology.isBounded_singleton (x := (1 : ℝ))).subset (by rintro _ ⟨_, rfl⟩; rfl))
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  exact ⟨by rw [← ENNReal.toReal_eq_one_iff]; exact h2⟩

/-- A weakly convergent sequence of laws on a Polish space is tight. -/
theorem tight_of_tendsto {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet (range fun n => (μ n : Measure E)) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hc : IsCompact (closure (range μ)) :=
    h.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  refine (isTightMeasureSet_of_isCompact_closure hc).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨μ n, mem_range_self n, rfl⟩

end CriticalFK.P186
