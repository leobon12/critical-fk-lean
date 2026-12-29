import CriticalFK.P558PlanDefs

/-! Independent obligations for the three P558 statements. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal BoundedContinuousFunction
namespace CriticalFK.P558
open I01
attribute [local instance] pathMetric

/-- Telescope the triangle counts
of `callerTrace`, retaining `terminalCaller` (I01DefsFan); bound the removed
trace and exhausted-target survivor by the Section 5 area estimates in
S09.P5_17 / P186Area. This is only the finite parent-versus-all-children
comparison; no interchange of an infinite sum with a limit is asserted. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsPrimaryExtraction p →
    ∀ a, Tendsto (fun j => ∫ ω,
      dist (massCode (finiteArea p j ω a)) (massCode (finiteChildTotal p a j ω)) ∂p.law)
      atTop (𝓝 0)

/-- Use the decreasing
perimeter order of `callerChildren`, the area transfer in S09.P5_17
(P186Area/P186Joint), and I01.L7_2_mesh to discard small-perimeter cells.
Localize total area before using bounded `massCode`; finite first moments
of untruncated inverse-exponential areas must not be assumed. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsPrimaryExtraction p →
    ∀ a ε, 0 < ε → ∃ N, ∀ᶠ j in atTop,
      (∫ ω, dist (massCode (finiteChildTotal p a j ω))
        (massCode (finiteChildPartial p a N j ω)) ∂p.law) ≤ ε

/-- Abstract interchange lemma, about 150--250 lines, independent of maps.
For fixed N use dominated convergence and continuity of finite ENNReal sums.
Then let N tend to infinity using ENNReal.hasSum and bounded massCode.
Triangle inequalities plus the two error assumptions give zero expected
distance; `integral_eq_zero_iff_of_nonneg` and massCode_injective finish. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsFiniteMeasure μ →
    ∀ (A : ℕ → Ω → ℝ≥0∞) (B : ℕ → ℕ → Ω → ℝ≥0∞)
      (a : Ω → ℝ≥0∞) (b : ℕ → Ω → ℝ≥0∞),
    (∀ j, Measurable (A j)) → (∀ j k, Measurable (B j k)) →
    Measurable a → (∀ k, Measurable (b k)) →
    (∀ᵐ ω ∂μ, Tendsto (fun j => A j ω) atTop (𝓝 (a ω)) ∧
      ∀ k, Tendsto (fun j => B j k ω) atTop (𝓝 (b k ω))) →
    Tendsto (fun j => ∫ ω, dist (massCode (A j ω))
      (massCode (∑' k, B j k ω)) ∂μ) atTop (𝓝 0) →
    (∀ ε, 0 < ε → ∃ N, ∀ᶠ j in atTop,
      (∫ ω, dist (massCode (∑' k, B j k ω))
        (massCode (∑ k ∈ Finset.range N, B j k ω)) ∂μ) ≤ ε) →
    ∀ᵐ ω ∂μ, a ω = ∑' k, b k ω

/-- Use I01DefsFan and I01DefsTape. This includes cemetery and failed-cut inputs;
it does not assert measurability in the erased-seed sigma algebra. -/
def Gap4 : Prop :=
  ∀ q k, MeasurableSet {x : PalmSample | freshAt q x ∧ birthKeyAt q x = k}

/-- Induct through
descendCaller in I01DefsFan, retaining the disk before reading freshCaller
sourceIndex. Show that an ancestral trace and sibling size ordering cannot
read the new disk's physical key. Erasing that key then preserves the birth
event, including when decoding k fails; no probability exception is allowed. -/
def Gap5 : Prop :=
  ∀ q k x,
    (freshAt q (eraseKey ((Encodable.decode (α := List ℕ) k).getD []) x) ∧
      birthKeyAt q (eraseKey ((Encodable.decode (α := List ℕ) k).getD []) x) = k) ↔
    (freshAt q x ∧ birthKeyAt q x = k)

/-- Under FiniteFanRealization,
injective dart embeddings identify the same positive disk boundary up to
permutation, so mergeSort in EmbeddedDisk.key agrees. Different fresh cells
of one color have different boundary occurrences; the color prefix handles
opposite colors. Exclude point disks using the positivity in freshAt. -/
def Gap6 : Prop :=
  ∀ P : ℝ, 1 < P → ∀ᵐ x ∂pairLaw P, ∀ i j,
    (sameBirthAt x i j → birthKeyAt i x = birthKeyAt j x) ∧
    (conflictingAt x i j → birthKeyAt i x ≠ birthKeyAt j x)

/-- Expand blockParameter and
scaleParameter in I01DefsBlockReadouts/I01DefsChartCuts. E7_1_matrix and
compiledRow give an affine error bounded by C(1+sum |e|)/P; the sweep
paths agree exactly, including padding. Establish Borel finite readers
before transporting the inequalities through finiteChartJoint.map. -/
def Gap7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c, c.Separable → ∀ bound (b : Fin c.blocks) k, ∃ C : ℝ, 0 ≤ C ∧
      (∀ j, (∫ v, scalarError c b k v ∂finiteChartJoint p F c bound j) ≤
        ∫ z, discrepancyBound c C (p.finite j z.1) (p.scale j) z.2
          ∂finiteChartMeasure p c bound j) ∧
      ∀ j, (∫ v, pathError c b k v ∂finiteChartJoint p F c bound j) = 0

/-- For fixed c and bound,
there are finitely many marked chunks. Transfer the finite run discrepancy
tightness (Sections 5--7; rawDiscrepancy in I01DefsReference) to their counting
measure, then divide by P instead of sqrt P. BoundedChartMarks permits a
finite union bound; use bounded convergence in probability for min 1. -/
def Gap8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c, c.Separable → ∀ bound C, 0 ≤ C →
      Tendsto (fun j => ∫ z, discrepancyBound c C (p.finite j z.1) (p.scale j) z.2
        ∂finiteChartMeasure p c bound j) atTop (𝓝 0)

theorem L7_15_volume_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) :
    I01.L7_15_volume_actual := by
  intro Ω _ p hp
  haveI : IsProbabilityMeasure p.law := hp.2.2.1.1
  have ha : ∀ a, ∀ᵐ ω ∂p.law, (p.limit ω).area a =
      ∑' k, (p.limit ω).area (childAddress a k) := by
    intro a
    apply h3 Ω p.law inferInstance
      (fun j ω => finiteArea p j ω a)
      (fun j k ω => finiteArea p j ω (childAddress a k))
      (fun ω => (p.limit ω).area a)
      (fun k ω => (p.limit ω).area (childAddress a k))
    · exact fun j => measurable_finiteArea p hp j a
    · exact fun j k => measurable_finiteArea p hp j _
    · exact measurable_limitArea p hp a
    · exact fun k => measurable_limitArea p hp _
    · filter_upwards [tendsto_finiteArea p hp] with ω hω
      exact ⟨hω a, fun k => hω _⟩
    · exact h1 Ω p hp a
    · exact h2 Ω p hp a
  filter_upwards [ae_all_iff.2 ha] with ω hω
  intro n
  exact ⟨(hω (addressAt n)).symm, by rw [← hω (addressAt n), tsub_self]⟩

theorem L7_15_birth_keys_actual_plan (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) :
    I01.L7_15_birth_keys_actual := by
  intro P hP
  refine ⟨?_, h6 P hP⟩
  intro q k
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{x | freshAt q x ∧ birthKeyAt q x = k}, h4 q k, ?_⟩
  ext x
  exact h5 q k x

theorem ScaleParameterActual_plan (h7 : Gap7) (h8 : Gap8) :
    I01.ScaleParameterActual := by
  intro Ω _ p F L hp c hc
  refine ⟨measurable_scaleParameter c, (ae_allCharts p c _).2 ?_⟩
  intro bound
  have hw := (hp.2.2.2.2.2 c bound).2.2.2.1
  have hz : ∀ b k, ∀ᵐ v ∂limitChartJoint p L c bound,
      scalarError c b k v = 0 ∧ pathError c b k v = 0 := by
    intro b k
    obtain ⟨C, hC, hs, ht⟩ := h7 Ω p F L hp c hc bound b k
    have hsc := ae_zero_of_weakLimit hw (scalarError c b k)
      (measurable_scalarError c b k)
      (fun _ => clippedDistance_nonneg _ _ _ _ _) <|
      squeeze_zero (fun j => integral_nonneg (fun _ => clippedDistance_nonneg _ _ _ _ _))
        hs (h8 Ω p F L hp c hc bound C hC)
    have hpa := ae_zero_of_weakLimit hw (pathError c b k)
      (measurable_pathError c b k)
      (fun _ => clippedDistance_nonneg _ _ _ _ _) (by simp_rw [ht]; exact tendsto_const_nhds)
    exact hsc.and hpa
  have hm : Measurable (limitJointAt p L c) := by
    exact (hp.1.1.2.2.1.2.1.comp measurable_fst).prodMk
      ((measurable_pi_lambda fun b => hp.2.2.2.1 c b).prodMk (hp.2.2.2.2.1 c))
  have hpre := ae_of_ae_map hm.aemeasurable
    (ae_all_iff.2 fun b => ae_all_iff.2 fun k => hz b k)
  filter_upwards [hpre] with z hz
  intro b
  apply Prod.ext
  · funext k
    have he := (clippedDistance_eq_zero _ _ _ _ _).1 (hz b k).1
    exact he
  · funext k
    have he := (clippedDistance_eq_zero _ _ _ _ _).1 (hz b k).2
    exact he

#print axioms L7_15_volume_actual_plan
#print axioms L7_15_birth_keys_actual_plan
#print axioms ScaleParameterActual_plan
end CriticalFK.P558
