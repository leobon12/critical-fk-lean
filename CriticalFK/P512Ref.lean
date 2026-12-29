import CriticalFK.P512Two
import CriticalFK.P576Window

/-! P512: the raw reference of two-sided windows in terms of the two halves. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open I01 S08 P574 P576

lemma continuous_flip : Continuous flip := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mpr fun ε hε T => ?_
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp
    (tendsto_id (x := 𝓝 x)) ε hε T] with y ⟨l,h1,h2⟩
  refine ⟨l,h1,fun t ht => ?_⟩
  have := h2 t ht
  rw [flip_apply, flip_apply, dist_neg_neg]
  exact this

/-- Positions and windows as they are stored in the two-sided observation. -/
def store (j : ℕ) (q : Half × Half) : S20.WindowObservation :=
  (fun b => if b then q.1.1 else -q.2.1,
    fun b t a => (if b then q.1.2 else flip q.2.2) (min t (S20.windowDuration j)) a)

/-- Two values as a function of the direction, the second one reflected. -/
def fuse {X : Type*} (σ : X → X) (p : X × X) : Bool → X := fun b => if b then p.1 else σ p.2

lemma measurable_fuse {X : Type*} [MeasurableSpace X] {σ : X → X} (hσ : Measurable σ) :
    Measurable (fuse σ) := measurable_pi_iff.mpr fun b => by
  cases b
  · exact hσ.comp measurable_snd
  · exact measurable_fst

lemma fuse_law {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {σ : X → X}
    (hσ : Measurable σ) (h : μ.map σ = μ) :
    (μ.prod μ).map (fuse σ) = Measure.pi fun _ : Bool => μ := by
  have h1 : (μ.prod μ).map (Prod.map id σ) = μ.prod μ := by
    conv_rhs => rw [← h]
    have : SigmaFinite (μ.map σ) := by rw [h]; infer_instance
    have h2 := Measure.map_prod_map μ μ measurable_id hσ
    rw [Measure.map_id] at h2
    rw [← h2, h]
  have h3 : fuse σ = fuse id ∘ Prod.map id σ := by
    funext p b; cases b <;> rfl
  rw [h3, ← Measure.map_map (measurable_fuse measurable_id) (measurable_id.prodMap hσ), h1,
    ← pi_bool, Measure.map_map (measurable_fuse measurable_id) (by fun_prop)]
  have h4 : fuse id ∘ (fun f : Bool → X => (f true, f false)) = id := by
    funext f b; cases b <;> rfl
  rw [h4, Measure.map_id]

/-- The final readout of the reference. -/
def readout (j : ℕ) (z : (Bool → Plane) × (Bool → VectorPath)) : S20.WindowObservation :=
  (z.1, fun b t a => z.2 b (min t (S20.windowDuration j)) a)

lemma measurable_readout (j : ℕ) : Measurable (readout j) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun b => measurable_pi_iff.mpr fun _ =>
    measurable_pi_iff.mpr fun a => (EuclideanSpace.proj a).continuous.measurable.comp
      ((GMCTilings.CadlagPath.measurable_eval _).comp
        ((measurable_pi_apply b).comp measurable_snd)))

lemma store_sorted (j : ℕ) : store j ∘ sorted =
    readout j ∘ Prod.map (fuse fun x : Plane => -x) (fuse flip) := rfl

/-- The four factors sorted back. -/
def resort (q : Half × Half) : (Plane × Plane) × (VectorPath × VectorPath) :=
  ((q.1.1,q.2.1),(q.1.2,q.2.2))

lemma measurable_store (j : ℕ) : Measurable (store j) := by
  have h : store j = (store j ∘ sorted) ∘ resort := rfl
  rw [h, store_sorted]
  exact ((measurable_readout j).comp ((measurable_fuse measurable_neg).prodMap
    (measurable_fuse measurable_flip))).comp (by unfold resort; fun_prop)

lemma reference_eq (j : ℕ) : S20.rawWindowReference j =
    (((volume : Measure Plane).prod rawVectorLaw).prod
      ((volume : Measure Plane).prod rawVectorLaw)).map (store j) := by
  rw [← sorted_law, Measure.map_map (measurable_store j) continuous_sorted.measurable,
    store_sorted, ← Measure.map_map (measurable_readout j)
      ((measurable_fuse measurable_neg).prodMap (measurable_fuse measurable_flip)),
    ← Measure.map_prod_map _ _ (measurable_fuse measurable_neg) (measurable_fuse measurable_flip),
    fuse_law _ measurable_neg (Measure.map_neg_eq_self _),
    fuse_law _ measurable_flip rawVector_flip]
  rfl

lemma store_cut (j : ℕ) (q : Half × Half) :
    store j ((q.1.1,cut (j+1) q.1.2),(q.2.1,cut (j+1) q.2.2)) = store j q := by
  unfold store
  refine Prod.ext rfl (funext fun b => funext fun t => funext fun a => ?_)
  have h1 : ((min t (S20.windowDuration j) : ℝ≥0) : ℝ) ≤ (j+1 : ℕ) := by
    refine (NNReal.coe_le_coe.mpr (min_le_right _ _)).trans ?_
    unfold S20.windowDuration
    rw [Real.coe_toNNReal']
    exact max_le (winLen_le j) (Nat.cast_nonneg _)
  cases b
  · show flip (cut (j+1) q.2.2) _ a = flip q.2.2 _ a
    rw [flip_apply, flip_apply, cut_eq h1]
  · show cut (j+1) q.1.2 _ a = q.1.2 _ a
    rw [cut_eq h1]

lemma store_null (j : ℕ) {A : Set S20.WindowObservation} (hA : MeasurableSet A)
    (h : S20.rawWindowReference j A = 0) : twoRef (j+1) (store j ⁻¹' A) = 0 := by
  rw [reference_eq, Measure.map_apply (measurable_store j) hA] at h
  have hc : Measurable (cut (j+1) : VectorPath → VectorPath) := (continuous_cut (j+1)).measurable
  have hcc : Measurable (Prod.map id (cut (j+1)) : Half → Half) := measurable_id.prodMap hc
  have h2 : pairRef (j+1) = ((volume : Measure Plane).prod rawVectorLaw).map
      (Prod.map id (cut (j+1))) := by
    unfold pairRef limLaw
    rw [← Measure.map_prod_map _ _ measurable_id hc, Measure.map_id]
  have : SigmaFinite (((volume : Measure Plane).prod rawVectorLaw).map
      (Prod.map id (cut (j+1)) : Half → Half)) := by rw [← h2]; infer_instance
  rw [twoRef, h2, Measure.map_prod_map _ _ hcc hcc,
    Measure.map_apply (hcc.prodMap hcc) (measurable_store j hA)]
  convert h using 2
  ext q
  show store j ((q.1.1,cut (j+1) q.1.2),(q.2.1,cut (j+1) q.2.2)) ∈ A ↔ store j q ∈ A
  rw [store_cut]

end CriticalFK.P512
