import CriticalFK.S08DefsChain
import CriticalFK.P13Counting
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import IGBlueprint.Lib.N29_8PlaneMeasRel

/-! P170: the two sides of a loop are Borel in the loop and the point, and the counting
kernel of a collection is s-finite. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P170
open S08 ST3

instance sphere_locPath : LocallyPathConnectedSpace ST3.Sphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact e.symm.isOpenEmbedding.isQuotientMap_of_surjective e.symm.surjective |>.locallyPathConnectedSpace

theorem trace_isCompact (η : Loop) : IsCompact η.trace :=
  isCompact_range (Quot.out η : ParametrizedLoop).continuous

theorem trace_isClosed (η : Loop) : IsClosed η.trace := (trace_isCompact η).isClosed

theorem trace_nonempty (η : Loop) : η.trace.Nonempty := range_nonempty _

/-- Loops which miss a compact set form an open set. -/
theorem isOpen_miss {K : Set ST3.Sphere} (hK : IsCompact K) :
    IsOpen {η : Loop | Disjoint η.trace K} := by
  have hq : IsOpen (loopOf ⁻¹' {η : Loop | Disjoint η.trace K}) := by
    have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := LoopCircle) (Y := ST3.Sphere)
      isCompact_univ hK.isClosed.isOpen_compl
    convert h using 1
    ext f
    simp only [mem_preimage, mem_ofPred_eq, trace_loopOf, MapsTo, mem_univ, forall_const,
      Set.disjoint_left, mem_range, forall_exists_index, forall_apply_eq_imp_iff, mem_compl_iff]
  rw [Metric.isOpen_iff]
  intro η hη
  have hη' : (Quot.out η : ParametrizedLoop) ∈ loopOf ⁻¹' {η : Loop | Disjoint η.trace K} := by
    change Disjoint (loopOf (Quot.out η)).trace K
    rwa [show loopOf (Quot.out η) = η from Quot.out_eq η]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hq _ hη'
  refine ⟨ε, hε, fun ζ hζ => ?_⟩
  have hd : rawLoopDist (Quot.out η) (Quot.out ζ) < ε := by
    rw [Metric.mem_ball, dist_comm] at hζ
    exact hζ
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := exists_lt_of_csInf_lt (range_nonempty _) hd
  have hm := hb (show (Quot.out ζ : ParametrizedLoop).comp ⟨h, h.continuous⟩ ∈ Metric.ball _ ε by
    rwa [Metric.mem_ball, dist_comm])
  change Disjoint (loopOf _).trace K at hm
  rw [trace_loopOf] at hm
  have he : range ((Quot.out ζ : ParametrizedLoop).comp ⟨h, h.continuous⟩) = ζ.trace := by
    change range ((Quot.out ζ : ParametrizedLoop) ∘ h) = _
    rw [h.surjective.range_comp]
    rfl
  rwa [he] at hm

theorem measurableSet_trace : MeasurableSet {x : Loop × ST3.Sphere | x.2 ∈ x.1.trace} := by
  have h : IsOpen {x : Loop × ST3.Sphere | x.2 ∉ x.1.trace} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨η, z⟩ hz
    have hc : η.traceᶜ ∈ 𝓝 z := (trace_isClosed η).isOpen_compl.mem_nhds hz
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds hc
    have hm : Disjoint η.trace K := (Set.disjoint_compl_right_iff_subset.2 subset_rfl).mono_right hKs
    filter_upwards [prod_mem_nhds ((isOpen_miss hKc).mem_nhds hm) hK] with x hx hxt
    exact Set.disjoint_left.1 hx.1 hxt hx.2
  have := h.measurableSet.compl
  convert this using 1
  ext x
  simp

/-- The outer side of a loop is open jointly in the loop and the point. -/
theorem isOpen_outer : IsOpen {x : Loop × ST3.Sphere |
    x.2 ∈ connectedComponentIn x.1.traceᶜ (OnePoint.infty : ST3.Sphere)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨η, z⟩ hz
  have hz : z ∈ connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere) := hz
  have hoc := (trace_isClosed η).isOpen_compl
  have hinf : (OnePoint.infty : ST3.Sphere) ∈ η.traceᶜ := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  have hC : IsOpen (connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)) :=
    hoc.connectedComponentIn
  have hpc : IsPathConnected (connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)) :=
    hC.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hinf)
  obtain ⟨p, hp⟩ := hpc.joinedIn _ (mem_connectedComponentIn hinf) z hz
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (hC.mem_nhds hz)
  obtain ⟨V, hVK, hVo, hzV, hVc⟩ := (locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance z K hK)
  have hR : IsCompact (range p) := isCompact_range p.continuous
  have hRs : range p ⊆ η.traceᶜ := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset _ _ (hp t)
  have hm : Disjoint η.trace (K ∪ range p) := Set.disjoint_right.2 fun x hx hxt => by
    rcases hx with hx | hx
    · exact connectedComponentIn_subset _ _ (hKs hx) hxt
    · exact hRs hx hxt
  filter_upwards [prod_mem_nhds ((isOpen_miss (hKc.union hR)).mem_nhds hm) (hVo.mem_nhds hzV)]
    with x hx
  have hcon : IsPreconnected (V ∪ range p) :=
    hVc.isPreconnected.union z hzV ⟨1, p.target⟩ (isPreconnected_range p.continuous)
  refine hcon.subset_connectedComponentIn (Or.inr ⟨0, p.source⟩) ?_ (Or.inl hx.2)
  intro y hy hyt
  exact Set.disjoint_left.1 hx.1 hyt (hy.imp (fun h => hVK h) id)

/-- The outer side of a loop as a set of the sphere. -/
def outer (η : Loop) : Set ST3.Sphere :=
  connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)

theorem measurableSet_outer : MeasurableSet {x : Loop × ST3.Sphere | x.2 ∈ outer x.1} :=
  isOpen_outer.measurableSet

theorem measurableSet_inner : MeasurableSet {x : Loop × ST3.Sphere | x.2 ∈ loopInterior x.1} := by
  exact (measurableSet_trace.union measurableSet_outer).compl

theorem measurableSet_side :
    MeasurableSet {x : (Loop × Bool) × ST3.Sphere | x.2 ∈ sideDomain x.1.1 x.1.2} := by
  have hb : MeasurableSet {x : (Loop × Bool) × ST3.Sphere | x.1.2 = true} :=
    (measurableSet_singleton true).preimage measurable_fst.snd
  have hm : Measurable (fun x : (Loop × Bool) × ST3.Sphere => (x.1.1, x.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h := (hb.inter (hm measurableSet_outer)).union (hb.compl.inter (hm measurableSet_inner))
  convert h using 1
  ext ⟨⟨η, b⟩, z⟩
  cases b <;> simp [sideDomain, outer]

/-- Number of loops of the collection above each scale: the counting kernel. -/
def countingKernel : Kernel LoopCollection Loop where
  toFun := loopCounting
  measurable' := P13.counting_measurable

theorem countingKernel_apply (Γ : LoopCollection) : countingKernel Γ = P13.counting Γ := rfl

def cell (n : ℕ) : Set Loop := disjointed P13.largeLoops n

theorem measurableSet_cell (n : ℕ) : MeasurableSet (cell n) :=
  MeasurableSet.disjointed P13.largeLoops_measurable n

theorem counting_cell_finite (Γ : LoopCollection) (n : ℕ) : P13.counting Γ (cell n) < ⊤ :=
  (measure_mono (disjointed_le P13.largeLoops n)).trans_lt (P13.counting_large_finite Γ n)

theorem counting_cells (Γ : LoopCollection) :
    Measure.sum (fun n => (P13.counting Γ).restrict (cell n)) = P13.counting Γ := by
  have h0 : ∀ᵐ η ∂P13.counting Γ, η ∈ ⋃ n, cell n := by
    have hm : MeasurableSet (⋃ n, cell n)ᶜ := (MeasurableSet.iUnion measurableSet_cell).compl
    change P13.counting Γ (⋃ n, cell n)ᶜ = 0
    rw [P13.counting, Measure.sum_apply _ hm, ENNReal.tsum_eq_zero]
    intro i
    rw [Measure.dirac_apply' _ hm, indicator_of_notMem]
    intro hi
    obtain ⟨n, hn⟩ := P13.exists_largeLoops i.val.1
    apply hi
    unfold cell
    rw [iUnion_disjointed]
    exact mem_iUnion.2 ⟨n, hn⟩
  have hd : Pairwise (Function.onFun Disjoint cell) := disjoint_disjointed _
  rw [← Measure.restrict_iUnion hd measurableSet_cell]
  exact Measure.restrict_eq_self_of_ae_mem h0

instance countingKernel_sfinite : IsSFiniteKernel countingKernel := by
  let B (q : ℕ × ℕ) : Set LoopCollection := {Γ | P13.counting Γ (cell q.1) ∈ Ico (q.2 : ℝ≥0∞) (q.2 + 1)}
  have hB (q) : MeasurableSet (B q) :=
    ((Measure.measurable_coe (measurableSet_cell q.1)).comp P13.counting_measurable) measurableSet_Ico
  let κ (q : ℕ × ℕ) : Kernel LoopCollection Loop :=
    Kernel.piecewise (hB q) (countingKernel.restrict (measurableSet_cell q.1)) 0
  have hκ (q) : IsFiniteKernel (κ q) := by
    refine ⟨q.2 + 1, by simp, fun Γ => ?_⟩
    rw [Kernel.piecewise_apply]
    split_ifs with h
    · rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
      exact h.2.le
    · simp
  have he : countingKernel = Kernel.sum κ := by
    ext1 Γ
    rw [Kernel.sum_apply, countingKernel_apply, ← Measure.sum_sum (fun n k => κ (n, k) Γ)]
    conv_lhs => rw [← counting_cells Γ]
    congr 1
    funext n
    let k := ⌊(P13.counting Γ (cell n)).toReal⌋₊
    have hf := counting_cell_finite Γ n
    have hk (j : ℕ) : Γ ∈ B (n, j) ↔ j = k := by
      change _ ∈ Ico _ _ ↔ _
      rw [mem_Ico, ← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_natCast,
        show ((ENNReal.ofReal (j : ℝ)) + 1) = ENNReal.ofReal ((j : ℝ) + 1) by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one],
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_lt_ofReal_iff (by positivity), eq_comm (a := j),
        Nat.floor_eq_iff ENNReal.toReal_nonneg]
    ext A hA
    rw [Measure.sum_apply _ hA, tsum_eq_single k]
    · rw [Kernel.piecewise_apply, ite_eq_left ((hk k).2 rfl), Kernel.restrict_apply]
      rfl
    · intro j hj
      rw [Kernel.piecewise_apply, ite_eq_right (fun h => hj ((hk j).1 h))]
      rfl
  rw [he]
  exact Kernel.isSFiniteKernel_sum (hκs := fun q => by have := hκ q; infer_instance)

end CriticalFK.P170
