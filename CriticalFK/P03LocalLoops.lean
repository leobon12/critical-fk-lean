import CriticalFK.P03Definitions
import CriticalFK.P03CurveLoop
import LQGMetric.Metric.InternalOps
import Mathlib.Topology.Homeomorph.Lemmas

/-! Short separating curves are a local metric property. -/
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P03

theorem pathLength_eq_of_pairwise_edist
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {x₀ x₁ : X} {y₀ y₁ : Y} (α : Path x₀ x₁) (β : Path y₀ y₁)
    (h : ∀ s t, edist (α s) (α t) = edist (β s) (β t)) :
    pathLength α = pathLength β := by
  unfold pathLength curveLength eVariationOn
  congr 1
  funext p
  apply Finset.sum_congr rfl
  intro i hi
  rw [Path.extend_apply α (p.2.2.2 (i + 1)), Path.extend_apply α (p.2.2.2 i),
    Path.extend_apply β (p.2.2.2 (i + 1)), Path.extend_apply β (p.2.2.2 i)]
  exact h _ _

/-- Only distances in one neighborhood of the point need to agree. -/
theorem shortLoops_of_openEmbedding
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (j : X → Y) (hj : IsOpenEmbedding j) (p : X)
    (hlocal : ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ y ∈ N,
      edist x y = edist (j x) (j y))
    (hp : HasShortSeparatingLoops (j p)) : HasShortSeparatingLoops p := by
  intro U hU ε hε
  obtain ⟨N, hN, hdist⟩ := hlocal
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem hU hN)
  have hjo : IsOpen (j '' V) := hj.isOpenMap _ hVo
  obtain ⟨z, β, hβV, hβlen, hβsep⟩ :=
    hp (j '' V) (hjo.mem_nhds ⟨p, hpV, rfl⟩) ε hε
  have hβ (t) : β t ∈ j '' V := (hβV (mem_range_self t)).1
  let a : unitInterval → X := fun t => Classical.choose (hβ t)
  have haV (t) : a t ∈ V := (Classical.choose_spec (hβ t)).1
  have ha (t) : j (a t) = β t := (Classical.choose_spec (hβ t)).2
  have hac : Continuous a := hj.isEmbedding.isInducing.continuous_iff.mpr (by
    have he : j ∘ a = β := funext ha
    rw [he]
    exact β.continuous)
  have ha1 : a 1 = a 0 := hj.injective (by rw [ha, ha, β.target, β.source])
  let α : Path (a 0) (a 0) :=
    { toFun := a
      continuous_toFun := hac
      source' := rfl
      target' := ha1 }
  refine ⟨a 0, α, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨(hVU (haV t)).1, ?_⟩
    intro he
    have hat : a t = p := he
    have hb := (hβV (mem_range_self t)).2
    apply hb
    change β t = j p
    rw [← ha, hat]
  · have he : pathLength α = pathLength β := pathLength_eq_of_pairwise_edist α β
      (fun s t => by
        change edist (a s) (a t) = edist (β s) (β t)
        rw [hdist _ (hVU (haV s)).2 _ (hVU (haV t)).2, ha, ha])
    exact he.trans_lt hβlen
  · intro x hx γ
    have hxj : j x ∉ j '' V := by
      rintro ⟨v, hv, he⟩
      exact hx (hj.injective he ▸ (hVU hv).1)
    obtain ⟨t, s, hst⟩ := hβsep (j x) hxj (γ.map hj.continuous)
    refine ⟨t, s, ?_⟩
    apply hj.injective
    exact (ha s).trans hst

theorem path_to_frontier_in_closure
    {Y : Type*} [PseudoEMetricSpace Y] (W : Set Y) (hW : IsOpen W)
    {p q : Y} (hp : p ∈ W) (hq : q ∉ W) (γ : Path p q) :
    ∃ z ∈ closure W, z ∉ W ∧ ∃ δ : Path p z,
      range δ ⊆ closure W ∧ range δ ⊆ range γ := by
  obtain ⟨T, hT, hTW, hbefore⟩ := exists_first_hit
    (γ.continuous_extend.continuousOn : ContinuousOn γ.extend (Icc 0 1))
    hW.isClosed_compl ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hq⟩
  have hTpos : 0 < T := lt_of_le_of_ne hT.1 (by
    intro he
    subst T
    exact hTW (by simpa using hp))
  have hpre : γ.extend '' Ico 0 T ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact not_not.mp (hbefore t ht)
  have hcl : γ.extend '' Icc 0 T ⊆ closure W := by
    rw [← closure_Ico hTpos.ne]
    exact (image_closure_subset_closure_image γ.continuous_extend).trans (closure_mono hpre)
  obtain ⟨δ, _, hδ⟩ := path_of_curve_range hT.1
    (γ.continuous_extend.continuousOn : ContinuousOn γ.extend (Icc 0 T))
  let δ' : Path p (γ.extend T) := δ.cast (Path.extend_zero γ).symm rfl
  refine ⟨γ.extend T, hcl ⟨T, ⟨hT.1, le_rfl⟩, rfl⟩, hTW, δ', ?_, ?_⟩
  · exact hδ.subset.trans hcl
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := hδ.subset hw
    exact ⟨⟨t, ⟨ht.1, ht.2.trans hT.2⟩⟩, (Path.extend_apply γ _).symm⟩

/-- A loop in a chart separates ambient paths too: stop such a path at its
first exit from a smaller neighborhood whose closure stays in the chart. -/
theorem shortLoops_openEmbedding
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (j : X → Y) (hj : IsOpenEmbedding j) (p : X)
    (hlocal : ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ y ∈ N,
      edist x y = edist (j x) (j y))
    (hp : HasShortSeparatingLoops p) : HasShortSeparatingLoops (j p) := by
  intro U hU ε hε
  obtain ⟨N, hN, hdist⟩ := hlocal
  obtain ⟨V, hVN, hVo, hpV⟩ := mem_nhds_iff.mp hN
  have hV : j '' V ∈ 𝓝 (j p) := (hj.isOpenMap _ hVo).mem_nhds ⟨p, hpV, rfl⟩
  obtain ⟨K, hK, hKc, hKsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hU hV)
  let W := interior K
  have hWp : j p ∈ W := mem_interior_iff_mem_nhds.mpr hK
  have hWsub : closure W ⊆ U ∩ j '' V :=
    (closure_minimal interior_subset hKc).trans hKsub
  have hpre : j ⁻¹' W ∈ 𝓝 p := hj.continuous.continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds hWp)
  obtain ⟨z, β, hβ, hβlen, hsep⟩ := hp (j ⁻¹' W) hpre ε hε
  have hβN (t) : β t ∈ N := by
    obtain ⟨v, hv, he⟩ := (hWsub (subset_closure (hβ (mem_range_self t)).1)).2
    exact hj.injective he ▸ hVN hv
  refine ⟨j z, β.map hj.continuous, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨(hWsub (subset_closure (hβ (mem_range_self t)).1)).1, ?_⟩
    intro he
    exact (hβ (mem_range_self t)).2 (hj.injective he)
  · have he : pathLength (β.map hj.continuous) = pathLength β :=
      pathLength_eq_of_pairwise_edist _ _ (fun s t => (hdist _ (hβN s) _ (hβN t)).symm)
    exact he.trans_lt hβlen
  · intro y hy γ
    have hyW : y ∉ W := fun h => hy (hWsub (subset_closure h)).1
    obtain ⟨q, hqcl, hqW, δ, hδcl, hδγ⟩ :=
      path_to_frontier_in_closure W isOpen_interior hWp hyW γ.symm
    have hδ (t) : δ t ∈ range j :=
      image_subset_range j V ((hWsub (hδcl (mem_range_self t))).2)
    let a : unitInterval → X := fun t => Classical.choose (hδ t)
    have ha (t) : j (a t) = δ t := Classical.choose_spec (hδ t)
    have hac : Continuous a := hj.isEmbedding.isInducing.continuous_iff.mpr (by
      have he : j ∘ a = δ := funext ha
      rw [he]
      exact δ.continuous)
    have ha0 : a 0 = p := hj.injective ((ha 0).trans δ.source)
    let α : Path p (a 1) :=
      { toFun := a
        continuous_toFun := hac
        source' := ha0
        target' := rfl }
    have ha1 : a 1 ∉ j ⁻¹' W := by
      intro he
      exact hqW ((ha 1).trans δ.target ▸ he)
    obtain ⟨t, s, hst⟩ := hsep (a 1) ha1 α.symm
    have hdmem : δ (unitInterval.symm t) ∈ range γ.symm := hδγ (mem_range_self _)
    rw [Path.symm_range] at hdmem
    obtain ⟨u, hu⟩ := hdmem
    refine ⟨u, s, ?_⟩
    change j (β s) = γ u
    rw [hst]
    exact (ha (unitInterval.symm t)).trans hu.symm

theorem shortLoops_openEmbedding_iff
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (j : X → Y) (hj : IsOpenEmbedding j) (p : X)
    (hlocal : ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ y ∈ N,
      edist x y = edist (j x) (j y)) :
    HasShortSeparatingLoops (j p) ↔ HasShortSeparatingLoops p :=
  ⟨shortLoops_of_openEmbedding j hj p hlocal, shortLoops_openEmbedding j hj p hlocal⟩

end CriticalFK.P03
