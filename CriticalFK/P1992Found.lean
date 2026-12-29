import CriticalFK.P1767Exist
import CriticalFK.P1909
import CriticalFK.P1827Good

/-! P1992: `P1761.sound_ae` and `P1767.found_input` for surfaces of EVERY kind, also of exact size (there they are stated for random size). Same proofs; the two clauses which used
`I01.IsPrimaryExtraction` are read from the common clauses of both kinds (`Common`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1992
open I01 P1586 P1761 P1767 ST3 TopologicalSpace
open P1587 (rawCore placed_closure below_injective caller_ev cell_below)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The clauses which both kinds have, almost surely. -/
structure Common (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  mesh : S12.UniformCellMeshExact ((primaryExperiment x.primary).cell ω) ((primaryExperiment x.primary).remaining ω)
  close : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε
  labels : ∀ a, Tendsto (fun j => finitePrimary (x.primary.finite j ω) (x.primary.scale j) (pairAreaUnit (x.primary.scale j)) a) atTop
    (𝓝 ((x.primary.limit ω).tree a))
  fine : P1587.Fine x.primary ω
  bit : ∀ j, (x.primary.finite j ω).2.2.2 = false
  spatial : x.SpatialComparison ω
  gap : ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in atTop, P560.SeedGap (x.primary.finite j ω) a δ

theorem common_ae (h1 : S48.TreeExists) (h3 : S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Common x ω := by
  cases κ with
  | free =>
    have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
    obtain ⟨-, -, -, -, m1, -, m2, m3, -⟩ := hp.1
    filter_upwards [m1, m2, m3, P1587.fine_ae h1 h3 hp, P1335.bit_ae hp, hx.1.2.2.2.2.2, gap_ae (.inl hp)] with ω a b c d e f g
    exact ⟨a, b.1, fun i => (c i).2.2.2, d, e, f, g⟩
  | unit n =>
    have hp : IsUnitPrimaryExtraction n x.primary := hx.1
    have hk : P560.Kind x.primary := .inr ⟨n, hp⟩
    obtain ⟨-, -, hf, -, -, m1, -, m2, m3, m4, -, m5, -⟩ := hp
    have hb : ∀ᵐ ω ∂x.primary.law, ∀ j, (x.primary.finite j ω).2.2.2 = false := ae_all_iff.2 fun j => by
      have h := P1909.start_bit (n j) (x.primary.scale j)
      rw [← (hf j).2] at h
      exact ae_of_ae_map (hf j).1.aemeasurable h
    filter_upwards [m1, m2, m3, P1692.base_ae hk h1 h3, m4, m5, hb, hx.2.2.2.2.2.2.2.1, gap_ae hk] with ω a b c d d2 d3 e f g
    exact ⟨a, b.1, fun i => (c i).2.2.2, ⟨d.1, d.2, fun ε hε => b.2 ε hε, d2.1, d2.2.1, d3⟩, e, f, g⟩

/-- `P1587.core_fill` at one sample. -/
theorem Common.fill {x : RawSurfaceData Ω} {ω : Ω} (H : Common x ω) (a : S12.Address) : ∀ z ∈ rawCore (surfaceInput x ω) a, ∀ ε > 0,
    ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j a, dist z w < ε := by
  intro z hz ε hε
  obtain ⟨A,hA⟩ := H.mesh (ε/4) (by positivity)
  have hfin : {e : S12.Address | P598.below' a e ∈ A}.Finite :=
    (A.finite_toSet).preimage (below_injective a).injOn
  obtain ⟨n,hn⟩ := (hfin.image (Encodable.encode (α := S12.Address))).bddAbove
  obtain ⟨w,hw,hzw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz (n+1)) (ε/4) (by positivity)
  obtain ⟨e,⟨he,hs⟩,hwe⟩ := mem_iUnion₂.1 hw
  rw [placed_closure] at hwe
  obtain ⟨y,hy,hwy⟩ := Metric.mem_closure_iff.1 hwe (ε/4) (by positivity)
  have hnode : ∃ v, (x.primary.limit ω).tree (P598.below' a e) = .inr v := by
    unfold P598.nodeAt at hs
    change (match (x.primary.limit ω).tree (P598.below' a e) with | .inl _ => none | .inr p => some p).isSome = true at hs
    cases h : (x.primary.limit ω).tree (P598.below' a e) with
    | inl u => simp [h] at hs
    | inr v => exact ⟨v,rfl⟩
  have hnA : P598.below' a e ∉ A := fun h => by
    have := hn (mem_image_of_mem _ (show e ∈ {e : S12.Address | P598.below' a e ∈ A} from h))
    omega
  have hsmall := hA (P598.below' a e) ⟨hnA,hnode⟩
  obtain ⟨v,hv⟩ := hnode
  filter_upwards [H.close (P598.below' a e) (ε/4) (by positivity), caller_ev hv (H.labels (P598.below' a e))] with j hj1 hj2
  obtain ⟨d,hd⟩ := hj2
  obtain ⟨q,hq⟩ := P1374.cell_nonempty d.disk
  have hq' : x.primary.placement ω j q ∈ finitePrimaryCell x.primary ω j (P598.below' a e) := by
    unfold finitePrimaryCell; rw [hd]; exact mem_image_of_mem _ hq
  obtain ⟨u,hu,hqu⟩ := hj1 _ hq'
  refine ⟨_,cell_below _ _ _ _ _ hq',?_⟩
  have h1 := hsmall y hy u hu
  calc dist z _ ≤ dist z w + dist w y + dist y u + dist u _ := by
        have := dist_triangle4 z w y u
        have := dist_triangle z u (x.primary.placement ω j q)
        linarith
    _ < ε := by rw [dist_comm u]; linarith

/-- **`P1767.found_input` for every kind.** -/
theorem found_input (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hC : S02.T1_1) (h9 : S08.P5_9) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ v ∂inputLaw x, Found v := by
  have hi := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  refine (ae_map_iff hi found_measurable).2 ?_
  filter_upwards [common_ae h1 h3 hx, P1827.sphere_ae hx ((P192.marked_of_sample (P192.goodSphere_ae hC h9)).mono fun _ h _ => h),
    P1827.sphere_ae hx (P192.marked_is_loop.mono fun _ h _ => h)] with ω hc hg hm
  have H : Sound x ω := ⟨hc.fine, hc.bit, hc.fill, hc.labels, hc.spatial, hg.1, hm, fun a => hc.fine.limit_subset hc.close a⟩
  set v := surfaceInput x ω with hv
  set f := gaugeMap .marks v.2.1.1.1 with hf
  obtain ⟨e,he⟩ := mapCollection_spec f v.2.1.1.1.1.2
  have h2 : (gaugeTarget .marks v.2.1.1.1).2 = mapCollection f v.2.1.1.1.1.2 := by simp [gaugeTarget, hf, gaugeMap]
  change Found v
  unfold Found
  rw [h2]
  refine P189.ae_counting.2 (e.surjective.forall.2 fun o hi => ?_)
  rw [he o] at hi ⊢
  change (chartLoop v o).trace ≠ _ at hi
  change ∃ a k, denseSeq ST1.Sphere k ∉ (chartLoop v o).trace ∧ P1761.Positive v a ∧ coreCode v a = sideCode (chartLoop v o) k
  have hne : (occurrenceLoop o).trace ≠ (x.sphere ω).2.1.trace := fun h => hi (by
    change ((occurrenceLoop o).map f).trace = ((x.sphere ω).2.1.map f).trace
    rw [P38.loop_map_trace, P38.loop_map_trace, h])
  obtain ⟨a,D,hr,⟨q,hq,rfl⟩,hcore,-⟩ := loop_core H hc.mesh hc.close hc.gap o hne
  obtain ⟨g1,g2⟩ := chart_side v o hq
  obtain ⟨k,hk⟩ := (denseRange_denseSeq ST1.Sphere).exists_mem_open (side_open (chartLoop v o) (f q)) ⟨_,mem_connectedComponentIn g2⟩
  refine ⟨a,k,connectedComponentIn_subset _ _ hk,hr,?_⟩
  rw [sideCode_eq, ← connectedComponentIn_eq hk]
  change codeOf (P598.core .marks v a) = _
  rw [P1587.core_eq, hcore, ← hf, f.image_closure, g1]

end CriticalFK.P1992
#print axioms CriticalFK.P1992.found_input
