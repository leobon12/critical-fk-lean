import CriticalFK.P2040Topo
import CriticalFK.P103Topology
import IGBlueprint.Lib.SphereRiemann
import MoT.S31TC

/-! P2208, part 1, topology: **the complement of a locally connected continuum of the sphere is tame** (`tame_compl`): only finitely many of its components are large, and each one has a chart which is
continuous on the closed disk, so compactness of the disk leaves only finitely many components in a window which come near a compact set (`chart_finite`). Tameness is local (`TameAt`). -/
set_option autoImplicit false
open Set Topology Filter Metric IGBlueprint
namespace CriticalFK.P2208
open P2040 (Tame Linked)

section gen
variable {X : Type*} [TopologicalSpace X]

/-- A connected set which meets A and has no point on the rim of A outside of A lies in A. -/
theorem conn_inside {C Q : Set X} (hC : IsPreconnected C) (hQ : IsOpen Q) (hm : (C ∩ Q).Nonempty) (hr : ∀ z ∈ C, z ∈ closure Q → z ∈ Q) : C ⊆ Q := by
  refine hC.subset_left_of_subset_union hQ isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) hm
  by_cases h : z ∈ closure Q
  · exact Or.inl (hr z hz h)
  · exact Or.inr h

/-- A point of F on the rim of a component of F lies in it. -/
theorem mem_comp {F A : Set X} (hA : P2040.IsComp A F) {z : X} (hz : z ∈ closure A) (hF : z ∈ F) : z ∈ A := by
  obtain ⟨y, hy⟩ := hA.nonempty
  have : IsPreconnected (insert z A) := hA.conn.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
  rw [hA.eq_of_mem hy]
  exact this.subset_connectedComponentIn (mem_insert_of_mem _ hy) (insert_subset hF hA.sub) (mem_insert _ _)

/-- Tame near one point. -/
def TameAt (Ω : Set X) (a : X) : Prop := ∀ N : Set X, IsOpen N → a ∈ N → ∃ V ∈ 𝓝 a, {c | P2040.IsComp c (Ω ∩ N) ∧ (c ∩ V).Nonempty ∧ ¬closure c ⊆ N}.Finite

theorem tame_of {Ω : Set X} (h : ∀ a, TameAt Ω a) : Tame Ω := by
  intro N K hN hK hKN
  choose! V hV hf using fun a (ha : a ∈ K) => h a N hN (hKN ha)
  obtain ⟨t, ht, hc⟩ := hK.elim_nhds_subcover V hV
  refine (t.finite_toSet.biUnion fun a ha => hf a (ht a ha)).subset ?_
  rintro c ⟨h1, ⟨z, hz, hzK⟩, h2⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hc hzK)
  exact mem_biUnion ha ⟨h1, ⟨z, hz, hza⟩, h2⟩

theorem at_of [LocallyCompactSpace X] {Ω : Set X} (h : Tame Ω) (a : X) : TameAt Ω a := by
  intro N hN ha
  obtain ⟨K, h1, h2, h3⟩ := exists_compact_subset hN ha
  exact ⟨K, mem_interior_iff_mem_nhds.1 h2, h N K hN h1 h3⟩

/-- **Tameness is local.** -/
theorem TameAt.congr [LocallyConnectedSpace X] {Ω Ω' U : Set X} {a : X} (h : TameAt Ω a) (hΩ : IsOpen Ω) (hU : IsOpen U) (ha : a ∈ U) (e : Ω' ∩ U = Ω ∩ U) :
    TameAt Ω' a := by
  intro N hN haN
  obtain ⟨V, hV, hf⟩ := h (N ∩ U) (hN.inter hU) ⟨haN, ha⟩
  have key : ∀ z, z ∈ Ω ∩ (N ∩ U) ↔ z ∈ Ω' ∩ N ∧ z ∈ U := fun z =>
    ⟨fun h => ⟨⟨(e.symm.subset ⟨h.1, h.2.2⟩).1, h.2.1⟩, h.2.2⟩, fun h => ⟨(e.subset ⟨h.1.1, h.2⟩).1, h.1.2, h.2⟩⟩
  refine ⟨V ∩ (N ∩ U), inter_mem hV ((hN.inter hU).mem_nhds ⟨haN, ha⟩), ?_⟩
  refine Set.Finite.subset (hf.biUnion (t := fun c₁ => {c | P2040.IsComp c (Ω' ∩ N) ∧ c₁.Nonempty ∧ c₁ ⊆ c}) fun c₁ _ => Set.Subsingleton.finite ?_) ?_
  · rintro c ⟨h1, ⟨z, hz⟩, h2⟩ c' ⟨h1', -, h2'⟩
    rw [h1.eq_of_mem (h2 hz), h1'.eq_of_mem (h2' hz)]
  rintro c ⟨h1, ⟨z, hz, hzV, hzN⟩, h2⟩
  have hzΩ : z ∈ Ω ∩ (N ∩ U) := (key z).2 ⟨h1.sub hz, hzN.2⟩
  have hc₁ : P2040.IsComp (connectedComponentIn (Ω ∩ (N ∩ U)) z) (Ω ∩ (N ∩ U)) := ⟨z, hzΩ, rfl⟩
  have hm := mem_connectedComponentIn hzΩ
  have hsub : connectedComponentIn (Ω ∩ (N ∩ U)) z ⊆ c := by
    rw [h1.eq_of_mem hz]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hm fun w hw => ((key w).1 (connectedComponentIn_subset _ _ hw)).1
  refine mem_biUnion (x := connectedComponentIn (Ω ∩ (N ∩ U)) z) ⟨hc₁, ⟨z, hm, hzV⟩, fun k => h2 ?_⟩ ⟨h1, ⟨z, hm⟩, hsub⟩
  have h3 : c ⊆ connectedComponentIn (Ω ∩ (N ∩ U)) z := conn_inside h1.conn (hc₁.open (hΩ.inter (hN.inter hU))) ⟨z, hz, hm⟩ fun w hw hw' =>
    mem_comp hc₁ hw' ((key w).2 ⟨h1.sub hw, (k hw').2⟩)
  exact (closure_mono h3).trans (k.trans inter_subset_left)

/-- A part which is open and closed. -/
theorem tame_part {G Ω : Set X} (h : Tame G) (hs : Ω ⊆ G) (ho : IsOpen Ω) (ho' : IsOpen (G \ Ω)) : Tame Ω := by
  intro N K hN hK hKN
  refine (h N K hN hK hKN).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, h2, h3⟩
  refine ⟨⟨x, ⟨hs hx.1, hx.2⟩, ?_⟩, h2, h3⟩
  refine (connectedComponentIn_mono _ (inter_subset_inter_left _ hs)).antisymm ?_
  have hx' : x ∈ G ∩ N := ⟨hs hx.1, hx.2⟩
  have h4 : connectedComponentIn (G ∩ N) x ⊆ Ω := isPreconnected_connectedComponentIn.subset_left_of_subset_union ho ho' disjoint_sdiff_right
    (fun z hz => by by_cases k : z ∈ Ω; exacts [Or.inl k, Or.inr ⟨(connectedComponentIn_subset _ _ hz).1, k⟩]) ⟨x, mem_connectedComponentIn hx', hx.1⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx') fun z hz => ⟨h4 hz, (connectedComponentIn_subset _ _ hz).2⟩

theorem tame_empty : Tame (∅ : Set X) := by
  intro N K _ _ _
  refine Set.finite_empty.subset ?_
  rintro c ⟨⟨x, hx, -⟩, -⟩
  exact hx.1.elim

/-- **Closed sets are taken away**: each of them either lies in Ω or off Ω, those in Ω are apart, and each has a tame complement. -/
theorem tame_minus [LocallyConnectedSpace X] [LocallyCompactSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (h : Tame Ω) {S : Set (Set X)} (hS : S.Finite)
    (hc : ∀ C ∈ S, IsClosed C) (hd : ∀ C ∈ S, ∀ C' ∈ S, C ≠ C' → Disjoint C C') (hin : ∀ C ∈ S, C ⊆ Ω ∨ Disjoint C Ω) (ht : ∀ C ∈ S, Tame Cᶜ) :
    Tame (Ω \ ⋃ C ∈ S, C) := by
  refine tame_of fun a => ?_
  by_cases ha : ∃ C ∈ S, a ∈ C ∧ C ⊆ Ω
  · obtain ⟨C, h1, h2, h3⟩ := ha
    have hcl : IsClosed (⋃ C' ∈ S \ {C}, C') := (hS.subset sdiff_subset).isClosed_biUnion fun C' h => hc C' h.1
    refine (at_of (ht C h1) a).congr (hc C h1).isOpen_compl (hΩ.inter hcl.isOpen_compl) ⟨h3 h2, fun k => ?_⟩ ?_
    · obtain ⟨C', k1, k2⟩ := mem_iUnion₂.1 k
      exact disjoint_left.1 (hd C h1 C' k1.1 (Ne.symm k1.2)) h2 k2
    · ext z
      constructor
      · rintro ⟨k1, k2⟩; exact ⟨fun k => k1.2 (mem_biUnion h1 k), k2⟩
      · rintro ⟨k1, k2, k3⟩
        refine ⟨⟨k2, fun k => ?_⟩, k2, k3⟩
        obtain ⟨C', k4, k5⟩ := mem_iUnion₂.1 k
        by_cases e : C' = C
        · exact k1 (e ▸ k5)
        · exact k3 (mem_biUnion (show C' ∈ S \ {C} from ⟨k4, e⟩) k5)
  · have hcl : IsClosed (⋃ C ∈ {C ∈ S | C ⊆ Ω}, C) := (hS.subset (sep_subset _ _)).isClosed_biUnion fun C h => hc C h.1
    refine (at_of h a).congr hΩ hcl.isOpen_compl (fun k => ?_) ?_
    · obtain ⟨C, k1, k2⟩ := mem_iUnion₂.1 k
      exact ha ⟨C, k1.1, k2, k1.2⟩
    · ext z
      refine ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, fun h' => ?_⟩, k.2⟩⟩
      obtain ⟨C, k4, k5⟩ := mem_iUnion₂.1 h'
      rcases hin C k4 with h1 | h1
      · exact k.2 (mem_biUnion (show C ∈ {C ∈ S | C ⊆ Ω} from ⟨k4, h1⟩) k5)
      · exact disjoint_left.1 h1 k5 k.1

/-- **One chart**: only finitely many components in N come from the disk to a point of K. -/
theorem chart_finite [T2Space X] {φ : ℂ → X} (hφ : ContinuousOn φ (closedBall 0 1)) {Ω N K : Set X} (hs : φ '' ball 0 1 ⊆ Ω) (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N) :
    {c | P2040.IsComp c (Ω ∩ N) ∧ ∃ z ∈ ball (0 : ℂ) 1, φ z ∈ c ∧ φ z ∈ K}.Finite := by
  by_contra hinf
  set S := {c | P2040.IsComp c (Ω ∩ N) ∧ ∃ z ∈ ball (0 : ℂ) 1, φ z ∈ c ∧ φ z ∈ K} with hS
  choose! p hp1 hp2 hp3 using fun c (hc : c ∈ S) => hc.2
  have hinj : InjOn p S := fun c hc c' hc' e => by
    rw [hc.1.eq_of_mem (hp2 c hc), hc'.1.eq_of_mem (hp2 c' hc'), e]
  have hB : (p '' S).Infinite := (show S.Infinite from hinf).image hinj
  have hBs : p '' S ⊆ closedBall 0 1 := by rintro _ ⟨c, hc, rfl⟩; exact ball_subset_closedBall (hp1 c hc)
  obtain ⟨a, ha, hac⟩ := hB.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) hBs
  have hcl : IsClosed (closedBall (0 : ℂ) 1 ∩ φ ⁻¹' K) := hφ.preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed
  have haK : φ a ∈ K := by
    have h1 : p '' S ⊆ closedBall 0 1 ∩ φ ⁻¹' K := fun z hz => ⟨hBs hz, by obtain ⟨c, hc, rfl⟩ := hz; exact hp3 c hc⟩
    exact (closure_minimal h1 hcl (mem_closure_iff_clusterPt.2 hac.clusterPt)).2
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hφ a ha (hN.mem_nhds (hKN haK)))
  have h2 : (ball a r ∩ p '' S).Infinite := by
    by_contra k
    have k := not_infinite.1 k
    rw [accPt_iff_nhds] at hac
    have hfin : IsClosed ((ball a r ∩ p '' S) \ {a}) := (k.subset sdiff_subset).isClosed
    obtain ⟨y, ⟨y1, y2⟩, y3⟩ := hac (ball a r ∩ ((ball a r ∩ p '' S) \ {a})ᶜ) (inter_mem (ball_mem_nhds a hr) (hfin.isOpen_compl.mem_nhds fun h => h.2 rfl))
    exact y1.2 ⟨⟨y1.1, y2⟩, y3⟩
  obtain ⟨z, ⟨hz, c, hc, rfl⟩, z', ⟨hz', c', hc', rfl⟩, hne⟩ := h2.nontrivial
  have hC : IsPreconnected (φ '' (ball a r ∩ ball 0 1)) :=
    ((convex_ball a r).inter (convex_ball 0 1)).isPreconnected.image _ (hφ.mono (inter_subset_right.trans ball_subset_closedBall))
  have hCs : φ '' (ball a r ∩ ball 0 1) ⊆ Ω ∩ N := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hs (mem_image_of_mem _ hw.2), hb ⟨hw.1, ball_subset_closedBall hw.2⟩⟩
  have h3 := hC.subset_connectedComponentIn (mem_image_of_mem φ ⟨hz, hp1 c hc⟩) hCs (mem_image_of_mem φ ⟨hz', hp1 c' hc'⟩)
  rw [← hc.1.eq_of_mem (hp2 c hc)] at h3
  exact hne (congrArg p ((hc.1.eq_of_mem h3).trans (hc'.1.eq_of_mem (hp2 c' hc')).symm))

end gen

/-- **The complement of a locally connected continuum is tame.** -/
theorem tame_compl {F : Set Sph} (hF : IsCompact F) (hc : IsConnected F) (hn : F.Nontrivial) (hl : LocallyConnectedSpace F) : Tame Fᶜ := by
  intro N K hN hK hKN
  -- K has a positive distance to the outside of N
  have hv := Lib.CurveBorel.vec_continuous
  obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ Nᶜ, δ < dist (Lib.CurveBorel.vec x) (Lib.CurveBorel.vec y) := by
    have hcomp : IsCompact (K ×ˢ Nᶜ) := hK.prod hN.isClosed_compl.isCompact
    obtain ⟨δ, h1, h2⟩ := hcomp.exists_forall_le' (f := fun q : Sph × Sph => dist (Lib.CurveBorel.vec q.1) (Lib.CurveBorel.vec q.2)) (a := (0 : ℝ))
      ((hv.comp continuous_fst).dist (hv.comp continuous_snd)).continuousOn (by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        refine dist_pos.2 fun e => hy ?_
        exact Lib.CurveBorel.vec_injective e ▸ hKN hx)
    exact ⟨δ / 2, half_pos h1, fun x hx y hy => (half_lt_self h1).trans_le (h2 (x, y) ⟨hx, hy⟩)⟩
  refine ((MoT.S31T.finite_comps_image hF hv hδ).biUnion (t := fun U => {c | P2040.IsComp c (Fᶜ ∩ N) ∧ (c ∩ K).Nonempty ∧ c ⊆ U}) ?_).subset ?_
  · rintro U ⟨hU, -⟩
    obtain ⟨f, hf⟩ := Lib.SphereRiemann.exists_extended hF hc hn hl hU
    have hcont : ContinuousOn (fun z : ℂ => f (pt z)) (closedBall 0 1) := by
      refine hf.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
      rw [disc, P103.closure_disk]; exact mem_image_of_mem _ hz
    have him : (fun z : ℂ => f (pt z)) '' ball 0 1 = U := by
      have := hf.1.2.2.1.image_eq
      rw [← this, disc, image_image]; rfl
    have hUs : U ⊆ Fᶜ := by obtain ⟨z, -, rfl⟩ := hU; exact connectedComponentIn_subset _ _
    refine (chart_finite (Ω := Fᶜ) hcont (him.subset.trans hUs) hN hK hKN).subset ?_
    rintro c ⟨h1, ⟨x, hx, hxK⟩, h2⟩
    obtain ⟨z, hz, rfl⟩ := him.symm.subset (h2 hx)
    exact ⟨h1, z, hz, hx, hxK⟩
  · rintro c ⟨h1, ⟨x, hx, hxK⟩, h2⟩
    have hxF := (h1.sub hx).1
    have hsub : c ⊆ connectedComponentIn Fᶜ x := h1.conn.subset_connectedComponentIn hx (h1.sub.trans inter_subset_left)
    refine mem_biUnion (x := connectedComponentIn Fᶜ x) ⟨⟨x, hxF, rfl⟩, ?_⟩ ⟨h1, ⟨x, hx, hxK⟩, hsub⟩
    obtain ⟨y, hy, hyN⟩ := not_subset.1 h2
    have ho : IsOpen {w | δ < dist (Lib.CurveBorel.vec x) (Lib.CurveBorel.vec w)} := isOpen_lt continuous_const (continuous_const.dist hv)
    obtain ⟨w, hw, hwc⟩ := mem_closure_iff.1 hy _ ho (hd x hxK y hyN)
    exact ⟨x, hsub hx, w, hsub hwc, hw⟩

end CriticalFK.P2208
#print axioms CriticalFK.P2208.tame_compl
#print axioms CriticalFK.P2208.tame_minus
