import CriticalFK.P1769Small
import CriticalFK.P1858Catch
import CriticalFK.P1824Area

/-! P1769: almost every point has small cells of positive nodes around it. A small loop around p is the ring of a positive node (`Good.every_loop`),
and the cell of the node is the side of the loop which does not meet the central loop. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1769
open I01 S08 ST3 P1587 P1761 P1858 P1828
open P1822 (Node limitCell)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {η : ∀ j, Loops (x.primary.finite j ω) → ParametrizedLoop}
  {c : ∀ j, Occ x ω → Loops (x.primary.finite j ω)}

theorem near_point {L L' : Loop} {ε : ℝ} (h : dLoop L L' < ε) {p : ST3.Sphere} (hp : p ∈ L'.trace) : ∃ o ∈ L.trace, dist o p < ε := by
  obtain ⟨e, he⟩ := P12.frechet_exists_lt h
  obtain ⟨u, rfl⟩ := hp
  refine ⟨_, ⟨e.symm u, rfl⟩, ?_⟩
  have := (ContinuousMap.dist_apply_le_dist (f := Quot.out L) (g := P12.reparam (Quot.out L') e) (e.symm u)).trans_lt he
  simpa [P12.reparam] using this

theorem trace_closed (L : Loop) : IsClosed L.trace := (isCompact_range (Quot.out L).continuous).isClosed

/-- If the ring of k is the central loop of the maps, then k passes through the central loop of the limit. -/
theorem central_trace (G : Good x ω η c) {k : Occ x ω} (h : ∃ᶠ j in atTop, c j k = (markedLoop (x.primary.finite j ω)).loop) :
    (x.sphere ω).2.1.trace ⊆ (occurrenceLoop k).trace := by
  obtain ⟨-, -, -, -, -, ⟨ζ, hζ1, hζ2⟩, -⟩ := G.sound.spatial
  intro p hp
  rw [← (trace_closed (occurrenceLoop k)).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 := Metric.tendsto_nhds.1 (G.chosen.conv k) (ε / 2) (by positivity)
  obtain ⟨j, h2, h3, ⟨o, h4, h5⟩⟩ := (h.and_eventually (h1.and (near_limit hζ2 hp (ε := ε / 2) (by positivity)))).exists
  have h6 : o ∈ (loopOf (η j (c j k))).trace := by
    rw [trace_loopOf, (hζ1 j).2] at h4
    rw [trace_loopOf, (G.chosen.tour j (c j k)).2, h2]
    exact h4
  rw [dist_comm] at h3
  obtain ⟨u, hu, h7⟩ := near_point h3 h6
  exact ⟨u, hu, by linarith [dist_triangle_right p u o, dist_comm p o]⟩

/-- **Small cells around almost every point.** -/
theorem small_node (G : Good x ω η c) {p : ST3.Sphere} (hp : ∀ m, Tight m (p, (x.sphere ω).1.1.2)) (hc : p ∉ (x.sphere ω).2.1.trace)
    {U : Set ST3.Sphere} (hU : U ∈ 𝓝 p) :
    ∃ e, Node (x.primary.limit ω).tree e ∧ p ∈ interior (limitCell x ω e) ∧ limitCell x ω e ⊆ U := by
  have H := G.sound
  have hU' : U ∩ (x.sphere ω).2.1.traceᶜ ∈ 𝓝 p := inter_mem hU ((trace_closed _).isOpen_compl.mem_nhds hc)
  obtain ⟨i, h1, h2⟩ := small_side (fun i => (H.sphere.loops i).1) hp hU'
  obtain ⟨p₀, hp₀⟩ := P170.trace_nonempty (x.sphere ω).2.1
  obtain ⟨a, v, hv, hpos, h3⟩ := G.every_loop i
  obtain ⟨k, b, h4, h5⟩ := G.node_loop hv hpos
  obtain rfl : k = i := by
    by_contra hn
    obtain ⟨j, ⟨d, q1, -, q2⟩, ⟨d', q3, -, q4⟩, q5⟩ := (h3.and (h4.and (G.chosen.ne hn))).exists
    cases q1.symm.trans q3
    exact q5 (ring_unique q4 q2)
  have T := P495.sideDomains_twoSides (H.sphere.loops k).1.1 (H.sphere.loops k).1.2
  have hmiss : p₀ ∉ closure (sideDomain (occurrenceLoop k) false) := fun h => (h2 h).2 hp₀
  have htr : p₀ ∉ (occurrenceLoop k).trace := fun h => hmiss (T.clA h)
  have hroot : ∀ s : Bool, a ≠ S48.sideAddress s [] := by
    rintro s rfl
    refine htr (central_trace G ?_ hp₀)
    refine Eventually.frequently ?_
    filter_upwards [h3, H.fine.full (S48.sideAddress s [])] with j ⟨d, q1, _, q2⟩ ⟨d', q3, q4⟩
    cases (show finiteCaller (x.primary.finite j ω) (S48.sideAddress s []) = some d' from q3).symm.trans q1
    exact ring_unique q2 (root_ringed (H.bit j) s q1 q4)
  have hN : Node (x.primary.limit ω).tree a := ⟨hroot false, hroot true, v, hv, hpos⟩
  have hb : b = false := by
    by_contra hb
    obtain rfl : b = true := by simpa using hb
    have h6 := outside_at H.fine H.bit H.fill H.labels H.spatial H.sphere H.central hN.1 hN.2.1 hv hpos
    have h7 : p₀ ∈ sideDomain (occurrenceLoop k) true := by
      have : p₀ ∈ sideDomain (occurrenceLoop k) false ∪ sideDomain (occurrenceLoop k) true := by rw [T.union]; exact htr
      exact this.resolve_left fun h => hmiss (subset_closure h)
    refine disjoint_left.1 h6 (interior_maximal (by rw [h5]; exact subset_closure) T.openB h7) ?_
    obtain ⟨-, -, -, -, -, ⟨ζ, hζ1, hζ2⟩, -⟩ := H.spatial
    refine mem_iInter.2 fun n => Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨j, hj, ⟨d, q1, -, q2⟩, ⟨o, q3, q4⟩⟩ := ((eventually_ge_atTop n).and (h3.and (near_limit hζ2 hp₀ hε))).exists
    rw [trace_loopOf, (hζ1 j).2] at q3
    exact ⟨o, mem_iUnion₂.2 ⟨j, hj, image_mono (central_outside q1 q2) q3⟩, by rwa [dist_comm]⟩
  subst hb
  refine ⟨a, hN, ?_, ?_⟩
  · rw [P1473.limit_core H a, h5]
    exact interior_maximal subset_closure T.openA h1
  · rw [P1473.limit_core H a, h5]
    exact h2.trans inter_subset_left

end CriticalFK.P1769
#print axioms CriticalFK.P1769.small_node
