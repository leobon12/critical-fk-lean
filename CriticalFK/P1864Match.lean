import CriticalFK.P1864All
import CriticalFK.P1864Chart
import CriticalFK.P801Assembly

/-! P1864: two tours with the same loops and the same bits on the sides of the loops: the plates of a common caller are equal
up to the constant (`plates_same`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 S11 P214 P223 P227 P231 K13 P1832 P1853

/-- The region contains the pole exactly if the domain is not bounded. -/
theorem pole_iff {q : QuantumChart} {D : Window} (h : Tame q D) : pole ∈ q.embed '' IGBlueprint.D ↔ ¬Bornology.IsBounded (points D) := by
  constructor
  · rintro ⟨z, hz, e⟩ hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    have hK : IsClosed (pt '' Metric.closedBall (0 : ℂ) M) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have h1 : ∀ᶠ w in 𝓝 z, q.embed w ∉ pt '' Metric.closedBall (0 : ℂ) M :=
      q.continuous_embed.continuousAt.eventually (hK.isOpen_compl.mem_nhds (by
        rw [e]; rintro ⟨u, -, hu⟩; exact OnePoint.coe_ne_infty u hu))
    have h2 : ∀ᶠ w in 𝓝 z, w ∈ IGBlueprint.D := Metric.isOpen_ball.mem_nhds hz
    obtain ⟨w, ⟨hw1, hw2⟩, hne⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ({z}ᶜ : Set ℂ) ∈ 𝓝[≠] z)).exists
    have h3 : q.embed w ≠ pole := fun h0 => hne (h.fits.2 (D_cB hw2) (D_cB hz) (h0.trans e.symm))
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 h3
    exact hw1 ⟨u, hM (h.fits.mem_iff.1 ⟨w, hw2, hu.symm⟩), hu⟩
  · intro hb
    by_contra hn
    refine hb ?_
    have hK : IsClosed (q.embed '' cB) := ((by rw [cB_eq]; exact isCompact_closedBall _ _ : IsCompact cB).image q.continuous_embed).isClosed
    have hp : (OnePoint.infty : Sph) ∉ q.embed '' cB := by
      rintro ⟨z, hz, e⟩
      rw [cB_eq, mem_closedBall_zero_iff] at hz
      rcases hz.lt_or_eq with h2 | h2
      · exact hn ⟨z, mem_D.2 h2, e⟩
      · exact h.rim z h2 e
    refine ((OnePoint.isClosed_iff_of_notMem hp).1 hK).2.isBounded.subset fun z hz => ?_
    obtain ⟨w, hw, e⟩ := h.fits.mem_iff.2 hz
    exact ⟨w, D_cB hw, e⟩

/-- The domain determines the region. -/
theorem region_of {q q' : QuantumChart} {D : Window} (h : Tame q D) (h' : Tame q' D) : q.embed '' IGBlueprint.D = q'.embed '' IGBlueprint.D := by
  ext x
  cases x using OnePoint.rec with
  | infty => exact (pole_iff h).trans (pole_iff h').symm
  | coe z => exact h.fits.mem_iff.trans h'.fits.mem_iff.symm

/-- Equal collections: equal loops. -/
theorem same_walls {S T : WallSystem} (hS : ValidSystem false S) (hT : ValidSystem false T) (e : unmarked S = unmarked T) {V : Wall} (hV : Occurs S V) :
    ∃ V', Occurs T V' ∧ V'.loop = V.loop := by
  have h1 := P203.valid_enumerates_unmarked hS
  have h2 := P203.valid_enumerates_unmarked hT
  obtain ⟨n, hn⟩ := hV
  have hd : 0 < V.loop.diameter :=
    Metric.diam_pos (P209.simple_trace_nontrivial (P202.valid_of hS ⟨n, hn⟩).1) (P170.trace_isClosed _).isCompact.isBounded
  have h3 : (0 : ℕ∞) < {n | ∃ W, S n = some W ∧ W.loop = V.loop}.encard := encard_pos.2 ⟨n, V, hn, rfl⟩
  rw [← h1 ⟨V.loop, hd⟩, e, h2 ⟨V.loop, hd⟩] at h3
  obtain ⟨m, W, hW, hl⟩ := encard_pos.1 h3
  exact ⟨W, ⟨m, hW⟩, hl⟩

theorem side_match {V V' : Wall} (h : V.Valid) (h' : V'.Valid) (e : V'.loop = V.loop) (u : Side) : ∃ u', V'.side u' = V.side u := by
  obtain ⟨x, hx⟩ := (P209.sides h u).connA.nonempty
  have hxl : x ∉ V'.loop.trace := fun h1 => (P202.side_disj h u).le_bot ⟨hx, e ▸ h1⟩
  obtain ⟨u', hu⟩ : ∃ u', x ∈ V'.side u' := by
    rcases ((P209.sides h' .left).union ▸ hxl : x ∈ V'.side .left ∪ V'.side Side.left.opp) with h1 | h1
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  refine ⟨u', Subset.antisymm ?_ ?_⟩
  · exact P202.sub_side h (P209.sides h' u').connA.isPreconnected (e ▸ P202.side_disj h' u') ⟨x, hu, hx⟩
  · exact P202.sub_side h' (P209.sides h u).connA.isPreconnected (e ▸ P202.side_disj h u) ⟨x, hx, hu⟩

section
variable {r r' : Tour} (h : Seen r) (h' : Seen r')
include h h'

/-- The sides inside a window are the same. -/
theorem inD_same (e : unmarked (walls false (signs r)) = unmarked (walls false (signs r'))) {D : Window} {V : Wall} {u : Side} (hV : InD (signs r) D V u) :
    ∃ V' u', InD (signs r') D V' u' ∧ points (sideWindow V' u') = points (sideWindow V u) := by
  obtain ⟨V', h1, h2⟩ := same_walls (h.nice.valid false) (h'.nice.valid false) e hV.1
  have v := P202.valid_of (h.nice.valid false) hV.1
  have v' := P202.valid_of (h'.nice.valid false) h1
  obtain ⟨u', hu⟩ := side_match v v' h2 u
  have hs : points (sideWindow V' u') = points (sideWindow V u) := by
    rw [P209.points_sideWindow v, P209.points_sideWindow v', hu]
  exact ⟨V', u', ⟨h1, hs ▸ hV.2.1, hs ▸ hV.2.2⟩, hs⟩

/-- **The plates of a common caller are equal up to the constant.** -/
theorem plates_same (e : unmarked (walls false (signs r)) = unmarked (walls false (signs r'))) (hS : SameSides r r') {n n' : ℕ}
    (hn : Met r.2.1 n) (hn' : Met r'.2.1 n') (hD : (caller r'.2.1 n').node.domain = (caller r.2.1 n).node.domain) :
    ∀ z ∈ points (caller r.2.1 n).node.domain, (z ∈ (nodeLayer r n).trace ↔ z ∈ (nodeLayer r' n').trace) ∧
      (z ∉ (nodeLayer r n).trace →
        layerMean (caller r.2.1 n).node.domain (nodeLayer r n) z - (caller r.2.1 n).node.mean * heightGap =
        layerMean (caller r'.2.1 n').node.domain (nodeLayer r' n') z - (caller r'.2.1 n').node.mean * heightGap) := by
  obtain ⟨p, s⟩ := plate_met h hn
  obtain ⟨p', s'⟩ := plate_met h' hn'
  rw [hD] at p' s' ⊢
  intro z hz
  have fwd : z ∉ (nodeLayer r n).trace → z ∉ (nodeLayer r' n').trace := fun h0 => by
    obtain ⟨V, u, a, b, -⟩ := p.val z hz h0
    obtain ⟨V', u', a', b'⟩ := inD_same h h' e a
    exact p'.off V' u' a' z (b' ▸ b)
  have bwd : z ∉ (nodeLayer r' n').trace → z ∉ (nodeLayer r n).trace := fun h0 => by
    obtain ⟨V, u, a, b, -⟩ := p'.val z hz h0
    obtain ⟨V', u', a', b'⟩ := inD_same h' h e.symm a
    exact p.off V' u' a' z (b' ▸ b)
  refine ⟨⟨fun h1 => by_contra fun h2 => bwd h2 h1, fun h1 => by_contra fun h2 => fwd h2 h1⟩, fun h0 => ?_⟩
  obtain ⟨V, u, a, b, m, l⟩ := p.val z hz h0
  obtain ⟨V₁, u₁, a₁, b₁, m₁, l₁⟩ := p'.val z hz (fwd h0)
  have hs : points (sideWindow V u) = points (sideWindow V₁ u₁) := by
    refine Subset.antisymm ?_ ?_
    · obtain ⟨V', u', a', b'⟩ := inD_same h h' e a
      rw [← b']; exact m₁ V' u' a' (b' ▸ b)
    · obtain ⟨V', u', a', b'⟩ := inD_same h' h e.symm a₁
      rw [← b']; exact m V' u' a' (b' ▸ b₁)
  obtain ⟨k, k1, k2, k3, k4⟩ := s V u a
  obtain ⟨j, j1, j2, j3, j4⟩ := s' V₁ u₁ a₁
  have hdom : (caller r'.2.1 j).node.domain = (caller r.2.1 k).node.domain := by
    rw [j2, k2]; exact TopologicalSpace.Opens.ext hs.symm
  have hc : SameCaller r r' k j := ⟨k1, j1, region_of (h.tame k k1) (hdom ▸ h'.tame j j1), by rw [k3, j3]⟩
  have hu := hS k j hc k3
  rw [k4, j4] at hu
  have hu : u = u₁ := by cases u <;> cases u₁ <;> first | rfl | exact absurd hu (by decide)
  rw [l, l₁, hu]
  unfold lift2; ring
end

end CriticalFK.P1864
