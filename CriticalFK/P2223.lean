import CriticalFK.P2223Face
import CriticalFK.P2223Central
import CriticalFK.P2178Plan

/-! P2223: **`P2178.Gap7`** (interfaces of slices). The rule of counting is h q = !q.2: a slice of a left ring is numbered with the fractions, one of a right ring against them. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2223
open I01 P1548 P2153 P2178
open P598 (nodeAt perimOf signOf kid)
open P1867 (RingRun)
open P2177 (Site)
open P2148 (tt Fine)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}

/-- What `Arcs` says of one interface, from `Seated`. -/
theorem arcs_of {b : Block Ω} {V : S12.Address → K13.Visit} (S : Site y b.ω b.u) (e : surfaceInput y b.ω = b.r.1.1) (G : Fine (tt b.r) V) {c : S12.Address} {ρ α β : ℝ} {R lo hi d} {q : BoundaryPort}
    (H : RingRun y.primary b.ω c (P2067.turned (surfaceInput y b.ω) c) ρ R) (h1 : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 α)) (h2 : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 β))
    (h0 : 0 ≤ α) (hlt : α < β) (hle : β ≤ 1) (K : Seated y b.ω R (b.face y q) lo hi d) {p : Prop} [Decidable p] (hp : p ↔ d = true) :
    b.Reach y q (ρ * (β - α)) ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < ρ * (β - α) → b.rim y q φ ψ = if p then arc b.r c (α + φ / ρ) (α + ψ / ρ) else arc b.r c (β - ψ / ρ) (β - φ / ρ) := by
  refine ⟨K.reach H h1 h2 hlt, fun φ ψ x0 x1 x2 => ?_⟩
  have T : P2067.Toured (surfaceInput y b.ω) b.r.2 V := e ▸ G.good.tour
  rw [rim_part, K.show_eq S.fit S.seen T H h1 h2 h0 hle x0 x1 x2, P2148.arc_eq G.good, P2148.arc_eq G.good, e]
  unfold span
  cases d
  · rw [ite_eq_right (by simp), ite_eq_right (fun h => by simpa using hp.1 h)]
  · rw [ite_eq_left rfl, ite_eq_left (hp.2 rfl)]

/-- **One good block.** -/
theorem arcs_block {b : Block Ω} {V : S12.Address → K13.Visit} (S : Site y b.ω b.u) (hc : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u) (e : surfaceInput y b.ω = b.r.1.1) (G : Fine (tt b.r) V)
    (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) : Arcs (fun q => !q.2) y b := by
  have hl : P1311.Legal y.primary b.ω b.u b.h := hc.mono fun j hj => hj.1.2.1
  intro p i P hs c α β nd hA hnd k hk
  have hP : Reads b.r.1.1 (mosaicRequests b.h) b.u i P := by
    obtain ⟨l1, h1⟩ := List.getElem?_eq_some_iff.1 hs.1
    obtain ⟨l2, h2⟩ := List.getElem?_eq_some_iff.1 hs.2
    rw [← h1, ← h2]
    exact (List.forall₂_iff_get.1 hR).2 p l1 l2
  have hv := P2036.nodeAt_inr hnd
  have ep := perim_eq hnd
  have hv' : (y.primary.limit b.ω).tree c = .inr nd := by rw [← e] at hv; exact hv
  have ep' : P594.perimOf ((y.primary.limit b.ω).tree c) = perimOf nd := by rw [← e] at ep; exact ep
  rcases hA with ⟨a, n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨A, ε, t, t', hr, hA, hn, k1, k2⟩ := hP
    have o := P2177.chunk_span hl hr (.inl ⟨_, _, rfl⟩) k1 k2
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    have hlt := (P2135.chunk_cuts h0).2.2.2.2.2
    rw [P2177.cut_pos k1, P2177.cut_pos k2] at hlt
    obtain ⟨R, lo, hi, H, l1, l2, K⟩ := chunk_seated S hl hr (e ▸ hA) (D := b.r.2) (V := V) (e ▸ G.good.tour) (e ▸ hn) hv'
    rw [P2177.cut_pos k1] at l1
    rw [P2177.cut_pos k2] at l2
    rw [ep'] at H
    refine arcs_of S e G H l1 l2 o.1 hlt o.2.2 (K k hk) ?_
    have hne : kid a n ≠ [] := by rw [show kid a n = P873.child a n from P1860.kid_child a n]; exact (P1696.child_ne a n).1
    simp only [hne, false_or]; rfl
  · obtain ⟨t, t', hr, k1, k2⟩ := hP
    have o := P2177.chunk_span hl hr (.inr rfl) k1 k2
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    have hlt := (P2135.central_cuts h0).2.2.2.2.2
    rw [P2177.cut_pos k1, P2177.cut_pos k2] at hlt
    obtain ⟨R, lo, hi, H, l1, l2, K⟩ := central_seated S hl hr
    rw [P2177.cut_pos k1] at l1
    rw [P2177.cut_pos k2] at l2
    rw [ep'] at H
    exact arcs_of S e G H l1 l2 o.1 hlt o.2.2 (K k hk) (by simp)

/-- **`P2178.Gap7`.** The hypotheses are the named steps of `P2178.Gap3_plan`. -/
theorem Gap7_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2178.Gap7 := by
  refine ⟨fun q => !q.2, fun Ω _ _ y hy q hq K W hK hKW => ?_⟩
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Site y ω u}, {r | ∃ V, Fine (tt r) V}, P2177.site_ae h1 h3 hy, P2148.fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
  rintro ω hω r ⟨V, hV⟩ e
  filter_upwards [hω] with u hu c J π ok
  obtain ⟨bound, hb⟩ := ok.1.1.2.1
  exact arcs_block (b := ⟨ω, r, u, c, J, π⟩) hu (hb.mono fun j hj => hj.2) e hV ok.2.2.1

end CriticalFK.P2223
#print axioms CriticalFK.P2223.Gap7_of
#check (CriticalFK.P2223.Gap7_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2178.Gap7)
