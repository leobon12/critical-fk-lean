import CriticalFK.P1104Cuts
import CriticalFK.P1104Outline

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P1104
open S49 ST3 S44 P719 P889

/-- Restrict an enclosing occurrence at an occupied node to one child. -/
theorem next_cover {R : Reader} {x : Duo} (hg : CutsGood x)
    (hs : ∀ s σ v, bead s x σ = some v →
      SplitLoops (R.node s σ.length v.duo) (nodeLists s σ.length v)
        (R.piece s σ.length v))
    {G : SphereMap} (hc : ContinuousOn G (closure half))
    (hi : InjOn G (closure half)) (hm : MapsTo G (closure half) (closure disc))
    {s : Side} {σ : List ℕ} {v w : Node} (hv : bead s x σ = some v)
    {t : Side} {k : ℕ} (hn : P611.IsNext s σ.length v t k w)
    {z : Sph} (hz : z ∈ half) (hzero : G (w.chart z) = pt 0)
    {L : Loop} (hL : L.IsSimple) (h0 : S08.surroundsZero L)
    (i : Occurrence (R.node s σ.length v.duo))
    (he : L.trace = (G ∘ v.chart) '' (occurrenceLoop i).trace) :
    ∃ j : Occurrence (R.piece s σ.length v t k),
      L.trace = (G ∘ w.chart) '' (occurrenceLoop j).trace := by
  obtain ⟨hd, hw⟩ := hg s σ v hv
  have hp := P611.piece_of
    (x := S41.Cut.weld (v.duo.1, nodeLine s σ.length v.duo.2)
      (nodeLists s σ.length v)) hd hn.1
  have hvc := P468.bead_cont s x σ hv
  have hvm := P468.maps_closure_half hvc (P468.bead_charted s x σ hv).maps
  have hzp : ((nodeLists s σ.length v t).piece k).F z ∈
      ((nodeLists s σ.length v t).piece k).U := (hp.2 .left).1.1.1.2.2.1.mapsTo hz
  have hz0 : (G ∘ v.chart) (((nodeLists s σ.length v t).piece k).F z) = pt 0 := by
    simpa only [hn.2.2, Function.comp_apply] using hzero
  have h := restrict_piece hw hd (hs s σ v hv) (hc.comp hvc hvm)
    (hi.comp (bead_inj hg s σ hv) hvm) (hm.comp hvm) hn.1 hzp hz0 hL h0 i he
  simpa only [hn.2.2, Function.comp_assoc] using h

/-- An enclosing root occurrence follows every occupied bead on the marked path. -/
theorem bead_cover {R : Reader} {x : Duo} (hg : CutsGood x)
    (hs : ∀ s σ v, bead s x σ = some v →
      SplitLoops (R.node s σ.length v.duo) (nodeLists s σ.length v)
        (R.piece s σ.length v))
    {G : SphereMap} (hc : ContinuousOn G (closure half))
    (hi : InjOn G (closure half)) (hm : MapsTo G (closure half) (closure disc))
    {L : Loop} (hL : L.IsSimple) (h0 : S08.surroundsZero L)
    (i : Occurrence (R.disk x)) (he : L.trace = G '' (occurrenceLoop i).trace)
    (s : Side) (σ : List ℕ) {v : Node} (hv : bead s x σ = some v)
    {z : Sph} (hz : z ∈ half) (hzero : G (v.chart z) = pt 0) :
    ∃ j : Occurrence (R.node s σ.length v.duo),
      L.trace = (G ∘ v.chart) '' (occurrenceLoop j).trace := by
  induction σ generalizing v z with
  | nil =>
    simp only [bead, Option.some.injEq] at hv
    subst v
    exact ⟨i, he⟩
  | cons k σ ih =>
    rw [S49.bead_cons] at hv
    obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
    have hn : P611.IsNext s σ.length u (if σ.length = 0 then s else s.opp) k v := by
      simpa only [List.length_eq_zero_iff] using P611.isNext_map huv
    obtain ⟨hd, hw⟩ := hg s σ u hu
    have hp := P611.piece_of
      (x := S41.Cut.weld (u.duo.1, nodeLine s σ.length u.duo.2)
        (nodeLists s σ.length u)) hd hn.1
    have hzp := P468.piece_maps_half hp hz
    have hz0 : G (u.chart (((nodeLists s σ.length u
        (if σ.length = 0 then s else s.opp)).piece k).F z)) = pt 0 := by
      simpa only [hn.2.2, Function.comp_apply] using hzero
    obtain ⟨j, hj⟩ := ih hu hzp hz0
    have h := next_cover hg hs hc hi hm hu hn hz hzero hL h0 j hj
    rw [P611.node_next hn] at h
    exact h

/-- The final selected cell retains the enclosing occurrence, including its rim. -/
theorem cell_cover {R : Reader} {x : Duo} (hg : CutsGood x)
    (hs : ∀ s σ v, bead s x σ = some v →
      SplitLoops (R.node s σ.length v.duo) (nodeLists s σ.length v)
        (R.piece s σ.length v))
    {G : SphereMap} (hc : ContinuousOn G (closure half))
    (hi : InjOn G (closure half)) (hm : MapsTo G (closure half) (closure disc))
    {L : Loop} (hL : L.IsSimple) (h0 : S08.surroundsZero L)
    (i : Occurrence (R.disk x)) (he : L.trace = G '' (occurrenceLoop i).trace)
    {s : Side} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v)
    {z : Sph} (hz : z ∈ half) (hzero : G (v.chart z) = pt 0) :
    ∃ j : Occurrence (R.cell s σ.length v.duo),
      L.trace = (G ∘ v.chart) '' (occurrenceLoop j).trace := by
  obtain ⟨hσ, u, k, hu, huv⟩ := P468.cell_entry hv
  have hn : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.mp h)
  have hnext : P611.IsNext s σ.length u s k v := by
    apply P611.isNext_map
    simpa only [Node.piece, nodeLists, ite_eq_right hn] using huv
  obtain ⟨hd, hw⟩ := hg s σ u hu
  have hp := P611.piece_of
    (x := S41.Cut.weld (u.duo.1, nodeLine s σ.length u.duo.2)
      (nodeLists s σ.length u)) hd hnext.1
  have hzp := P468.piece_maps_half hp hz
  have hz0 : G (u.chart (((nodeLists s σ.length u s).piece k).F z)) = pt 0 := by
    simpa only [hnext.2.2, Function.comp_apply] using hzero
  obtain ⟨j, hj⟩ := bead_cover hg hs hc hi hm hL h0 i he s σ hu hzp hz0
  have h := next_cover hg hs hc hi hm hu hnext hz hzero hL h0 j hj
  rw [P611.cell_next hn hnext] at h
  exact h

/-- Area marking preserves the root, cut, and splitting events. -/
theorem cell_coverage : CellCoverage := by
  intro c1 c2 R hR
  filter_upwards [P607.mark_in_half, P607.ae_mark (cuts_good_ae c1 c2),
    P607.ae_mark hR.split, P607.ae_mark (P1000.geometry_root hR)]
    with p hp hg hs hgeom s σ hAt i hi
  obtain ⟨v, hv, z, hz, hez⟩ := hAt
  have hzhalf : pt z ∈ half := mem_image_of_mem pt hz
  have hzv := (P468.cell_charted hv).maps hzhalf
  have hfinite : v.chart (pt z) = pt p.2 := by
    obtain ⟨w, hw, hew⟩ := hzv
    rw [← hew]
    have hval : w = p.2 := by
      change value (v.chart (pt z)) = p.2 at hez
      rw [← hew] at hez
      exact hez
    rw [hval]
  have hzero : P612.diskChart p.2 hp (v.chart (pt z)) = pt 0 := by
    rw [hfinite, ← P612.rootChart_zero hp]
    exact (P612.diskChart p.2 hp).apply_symm_apply _
  have hmaps : MapsTo (P612.diskChart p.2 hp) (closure half) (closure disc) := by
    have hcl : P612.diskChart p.2 hp '' closure half = closure disc := by
      rw [(P612.diskChart p.2 hp).image_closure, P612.diskChart_half hp]
    exact fun w hw => hcl ▸ mem_image_of_mem _ hw
  obtain ⟨e, -, he⟩ := P1008.pull_equiv hp hgeom.1 hgeom.2
  obtain ⟨j, hj⟩ := cell_cover hg (fun s σ v hv => (hs s σ v hv).2)
    (P612.diskChart p.2 hp).continuous.continuousOn
    (P612.diskChart p.2 hp).injective.injOn hmaps hi.1 hi.2.2 (e i) (he i)
    hv hzhalf hzero
  exact ⟨hp, v, hv, j, by simpa only [image_comp] using hj⟩

end CriticalFK.P1104
#print axioms CriticalFK.P1104.cell_coverage
