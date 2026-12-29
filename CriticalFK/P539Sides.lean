import CriticalFK.P539Volume
import CriticalFK.P191Disjoint
import CriticalFK.P192Jordan

/-! P539: the marks 0 and 2 are on opposite sides of the central loop of the finite maps, from some size on, if and
only if they are in the limit. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

theorem side_unique {η : Loop} (hs : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) {p : ST3.Sphere} {b c : Bool}
    (hb : p ∈ S08.sideDomain η b) : p ∈ S08.sideDomain η c ↔ b = c := by
  refine ⟨fun hc => ?_, fun h => h ▸ hb⟩
  have hd := (P495.sideDomains_twoSides hs hi).disj
  cases b <;> cases c
  · rfl
  · exact (hd.le_bot ⟨hb, hc⟩).elim
  · exact (hd.le_bot ⟨hc, hb⟩).elim
  · rfl

theorem side_exists {η : Loop} (hs : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) {p : ST3.Sphere}
    (hp : p ∉ η.trace) : ∃ b, p ∈ S08.sideDomain η b := by
  rcases (P495.sideDomains_twoSides hs hi).union.ge hp with h | h
  exacts [⟨_, h⟩, ⟨_, h⟩]

theorem corner_off {n : ℕ+} (M : ST1.Decorated n) (L : ST1.Interface M.1.val M.2) (u : ST1.Flag n) :
    ST1.flagInclusion M.1.val u (ST1.triangleCorner 0) ∉ ST1.interfaceTrace M.1.val M.2 L := by
  rintro ⟨t, ht, s, he⟩
  have h1 := P84.glue_lift M (Q := fun q => P84.comp M q.1 = L ∧ P191.OnSegment M q.1 q.2)
    (fun u p i hp hq => P191.segment_step M L u p i hp hq) (Quotient.exact he)
  have h2 := (h1.mpr ⟨ht, P191.onSegment_point M t s⟩).2
  unfold P191.OnSegment at h2
  split_ifs at h2 <;> simp [ST1.triangleCorner] at h2

/-- The blue side of the central loop, seen in a placement, is one of the two sides. -/
theorem blue_side {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {η : ParametrizedLoop}
    (h : Function.Injective η ∧ range η = H '' ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val
      (ST1.representative (markOf z).1.2.1).2 (markOf z).2.1)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ (loopOf η).trace) :
    ∃ c, H '' S03.blueSide (ST1.representative (markedLoop z).map) (markedLoop z).loop = S08.sideDomain (loopOf η) c := by
  have hs : (loopOf η).IsSimple := ⟨η, rfl, h.1⟩
  have h2 := P495.sideDomains_twoSides hs hi
  set M := ST1.representative (markedLoop z).map
  set L := (markedLoop z).loop
  have hx : ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0) ∈ (ST1.interfaceTrace M.1.val M.2 L)ᶜ :=
    corner_off M L _
  have hT : (loopOf η).trace = H '' ST1.interfaceTrace M.1.val M.2 L := (trace_loopOf η).trans h.2
  have h3 : H '' S03.blueSide M L = connectedComponentIn (loopOf η).traceᶜ
      (H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0))) :=
    (H.image_connectedComponentIn hx).trans (congrArg (fun T => connectedComponentIn T
      (H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0))))
        ((image_compl_eq H.bijective).trans (congrArg compl hT.symm)))
  have h4 : H (ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0)) ∉ (loopOf η).trace := by
    rw [hT]; exact fun h5 => hx ((H.injective.mem_set_image).1 h5)
  obtain ⟨c, hc⟩ := side_exists hs hi h4
  refine ⟨c, h3.trans ?_⟩
  cases c
  · exact h2.compA hc
  · exact h2.symm.compA hc

theorem ends_limit {z : ℕ → PalmSample} {S : SphereMarked} (hS : S.2.2 = false) (hs : S.2.1.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ S.2.1.trace) (h0 : S.1.2 0 ∉ S.2.1.trace) (h2 : S.1.2 2 ∉ S.2.1.trace)
    {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere} {η : ℕ → ParametrizedLoop}
    (h : ∀ j, Function.Injective (η j) ∧ range (η j) = H j '' ST1.interfaceTrace
      (ST1.representative (markOf (z j)).1.2.1).1.val (ST1.representative (markOf (z j)).1.2.1).2 (markOf (z j)).2.1)
    (hl : Tendsto (fun j => dLoop (loopOf (η j)) S.2.1) atTop (𝓝 0))
    (hm : ∀ k : Fin 3, Tendsto (fun j => H j ((z j).2.1.1.2.val k)) atTop (𝓝 (S.1.2 k))) :
    ∀ᶠ j in atTop, (OppositeEnds (z j) ↔ OrdinaryEnds S) := by
  have hl' : Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1) := tendsto_iff_dist_tendsto_zero.2 hl
  have hinf : ∀ᶠ j in atTop, (OnePoint.infty : ST3.Sphere) ∉ (loopOf (η j)).trace :=
    hl'.eventually (P191.trace_open_plane.mem_nhds hi)
  have side (k : Fin 3) {b : Bool} (hb : S.1.2 k ∈ S08.sideDomain S.2.1 b) :
      ∀ᶠ j in atTop, H j ((z j).2.1.1.2.val k) ∈ S08.sideDomain (loopOf (η j)) b := by
    let g : ℕ → P192.JordanLoop := fun j => if h3 : (OnePoint.infty : ST3.Sphere) ∉ (loopOf (η j)).trace then
      ⟨loopOf (η j), ⟨η j, rfl, (h j).1⟩, h3⟩ else ⟨S.2.1, hs, hi⟩
    have hg : ∀ᶠ j in atTop, loopOf (η j) = (g j).1 := by
      filter_upwards [hinf] with j h3
      simp only [g, dite_eq_left h3]
    have h4 : Tendsto g atTop (𝓝 ⟨S.2.1, hs, hi⟩) := tendsto_subtype_rng.2 (hl'.congr' hg)
    have h5 := (h4.prodMk_nhds (hm k)).eventually ((P192.isOpen_jordan_side b).mem_nhds hb)
    filter_upwards [h5, hg] with j h6 h7
    rw [h7]; exact h6
  obtain ⟨b0, hb0⟩ := side_exists hs hi h0
  obtain ⟨b2, hb2⟩ := side_exists hs hi h2
  filter_upwards [hinf, side 0 hb0, side 2 hb2] with j h3 h4 h5
  obtain ⟨c, hc⟩ := blue_side (h j) h3
  have hsj : (loopOf (η j)).IsSimple := ⟨η j, rfl, (h j).1⟩
  have e (k : Fin 3) : (z j).2.1.1.2.val k ∈ S03.blueSide (ST1.representative (markedLoop (z j)).map) (markedLoop (z j)).loop ↔
      H j ((z j).2.1.1.2.val k) ∈ S08.sideDomain (loopOf (η j)) c := by
    rw [← hc]; exact ((H j).injective.mem_set_image).symm
  have e1 : OrdinaryEnds S ↔ b0 ≠ b2 := by
    unfold OrdinaryEnds
    rw [side_unique hs hi hb0, side_unique hs hi hb0, side_unique hs hi hb2, side_unique hs hi hb2]
    cases b0 <;> cases b2 <;> simp [hS]
  have e2 : OppositeEnds (z j) ↔ ((b0 = c ∧ ¬ b2 = c) ∨ (b2 = c ∧ ¬ b0 = c)) := by
    change ((_ ∈ S03.blueSide _ _ ∧ _ ∉ S03.blueSide _ _) ∨ _) ↔ _
    rw [← side_unique hsj h3 h4, ← side_unique hsj h3 h5]
    exact or_congr (and_congr (e 0) (not_congr (e 2))) (and_congr (e 2) (not_congr (e 0)))
  rw [e1, e2]
  cases b0 <;> cases b2 <;> cases c <;> simp

end CriticalFK.P539
