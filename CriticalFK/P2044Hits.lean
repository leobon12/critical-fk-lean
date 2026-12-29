import CriticalFK.P1856Defs
import CriticalFK.P1994Borel
import CriticalFK.K14Pieces

/-! P2044: the tiles of the actual scenes are Borel in sample and marks: "all tiles are small" and "the block covers Z" are Borel events at every size. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2044
open I01 P1856

/-- The chart g followed by the inverse of w ↦ z + a w. -/
def view (C : Case) (ω : C.Ω) : ST1.Sphere ≃ₜ ST1.Sphere := (gaugeMap C.g (C.x.sphere ω).1).trans C.move.symm

theorem drawing_image (C : Case) (j : ℕ) (ω : C.Ω) (A) : C.drawing j ω '' A = view C ω '' (C.x.primary.placement ω j '' A) := by
  rw [image_image]; rfl

/-- Compact sets with Borel hit events, seen in the chart of a case, have Borel hit events for open sets. -/
theorem view_open (C : Case) (hs : Measurable C.x.sphere) {K : C.Ω × MosaicMarks → Set ST1.Sphere}
    (h1 : ∀ B, IsCompact B → MeasurableSet {s | (K s ∩ B).Nonempty}) {O : Set ST1.Sphere} (hO : IsOpen O) :
    MeasurableSet {s | (view C s.1 '' K s ∩ O).Nonempty} := by
  have h2 : Measurable fun s => P591.placesOf (K s) := by
    refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
    obtain ⟨F,hF,hF',hFU,-⟩ := (P591.ballUnion_open i).exists_iUnion_isClosed
    have he : (fun s => P591.placesOf (K s) i) ⁻¹' {true} = ⋃ n, {s | (K s ∩ F n).Nonempty} := by
      ext z
      simp only [mem_preimage, P591.placesOf, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq]
      rw [← hFU, inter_iUnion, nonempty_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun n => h1 _ (hF n).isCompact
  have h3 : Measurable fun s : C.Ω × MosaicMarks => P591.placesOf (gaugeMap C.g (C.x.sphere s.1).1 '' K s) := by
    have he : (fun s : C.Ω × MosaicMarks => P591.placesOf (gaugeMap C.g (C.x.sphere s.1).1 '' K s)) =
        fun s => P591.gaugeRead C.g ((C.x.sphere s.1).1,P591.placesOf (K s)) := funext fun s => P591.gaugeRead_eq _ _ _
    rw [he]
    exact (P591.gaugeRead_measurable C.g).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk h2)
  have hO' : IsOpen (C.move.symm ⁻¹' O) := hO.preimage C.move.symm.continuous
  have h4 : {s | (view C s.1 '' K s ∩ O).Nonempty} =
      ⋃ i, ⋃ (_ : ballUnion i ⊆ C.move.symm ⁻¹' O), {s | P591.placesOf (gaugeMap C.g (C.x.sphere s.1).1 '' K s) i = true} := by
    ext s
    have h5 : view C s.1 '' K s = C.move.symm '' (gaugeMap C.g (C.x.sphere s.1).1 '' K s) := by
      rw [image_image]; rfl
    simp only [mem_ofPred_eq, mem_iUnion, h5, P591.placesOf, decide_eq_true_eq]
    constructor
    · rintro ⟨-, ⟨y, hy, rfl⟩, hz⟩
      obtain ⟨i, h6, h7⟩ := P591.exists_ballUnion isCompact_singleton hO' (singleton_subset_iff.2 hz)
      exact ⟨i, h7, y, hy, h6 rfl⟩
    · rintro ⟨i, hi, y, hy, h6⟩
      exact ⟨_, ⟨y, hy, rfl⟩, hi h6⟩
  rw [h4]
  exact .iUnion fun i => .iUnion fun _ => ((measurable_pi_apply i).comp h3) (measurableSet_singleton true)

/-- The same for compact sets. -/
theorem view_compact (C : Case) (hs : Measurable C.x.sphere) {K : C.Ω × MosaicMarks → Set ST1.Sphere} (hK : ∀ s, IsCompact (K s))
    (h1 : ∀ B, IsCompact B → MeasurableSet {s | (K s ∩ B).Nonempty}) {B : Set ST1.Sphere} (hB : IsCompact B) :
    MeasurableSet {s | (view C s.1 '' K s ∩ B).Nonempty} := by
  have h : {s | (view C s.1 '' K s ∩ B).Nonempty} = ⋂ i, ⋂ (_ : B ⊆ ballUnion i), {s | (view C s.1 '' K s ∩ ballUnion i).Nonempty} := by
    ext s
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h i hi => h.mono (inter_subset_inter_right _ hi), fun h => ?_⟩
    by_contra hn
    have hc : IsClosed (view C s.1 '' K s) := ((hK s).image (view C s.1).continuous).isClosed
    obtain ⟨i, h2, h3⟩ := P591.exists_ballUnion hB hc.isOpen_compl fun p hp hp' => hn ⟨p, hp', hp⟩
    obtain ⟨p, hp, hp'⟩ := h i h2
    exact h3 hp' hp
  rw [h]
  exact .iInter fun i => .iInter fun _ => view_open C hs h1 (P591.ballUnion_open i)

section
variable (C : Case) (j : ℕ)

/-- The flag number n of the map of size number j, placed on the sphere. -/
def flagAt (n : ℕ) (s : C.Ω × MosaicMarks) : Set ST1.Sphere :=
  C.x.primary.placement s.1 j '' P536.flagPart n (P536.codeAt C.x.primary j C.c.key.requests s)

/-- Flags which the block does not cover, placed. -/
def outAt (s : C.Ω × MosaicMarks) : Set ST1.Sphere :=
  C.x.primary.placement s.1 j '' P591.uncovered C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2

/-- The piece number i with its star, placed. -/
def pieceAt (i : ℕ) (s : C.Ω × MosaicMarks) : Set ST1.Sphere :=
  C.x.primary.placement s.1 j '' P591.pieceRegion C.c i (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2

theorem flagAt_hit (n : ℕ) {B : Set ST1.Sphere} (hB : IsCompact B) : MeasurableSet {s | (flagAt C j n s ∩ B).Nonempty} := by
  obtain ⟨hf, -, hc⟩ := P886.surface_borel C.kind C.x C.blocks.1
  exact P536.placed_hit C.x.primary j C.c.key.requests (hf j) (hc j).1 (P536.flagPart n) (P536.flagPart_compact n) hB

theorem outAt_hit {B : Set ST1.Sphere} (hB : IsCompact B) : MeasurableSet {s | (outAt C j s ∩ B).Nonempty} := by
  obtain ⟨hf, -, hc⟩ := P886.surface_borel C.kind C.x C.blocks.1
  have h := P536.placed_hit C.x.primary j C.c.key.requests (hf j) (hc j).1 (P1994.codeOut C.c C.b) (P1994.codeOut_compact C.c C.b) hB
  convert h using 4 with z
  exact congrArg (fun S => C.x.primary.placement z.1 j '' S ∩ B)
    (P1994.codeOut_eq C.c C.b (C.x.primary.finite j z.1) (C.x.primary.scale j) z.2).symm

theorem pieceAt_hit (i : ℕ) {B : Set ST1.Sphere} (hB : IsCompact B) : MeasurableSet {s | (pieceAt C j i s ∩ B).Nonempty} := by
  obtain ⟨hf, -, hc⟩ := P886.surface_borel C.kind C.x C.blocks.1
  have h := ((P536.cell_hits C.x.primary j C.c.key.requests (hf j) (hc j).1).union
    (P536.star_hits C.x.primary j C.c.key.requests (hf j) (hc j).1)) i B hB
  convert h using 4 with z
  refine congrArg (· ∩ B) ?_
  unfold pieceAt retainedCell retainedStar mosaicPieceAt P591.pieceRegion
  dsimp only
  cases (finiteMosaicPieces (C.x.primary.finite j z.1) (C.x.primary.scale j) C.c.key.requests z.2)[i]? with
  | none => simp only [Option.map_none, Option.getD_none, image_empty, union_self]
  | some p => exact image_union _ _ _

theorem outAt_compact (s : C.Ω × MosaicMarks) : IsCompact (outAt C j s) := by
  refine IsCompact.image ?_ (C.x.primary.placement s.1 j).continuous
  rw [← P1994.codeOut_eq]
  exact P1994.codeOut_compact C.c C.b _

theorem pieceAt_compact (i : ℕ) (s : C.Ω × MosaicMarks) : IsCompact (pieceAt C j i s) :=
  (P536.getD_compact _ _ fun p => (P536.cell_compact p).union (P536.star_compact p)).image (C.x.primary.placement s.1 j).continuous

theorem tile_eq (s : C.Ω × MosaicMarks) (t) : (C.scene j s).tile t = view C s.1 '' flagAt C j (Encodable.encode t) s := by
  refine (drawing_image C j s.1 _).trans (congrArg (fun A => view C s.1 '' (C.x.primary.placement s.1 j '' A)) ?_)
  exact (P536.flagPart_encode (P536.codeAt C.x.primary j C.c.key.requests s) t).symm

/-- A point of the flag number n lies in a tile. -/
theorem flag_tile {s : C.Ω × MosaicMarks} {n : ℕ} {p q} (hp : p ∈ view C s.1 '' flagAt C j n s) (hq : q ∈ view C s.1 '' flagAt C j n s) :
    ∃ t, p ∈ (C.scene j s).tile t ∧ q ∈ (C.scene j s).tile t := by
  obtain ⟨_, ⟨p', hp', rfl⟩, rfl⟩ := hp
  obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 hp'
  subst ht
  exact ⟨t, (tile_eq C j s t).ge ⟨_, ⟨p', hp', rfl⟩, rfl⟩, (tile_eq C j s t).ge hq⟩

theorem fine_iff (s : C.Ω × MosaicMarks) (η : ℝ) : (C.scene j s).Fine η ↔ ∀ (n : ℕ) (u v : RationalBall),
    (∀ p ∈ Metric.ball (rationalCenter u) (u.2.2 : ℝ), ∀ q ∈ Metric.ball (rationalCenter v) (v.2.2 : ℝ), η < dist p q) →
      ¬ ((view C s.1 '' flagAt C j n s ∩ Metric.ball (rationalCenter u) (u.2.2 : ℝ)).Nonempty ∧
        (view C s.1 '' flagAt C j n s ∩ Metric.ball (rationalCenter v) (v.2.2 : ℝ)).Nonempty) := by
  constructor
  · rintro h n u v huv ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩
    obtain ⟨t, h1, h2⟩ := flag_tile C j hp hq
    exact absurd (h t p h1 q h2) (not_le.2 (huv p hp' q hq'))
  · intro h t p hp q hq
    by_contra hn
    have hr : 0 < (dist p q - η) / 2 := by linarith [not_le.1 hn]
    obtain ⟨u, hu, hu'⟩ := P591.ball_basis Metric.isOpen_ball (Metric.mem_ball_self (x := p) hr)
    obtain ⟨v, hv, hv'⟩ := P591.ball_basis Metric.isOpen_ball (Metric.mem_ball_self (x := q) hr)
    rw [tile_eq] at hp hq
    refine h _ u v (fun p' hp' q' hq' => ?_) ⟨⟨p, hp, hu⟩, q, hq, hv⟩
    have h1 := Metric.mem_ball.1 (hu' hp')
    have h2 := Metric.mem_ball.1 (hv' hq')
    have h3 := dist_triangle4 p p' q' q
    rw [dist_comm p p'] at h3
    linarith

/-- **"All tiles are small" is Borel.** -/
theorem fine_measurable (η : ℝ) : MeasurableSet {s | (C.scene j s).Fine η} := by
  obtain ⟨-, hs, -⟩ := P886.surface_borel C.kind C.x C.blocks.1
  simp only [fine_iff, ofPred_forall]
  refine .iInter fun n => .iInter fun u => .iInter fun v => .iInter fun _ => ?_
  exact ((view_open C hs (fun B hB => flagAt_hit C j n hB) Metric.isOpen_ball).inter
    (view_open C hs (fun B hB => flagAt_hit C j n hB) Metric.isOpen_ball)).compl

theorem covers_iff (s : C.Ω × MosaicMarks) (Z : Set ℂ) : (C.scene j s).Covers Z ↔ ¬ (view C s.1 '' outAt C j s ∩ pt '' Z).Nonempty ∧
    ∀ i, i ∉ C.c.groups.getD C.b.val [] → ¬ (view C s.1 '' pieceAt C j i s ∩ pt '' Z).Nonempty := by
  refine and_congr ?_ ?_
  · constructor
    · rintro h ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hz⟩
      obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 hq
      exact ht (h t ⟨_, ⟨q, hqt, rfl⟩, hz⟩)
    · rintro h t ⟨_, ⟨q, hq, rfl⟩, hz⟩
      by_contra hn
      exact h ⟨_, ⟨_, ⟨q, mem_iUnion₂.2 ⟨t, hn, hq⟩, rfl⟩, rfl⟩, hz⟩
  · constructor
    · rintro h i hi ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hz⟩
      unfold P591.pieceRegion at hq
      cases hp : (finiteMosaicPieces (C.x.primary.finite j s.1) (C.x.primary.scale j) C.c.key.requests s.2)[i]? with
      | none => simp [hp] at hq
      | some p =>
        rw [hp] at hq
        exact hi (h i p hp ⟨_, ⟨q, hq, rfl⟩, hz⟩)
    · rintro h i p hp ⟨_, ⟨q, hq, rfl⟩, hz⟩
      by_contra hi
      refine h i hi ⟨_, ⟨_, ⟨q, ?_, rfl⟩, rfl⟩, hz⟩
      have hp' : (finiteMosaicPieces (C.x.primary.finite j s.1) (C.x.primary.scale j) C.c.key.requests s.2)[i]? = some p := hp
      unfold P591.pieceRegion
      rw [hp']
      exact hq

/-- **"The block covers Z" is Borel.** -/
theorem covers_measurable {Z : Set ℂ} (hZ : IsCompact Z) : MeasurableSet {s | (C.scene j s).Covers Z} := by
  obtain ⟨-, hs, -⟩ := P886.surface_borel C.kind C.x C.blocks.1
  have hB : IsCompact (pt '' Z : Set ST1.Sphere) := hZ.image OnePoint.continuous_coe
  simp only [covers_iff, ofPred_and, ofPred_forall]
  exact (view_compact C hs (outAt_compact C j) (fun B hB => outAt_hit C j hB) hB).compl.inter
    (.iInter fun i => .iInter fun _ => (view_compact C hs (pieceAt_compact C j i) (fun B hB => pieceAt_hit C j i hB) hB).compl)

end
end CriticalFK.P2044
