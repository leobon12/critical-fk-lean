import CriticalFK.P536Pieces
import CriticalFK.P536Keys
import CriticalFK.P536Hit
import CriticalFK.P536Compact
import CriticalFK.P536Spatial

/-! P536: the finite retention at one size, read from Borel codes and hit events. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P536
open I01 P564

/-- The i-th cell (or star) of the code, a set of the flag sphere of its map. -/
def part (star : Bool) (i : ℕ) (d : Code) : Set (ST1.FlagSphere d.map.1.val) :=
  ((d.2.2.2[i]?).map fun p => if star then p.star else p.cell).getD ∅

theorem part_compact (s : Bool) (i : ℕ) (d : Code) : IsCompact (part s i d) := by
  refine getD_compact _ _ fun p => ?_
  cases s
  · exact cell_compact p
  · exact star_compact p

theorem part_codeOf (s : Bool) (P : ℝ) (h i : ℕ) (x : PalmSample) (m : MosaicMarks) :
    part s i (codeOf P h x m) =
      ((mosaicPieceAt x P h m i).map fun p => if s then p.star else p.cell).getD ∅ := by
  have he : (codeOf P h x m).2.2.2[i]? = (mosaicPieceAt x P h m i).map (toBase x) :=
    List.getElem?_map
  unfold part
  rw [he]
  cases mosaicPieceAt x P h m i with
  | none => rfl
  | some p =>
    cases s
    · exact cell_toBase x p (freshBit x p)
    · exact star_toBase x p (freshBit x p)

/-- The flag with a given number; empty when there is none. -/
def flagPart (n : ℕ) (d : Code) : Set (ST1.FlagSphere d.map.1.val) :=
  ⋃ t : ST1.Flag (ST4.size d.1), ⋃ (_ : Encodable.encode t = n),
    range (ST1.flagInclusion d.map.1.val t)

theorem flagPart_compact (n : ℕ) (d : Code) : IsCompact (flagPart n d) := by
  refine isCompact_iUnion fun t => ?_
  by_cases h : Encodable.encode t = n
  · simpa only [h, iUnion_true] using isCompact_range (flag_continuous d.map t)
  · simp [h]

theorem flagPart_encode (d : Code) (t : ST1.Flag (ST4.size d.1)) :
    flagPart (Encodable.encode t) d = range (ST1.flagInclusion d.map.1.val t) := by
  ext q
  simp only [flagPart, mem_iUnion, exists_prop, Encodable.encode_inj, exists_eq_left]

variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (j : ℕ) (h : ℕ)

def codeAt (z : Ω × MosaicMarks) : Code := codeOf (p.scale j) h (p.finite j z.1) z.2

variable (hf : Measurable (p.finite j))
include hf

theorem codeAt_measurable : Measurable (codeAt p j h) :=
  (codeOf_measurable (p.scale j) h).comp ((hf.comp measurable_fst).prodMk measurable_snd)

variable (hc : @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
  (fun ω => ⟨primaryCoordinate p ω j,(primaryCoordinate p ω j).continuous⟩))
include hc

/-- A compact part of the code, placed on the sphere, meets a fixed compact set. -/
theorem placed_hit (K : ∀ d : Code, Set (ST1.FlagSphere d.map.1.val))
    (hK : ∀ d, IsCompact (K d)) {C : Set ST1.Sphere} (hC : IsCompact C) :
    MeasurableSet {z : Ω × MosaicMarks |
      (p.placement z.1 j '' K (codeAt p j h z) ∩ C).Nonempty} :=
  hit_measurable p j hf hc (fun d : Code => d.1) (fun d => d.2.1) K hK Prod.fst measurable_fst
    (codeAt p j h) (codeAt_measurable p j h hf) (fun z => K (codeAt p j h z)) (fun _ => rfl) hC

omit hf hc in
theorem retainedCell_eq (i : ℕ) (z : Ω × MosaicMarks) :
    retainedCell p j z.1 h z.2 i = p.placement z.1 j '' part false i (codeAt p j h z) := by
  have := part_codeOf false (p.scale j) h i (p.finite j z.1) z.2
  refine Eq.trans ?_ (congrArg (fun K => p.placement z.1 j '' K) this).symm
  unfold retainedCell
  cases mosaicPieceAt (p.finite j z.1) (p.scale j) h z.2 i with
  | none => exact (image_empty _).symm
  | some a => rfl

omit hf hc in
theorem retainedStar_eq (i : ℕ) (z : Ω × MosaicMarks) :
    retainedStar p j z.1 h z.2 i = p.placement z.1 j '' part true i (codeAt p j h z) := by
  have := part_codeOf true (p.scale j) h i (p.finite j z.1) z.2
  refine Eq.trans ?_ (congrArg (fun K => p.placement z.1 j '' K) this).symm
  unfold retainedStar
  cases mosaicPieceAt (p.finite j z.1) (p.scale j) h z.2 i with
  | none => exact (image_empty _).symm
  | some a => rfl

theorem cell_hits : Hits fun i (z : Ω × MosaicMarks) => retainedCell p j z.1 h z.2 i := by
  intro i C hC
  simp only [retainedCell_eq]
  exact placed_hit p j h hf hc _ (part_compact false i) hC

theorem star_hits : Hits fun i (z : Ω × MosaicMarks) => retainedStar p j z.1 h z.2 i := by
  intro i C hC
  simp only [retainedStar_eq]
  exact placed_hit p j h hf hc _ (part_compact true i) hC

omit hf hc in
theorem piece_none {i : ℕ} (hi : (mosaicRequests h).length ≤ i) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) : mosaicPieceAt x P h m i = none := by
  unfold mosaicPieceAt finiteMosaicPieces
  exact List.getElem?_eq_none (by simpa using hi)

omit hf hc in
theorem cell_none {i : ℕ} (hi : (mosaicRequests h).length ≤ i) (z : Ω × MosaicMarks) :
    retainedCell p j z.1 h z.2 i = ∅ := by
  simp only [retainedCell, piece_none h hi, Option.map_none, Option.getD_none]

omit hf hc in
theorem star_none {i : ℕ} (hi : (mosaicRequests h).length ≤ i) (z : Ω × MosaicMarks) :
    retainedStar p j z.1 h z.2 i = ∅ := by
  simp only [retainedStar, piece_none h hi, Option.map_none, Option.getD_none]

variable {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated)

/-- The owners of the finitely many requested pieces. -/
def owners (z : Ω × MosaicMarks) (i : Fin (mosaicRequests h).length) : Option (Fin B) :=
  (finiteRetention p b j z.1 h z.2).assignment i

include hb in
theorem owners_measurable : Measurable (owners p j h b) :=
  measurable_pi_iff.2 fun i =>
    patch_measurable b hb ((cell_hits p j h hf hc).union (star_hits p j h hf hc)) i.val

omit hf hc in
theorem groups_congr {z z' : Ω × MosaicMarks} (ho : owners p j h b z = owners p j h b z') :
    retentionGroups p b j z.1 h z.2 = retentionGroups p b j z'.1 h z'.2 := by
  unfold retentionGroups
  refine List.map_congr_left fun a _ => List.filter_congr fun i hi => ?_
  have := congrFun ho ⟨i,List.mem_range.1 hi⟩
  simp only [owners] at this
  rw [this]

include hb in
theorem groups_measurable (G : List (List ℕ)) :
    MeasurableSet {z : Ω × MosaicMarks | retentionGroups p b j z.1 h z.2 = G} :=
  measurableSet_setOfPred.2 (measurable_fibres _ (owners_measurable p j h hf hc b hb)
    fun z z' ho => by rw [groups_congr p j h b ho])

include hb in
theorem finiteComplete_measurable :
    MeasurableSet {z : Ω × MosaicMarks | (finiteRetention p b j z.1 h z.2).Complete b} :=
  complete_measurable b hb ((cell_hits p j h hf hc).union (star_hits p j h hf hc))
    (fun z => finiteRetention p b j z.1 h z.2) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Coverage of a flag is a statement about the code and the owners. -/
def FlagCovered (n : ℕ) (a : Fin B) (d : Code)
    (o : Fin (mosaicRequests h).length → Option (Fin B)) : Prop :=
  flagPart n d ⊆ ⋃ i : Fin (mosaicRequests h).length, ⋃ (_ : o i = some a),
    part false i d ∪ part true i d

omit hf hc in
theorem region_eq (a : Fin B) (z : Ω × MosaicMarks) :
    retentionRegion (finiteRetention p b j z.1 h z.2) a = p.placement z.1 j ''
      ⋃ i : Fin (mosaicRequests h).length, ⋃ (_ : owners p j h b z i = some a),
        part false i (codeAt p j h z) ∪ part true i (codeAt p j h z) := by
  have hX (i : ℕ) : p.placement z.1 j ''
      (part false i (codeAt p j h z) ∪ part true i (codeAt p j h z)) =
        retainedCell p j z.1 h z.2 i ∪ retainedStar p j z.1 h z.2 i :=
    (image_union _ _ _).trans
      (congrArg₂ (· ∪ ·) (retainedCell_eq p j h i z).symm (retainedStar_eq p j h i z).symm)
  simp only [image_iUnion, hX]
  ext q
  simp only [retentionRegion, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i,hi,hq⟩
    have hl : i < (mosaicRequests h).length := by
      by_contra hn
      have h1 := cell_none p j h (not_lt.1 hn) z
      have h2 := star_none p j h (not_lt.1 hn) z
      change q ∈ retainedCell p j z.1 h z.2 i ∪ retainedStar p j z.1 h z.2 i at hq
      rw [h1, h2, union_empty] at hq
      exact hq
    exact ⟨⟨i,hl⟩,hi,hq⟩
  · rintro ⟨i,hi,hq⟩
    exact ⟨i.val,hi,hq⟩

omit hf hc in
theorem covered_iff (z : Ω × MosaicMarks) :
    finiteProtectionCovered p b j z.1 h z.2 ↔ ∀ (a : Fin B) (n : ℕ),
      (p.placement z.1 j '' flagPart n (codeAt p j h z) ∩ b.protection a).Nonempty →
        FlagCovered h n a (codeAt p j h z) (owners p j h b z) := by
  have hr (t : ST1.Flag (ST4.size (p.finite j z.1).1)) :
      range (fun q => p.placement z.1 j (ST1.flagInclusion
        (ST1.representative (p.finite j z.1).2.1.1.1).1.val t q)) =
      p.placement z.1 j '' flagPart (Encodable.encode t) (codeAt p j h z) := by
    refine Eq.trans ?_ (congrArg (fun K => p.placement z.1 j '' K)
      (flagPart_encode (codeAt p j h z) t)).symm
    exact range_comp _ _
  unfold finiteProtectionCovered
  simp only [hr, region_eq]
  refine forall_congr' fun a => ?_
  constructor
  · intro H n hn
    by_cases ht : ∃ t : ST1.Flag (ST4.size (p.finite j z.1).1), Encodable.encode t = n
    · obtain ⟨t,rfl⟩ := ht
      exact (image_subset_image_iff (p.placement z.1 j).injective).1 (H t hn)
    · have h0 : flagPart n (codeAt p j h z) = ∅ := by
        simp only [flagPart, iUnion_eq_empty]
        exact fun t he => (ht ⟨t,he⟩).elim
      intro q hq
      rw [h0] at hq
      exact hq.elim
  · exact fun H t ht => image_mono (H _ ht)

include hb in
theorem covered_measurable :
    MeasurableSet {z : Ω × MosaicMarks | finiteProtectionCovered p b j z.1 h z.2} := by
  simp only [covered_iff, ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun n =>
    (placed_hit p j h hf hc _ (flagPart_compact n) (hb.1 a).2.1).imp ?_
  have hg := (codeAt_measurable p j h hf).prodMk (owners_measurable p j h hf hc b hb)
  refine measurableSet_setOfPred.2 (measurable_fibres _ hg fun z z' he => ?_)
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact congrArg₂ (FlagCovered h n a) h1 h2

end CriticalFK.P536
