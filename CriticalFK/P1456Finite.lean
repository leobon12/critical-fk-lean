import CriticalFK.P872Owner
import CriticalFK.P874Ring
import CriticalFK.I01DefsRetention

/-! P1456: numbers of flags of the pieces of one caller. The disk of the state before step `l` has `nf (St x n l)` flags;
a stop has these flags, a sweep has the difference of two such numbers, a bridge has none, a ring at most two for each
place of its word. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P1456
open I01 S03 P873 P872

/-- Number of flags in a set of darts. -/
def nf {x : PalmSample} (S : Darts x) : ℕ :=
  (Finset.univ.filter fun t : ST1.Flag (ST4.size x.1) => (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ S).card

/-- Number of flags in a cell. -/
def fc {x : PalmSample} (K : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)) : ℕ :=
  (Finset.univ.filter fun t : ST1.Flag (ST4.size x.1) =>
    range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ K).card

theorem area_eq {x : PalmSample} (P : ℝ) (a : MosaicPiece x) :
    a.area P = ENNReal.ofReal (pairAreaUnit P * fc a.cell / 2) := rfl

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem nf_mono {S S' : Darts x} (h : S ⊆ S') : nf S ≤ nf S' :=
  Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact h ht

theorem nf_union {S S' : Darts x} (h : Disjoint S S') : nf (S ∪ S') = nf S + nf S' := by
  unfold nf
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1; ext t; simp
  · exact Finset.disjoint_filter.2 fun t _ h1 h2 => Set.disjoint_left.mp h h1 h2

theorem nf_iUnion {ι : Type} (F : Finset ι) {S : ι → Darts x} (h : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (S i) (S j)) :
    nf (⋃ i ∈ F, S i) = ∑ i ∈ F, nf (S i) := by
  induction F using Finset.induction_on with
  | empty => simp [nf]
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert, nf_union, Finset.sum_insert ha,
      ih fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]
    exact Set.disjoint_iUnion₂_right.2 fun i hi => h a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
      (by rintro rfl; exact ha hi)

theorem fc_disk {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} (h : Exact D) : fc D.cell = nf (range D.dart) := by
  unfold nf fc
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h.good.inside_iff t

theorem nf_disk {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} (h : Exact D) (hi : Function.Injective D.dart) :
    nf (range D.dart) = 2 * diskVolume D.filling.2 := by
  rw [← fc_disk h]; exact h.good.card_inside hi

section caller
variable (hc : mosaicCaller x n = some c)
include hc

theorem st_state {l : ℕ} {z} (hz : mosaicState x n l = some z) : Exact z.disk ∧ St x n l = range z.disk.dart := by
  refine ⟨(state_anti hc (Nat.zero_le l) (P874.requestState_zero hc) hz).1, ?_⟩
  ext d
  exact ⟨fun ⟨w, hw, hd⟩ => by cases hz.symm.trans hw; exact hd, fun hd => ⟨z, hz, hd⟩⟩

/-- Flags of a step, seen in the cells which it adds to a sweep. -/
theorem at_cover {l : ℕ} {e z} (he : (mosaicTrace x n)[l]? = some e) (hz : mosaicState x n l = some z) {t}
    (ht : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ At x n l) :
    range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ e.child.cell ∪ exposedOperation x.2.1 z e := by
  obtain ⟨z', hz', hv, hx, -, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨w, e', hw, he', h1, h2⟩ := ht
  cases hz.symm.trans hw
  cases he.symm.trans he'
  obtain ⟨g1, -, g3⟩ := P874.event_cover hx.good hv
  rcases g3 t h1 with h | h | ⟨⟨s, runs, hs⟩, h⟩
  · exact ((g1.inside_iff t).2 h).trans subset_union_left
  · exact absurd h h2
  · refine h.trans (subset_union_of_subset_right ?_ _)
    unfold exposedOperation
    rw [hs]
    exact subset_union_left

theorem st_split {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) : St x n l = At x n l ∪ St x n (l + 1) := by
  obtain ⟨z, hz, -, -, hs, h1⟩ := step_data hc he
  ext d
  constructor
  · rintro ⟨w, hw, hd⟩
    by_cases h : d ∈ range e.after.disk.dart
    · exact .inr ⟨_, h1, h⟩
    · exact .inl ⟨w, e, hw, he, hd, h⟩
  · rintro (h | ⟨w, hw, hd⟩)
    · exact at_sub l h
    · cases h1.symm.trans hw
      exact ⟨z, hz, hs.after hd⟩

theorem trace_some {r : ℕ} (h : (mosaicState x n r).isSome) {l : ℕ} (hl : l < r) : ∃ e, (mosaicTrace x n)[l]? = some e := by
  rw [P874.requestState_eq hc, P874.stateAt, ite_eq_right (by omega), Option.isSome_map] at h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  have := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

theorem st_between {l r : ℕ} (hlr : l ≤ r) (h : (mosaicState x n r).isSome) : St x n l = Between x n l r ∪ St x n r := by
  induction hlr using Nat.decreasingInduction with
  | self =>
    have : Between x n r r = ∅ := by ext d; simp [Between]; intros; omega
    rw [this, empty_union]
  | of_succ k hk ih =>
    obtain ⟨e, he⟩ := trace_some hc h hk
    rw [st_split hc he, ih, ← union_assoc]
    congr 1
    ext d
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨k, le_rfl, hk, h⟩
      · exact ⟨i, by omega, h2, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact .inl h3
      · exact .inr ⟨i, h1, h2, h3⟩

/-- **A stop** has the flags of its state. -/
theorem terminal_flags {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {t : MosaicTime}
    (h : (mosaicState x n (requestStep x P q m n t)).isSome) :
    fc (readMosaicPiece x P q m i (.terminal n t)).cell = nf (St x n (requestStep x P q m n t)) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, h2⟩ := st_state hc hz
  have : (readMosaicPiece x P q m i (.terminal n t)).cell = z.disk.cell := by
    change ((mosaicState x n (requestStep x P q m n t)).map (·.disk.cell)).getD ∅ = _
    rw [hz]; rfl
  rw [this, h2, fc_disk h1]

/-- **A sweep** has the flags which are lost between its two states. -/
theorem sweep_flags {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {t v : MosaicTime}
    (hlr : requestStep x P q m n t ≤ requestStep x P q m n v)
    (h : (mosaicState x n (requestStep x P q m n v)).isSome) :
    fc (readMosaicPiece x P q m i (.sweep n t v)).cell + nf (St x n (requestStep x P q m n v)) =
      nf (St x n (requestStep x P q m n t)) := by
  rw [st_between hc hlr h, nf_union]
  · congr 1
    unfold fc nf
    congr 1; ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ht
      exact sweep_own hc P q m i t v (.inr ⟨t', ht, rfl⟩)
    · rintro ⟨l, h1, h2, h3⟩
      obtain ⟨z, e, hz, he, -⟩ := id h3
      exact (at_cover hc he hz h3).trans (sweep_covers hc P q m i t v h1 h2 he hz)
  · refine Set.disjoint_left.mpr ?_
    rintro d ⟨l, -, h2, h3⟩ h4
    exact Set.disjoint_left.mp (at_st hc h2) h3 h4

theorem st_anti {l r : ℕ} (h : l ≤ r) : St x n r ⊆ St x n l := by
  intro d hd
  have hs : (mosaicState x n r).isSome := by obtain ⟨z, hz, -⟩ := id hd; rw [hz]; rfl
  rw [st_between hc h hs]; exact .inr hd

/-- **The children at steps after `l` fit into the state before step `l`, the others outside of it.** -/
theorem children_bounds {ι : Type} (F : Finset ι) (s : ι → ℕ) (C : ι → EmbeddedDisk (ST1.representative x.2.1.1.1))
    (he : ∀ i ∈ F, ∃ e, (mosaicTrace x n)[s i]? = some e ∧ e.child = C i) (hs : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → s i ≠ s j)
    (l : ℕ) :
    ((∀ i ∈ F, l ≤ s i) → ∑ i ∈ F, nf (range (C i).dart) ≤ nf (St x n l)) ∧
    ((∀ i ∈ F, s i < l) → nf (St x n l) + ∑ i ∈ F, nf (range (C i).dart) ≤ nf (range c.disk.dart)) := by
  have h1 : ∀ i ∈ F, range (C i).dart ⊆ At x n (s i) := fun i hi => by
    obtain ⟨e, h2, h3⟩ := he i hi
    rw [← h3]; exact child_at hc h2
  have hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (range (C i).dart) (range (C j).dart) := fun i hi j hj hij =>
    (at_disj hc (hs i hi j hj hij)).mono (h1 i hi) (h1 j hj)
  have h0 : ∀ k, St x n k ⊆ range c.disk.dart := fun k => by
    refine (st_sub hc k).trans ?_
    intro d hd; simpa [nameDarts, hc] using hd
  constructor
  · intro h
    rw [← nf_iUnion F hd]
    exact nf_mono (iUnion₂_subset fun i hi => ((h1 i hi).trans (at_sub _)).trans (st_anti hc (h i hi)))
  · intro h
    rw [← nf_iUnion F hd, ← nf_union]
    · exact nf_mono (union_subset (h0 l) (iUnion₂_subset fun i hi => ((h1 i hi).trans (at_sub _)).trans (h0 _)))
    · exact Set.disjoint_iUnion₂_right.2 fun i hi => ((at_st hc (h i hi)).mono_left (h1 i hi)).symm

end caller

/-- **A slice of a ring** has at most two flags for each place. -/
theorem slice_flags (r : RingPanel (ST1.representative x.2.1.1.1)) (lo hi : ℕ) :
    fc (r.slice lo hi) ≤ 2 * ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).length := by
  have e : ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).length =
      (Finset.univ.filter fun i : Fin r.length => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext i; simp
  rw [e, mul_comm]
  let f : Fin r.length → Finset (ST1.Flag (ST4.size x.1)) := fun i =>
    ((r.flag i).map fun u => ({u, seam (ST1.representative x.2.1.1.1) u} : Finset _)).getD ∅
  refine (Finset.card_le_card (t := (Finset.univ.filter fun i : Fin r.length =>
    lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).biUnion f) fun t ht => ?_).trans
      (Finset.card_biUnion_le_card_mul _ _ 2 fun i _ => ?_)
  · have h1 := (Finset.mem_filter.mp ht).2 ⟨P874.centre, rfl⟩
    obtain ⟨t1, ⟨i, a1, a2, u, hu, htu⟩, q, hq⟩ := mem_iUnion₂.mp h1
    obtain rfl := (P874.centre_flag hq.symm).2
    refine Finset.mem_biUnion.2 ⟨i, by simp [a1, a2], ?_⟩
    simp only [f, hu, Option.map_some, Option.getD_some, Finset.mem_insert, Finset.mem_singleton]
    exact P874.triangle_flags htu.symm
  · simp only [f]
    cases r.flag i with
    | none => simp
    | some u => exact Finset.card_le_two

theorem edge_flags (z : PeelState (ST1.representative x.2.1.1.1)) : fc (activeEdgeTrace z) = 0 := by
  unfold fc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun t _ h => P874.edge_centre (h ⟨P874.centre, rfl⟩)

theorem empty_flags : fc (∅ : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)) = 0 := by
  unfold fc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun t _ h => h ⟨P874.centre, rfl⟩

/-- Places of the ring of a face step. -/
theorem face_length {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    {s runs} (hs : e.step = .face s runs) : (facePanel x.2.1 z e).length ≤ runs.length + runs.sum := by
  rcases e with ⟨st, ins, C, E⟩
  dsimp only at hs
  subst hs
  simp only [facePanel]
  by_cases h : ∃ e, FacePanelIdentification x.2.1 z s runs C E.disk e
  · rw [dite_eq_left h]
    have h1 := P491.runWord_count s runs
    have := List.count_add_count_not (runWord s runs) true
    simp only [Bool.not_true] at this
    change (runWord s runs).length ≤ _
    omega
  · rw [dite_eq_right h]; exact Nat.zero_le _

end CriticalFK.P1456
