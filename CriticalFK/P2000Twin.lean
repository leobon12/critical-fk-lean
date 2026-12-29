import CriticalFK.P2004Rim
import CriticalFK.P1817Conf
import CriticalFK.P1315Conf

/-! P2000: two disks with matching flags (`Twin`), in two maps of possibly different size. If tw is true, the match is a reflection of the flags,
which exchanges the corners 0 and 2. Rims, stars, places, separation and walks correspond. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P2000
open I01 P1948 ST1

/-- The exchange of the sides 0 and 2, for a reflection. -/
def sw (tw : Bool) (i : Fin 3) : Fin 3 := if tw then Fin.rev i else i
/-- The reflection of the triangle, for a reflection. -/
def gt (tw : Bool) (p : Triangle) : Triangle := if tw then P1817.turn p else p

theorem gt_gt (tw : Bool) (p : Triangle) : gt tw (gt tw p) = p := by
  cases tw
  · rfl
  · exact P1817.turn_turn p

theorem sw_sw (tw : Bool) (i : Fin 3) : sw tw (sw tw i) = i := by
  cases tw
  · rfl
  · exact Fin.rev_rev i

theorem gt_bary (tw : Bool) (p : Triangle) (i : Fin 3) (h : barycentric p i = 0) : barycentric (gt tw p) (sw tw i) = 0 := by
  cases tw
  · exact h
  · obtain ⟨h0,h1,h2⟩ := P1817.turn_swaps p
    fin_cases i
    · exact h0 h
    · exact h1 h
    · exact h2 h

variable {k l : ℕ}

/-- The flags of D and the flags of E match, and φ carries the points. -/
structure Twin (x : FiniteSample k) (y : FiniteSample l) (tw : Bool) (D : EmbeddedDisk (representative x.1.1))
    (E : EmbeddedDisk (representative y.1.1)) where
  Q : ST1.Flag (ST4.size k) → ST1.Flag (ST4.size l)
  R : ST1.Flag (ST4.size l) → ST1.Flag (ST4.size k)
  φ : FlagSphere (representative x.1.1).1.val → FlagSphere (representative y.1.1).1.val
  ψ : FlagSphere (representative y.1.1).1.val → FlagSphere (representative x.1.1).1.val
  flag : ∀ t ∈ D.flags, Q t ∈ E.flags ∧ R (Q t) = t
  flag' : ∀ t ∈ E.flags, R t ∈ D.flags ∧ Q (R t) = t
  nb : ∀ t ∈ D.flags, ∀ i, across (representative x.1.1).1.val i t ∈ D.flags →
    Q (across (representative x.1.1).1.val i t) = across (representative y.1.1).1.val (sw tw i) (Q t)
  nb' : ∀ t ∈ E.flags, ∀ i, across (representative y.1.1).1.val i t ∈ E.flags →
    R (across (representative y.1.1).1.val i t) = across (representative x.1.1).1.val (sw tw i) (R t)
  map : ∀ t ∈ D.flags, ∀ p, φ (flagInclusion _ t p) = flagInclusion _ (Q t) (gt tw p)
  back : ∀ a ∈ D.cell, φ a ∈ E.cell ∧ ψ (φ a) = a
  back' : ∀ a ∈ E.cell, ψ a ∈ D.cell ∧ φ (ψ a) = a
  sub : inner x D ⊆ D.cell
  sub' : inner y E ⊆ E.cell

variable {x : FiniteSample k} {y : FiniteSample l} {tw : Bool} {D : EmbeddedDisk (representative x.1.1)} {E : EmbeddedDisk (representative y.1.1)}

theorem mem_inner {t} (ht : t ∈ D.flags) (p : Triangle) : flagInclusion _ t p ∈ inner x D := mem_biUnion ht (mem_range_self p)

namespace Twin

theorem map' (T : Twin x y tw D E) (t) (ht : t ∈ E.flags) (p : Triangle) : T.ψ (flagInclusion _ t p) = flagInclusion _ (T.R t) (gt tw p) := by
  have h1 := T.map (T.R t) (T.flag' t ht).1 (gt tw p)
  rw [gt_gt,(T.flag' t ht).2] at h1
  rw [← h1]
  exact (T.back _ (T.sub (mem_inner (T.flag' t ht).1 _))).2

def symm (T : Twin x y tw D E) : Twin y x tw E D := ⟨T.R,T.Q,T.ψ,T.φ,T.flag',T.flag,T.nb',T.nb,T.map',T.back',T.back,T.sub',T.sub⟩

variable (T : Twin x y tw D E)
include T

theorem inj : InjOn T.φ D.cell := fun a ha b hb h => by rw [← (T.back a ha).2,← (T.back b hb).2,h]

theorem ends {t} (ht : t ∈ D.flags) (i : Fin 3) :
    across (representative y.1.1).1.val (sw tw i) (T.Q t) ∈ E.flags ↔ across (representative x.1.1).1.val i t ∈ D.flags := by
  constructor
  · intro h
    have h1 := T.nb' _ (T.flag t ht).1 _ h
    rw [sw_sw,(T.flag t ht).2] at h1
    rw [← h1]; exact (T.flag' _ h).1
  · intro h
    rw [← T.nb t ht i h]; exact (T.flag _ h).1

theorem to_inner {a} (h : a ∈ inner x D) : T.φ a ∈ inner y E := by
  obtain ⟨t,ht,p,rfl⟩ := mem_iUnion₂.1 h
  rw [T.map t ht]; exact mem_inner (T.flag t ht).1 _

theorem to_rim {a} (h : a ∈ rim x D) : T.φ a ∈ rim y E := by
  obtain ⟨t,ht,i,hi,p,hp,rfl⟩ := h
  exact ⟨T.Q t,(T.flag t ht).1,sw tw i,fun h => hi ((T.ends ht i).1 h),gt tw p,gt_bary tw p i hp,T.map t ht p⟩

omit T in
theorem rim_inner {a} (h : a ∈ rim x D) : a ∈ inner x D := by
  obtain ⟨t,ht,i,-,p,-,rfl⟩ := h; exact mem_inner ht p

theorem rim_iff {a} (h : a ∈ D.cell) : T.φ a ∈ rim y E ↔ a ∈ rim x D :=
  ⟨fun h1 => by have := T.symm.to_rim h1; rwa [show T.symm.φ (T.φ a) = a from (T.back a h).2] at this,T.to_rim⟩

theorem to_room {a} (h : a ∈ inner x D \ rim x D) : T.φ a ∈ inner y E \ rim y E :=
  ⟨T.to_inner h.1,fun h1 => h.2 ((T.rim_iff (T.sub h.1)).1 h1)⟩

theorem back_image {A : Set _} (hA : A ⊆ D.cell) : T.ψ '' (T.φ '' A) = A := by
  rw [image_image]
  exact (image_congr fun a ha => (T.back a (hA ha)).2).trans (image_id' A)

theorem cell_image {A : Set _} (hA : A ⊆ D.cell) : T.φ '' A ⊆ E.cell := by
  rintro _ ⟨a,ha,rfl⟩; exact (T.back a (hA ha)).1

theorem to_touch {A : Set _} {a} (h : a ∈ touch x D A) : T.φ a ∈ touch y E (T.φ '' A) := by
  obtain ⟨t,⟨ht,b,⟨q,rfl⟩,hb⟩,p,rfl⟩ := mem_iUnion₂.1 h
  rw [T.map t ht]
  exact mem_biUnion (show T.Q t ∈ {t ∈ E.flags | (range (flagInclusion _ t) ∩ T.φ '' A).Nonempty} from
    ⟨(T.flag t ht).1,_,⟨gt tw q,rfl⟩,_,hb,T.map t ht q⟩) (mem_range_self _)

theorem touch_cell (A : Set _) : touch x D A ⊆ D.cell := fun a h => by
  obtain ⟨t,ht,p,rfl⟩ := mem_iUnion₂.1 h
  exact T.sub (mem_inner ht.1 p)

theorem touch_image {A : Set _} (hA : A ⊆ D.cell) : T.φ '' touch x D A = touch y E (T.φ '' A) := by
  refine Subset.antisymm (by rintro _ ⟨a,ha,rfl⟩; exact T.to_touch ha) fun b hb => ?_
  have h1 := T.symm.to_touch hb
  rw [show T.symm.φ '' (T.φ '' A) = A from T.back_image hA] at h1
  exact ⟨_,h1,(T.back' b (T.symm.touch_cell _ hb)).2⟩

theorem star_image {A : Set _} (hA : A ⊆ D.cell) : T.φ '' star x D A = star y E (T.φ '' A) := by
  unfold P1948.star
  rw [T.touch_image (T.touch_cell A),T.touch_image hA]

theorem star_iff {A : Set _} (hA : A ⊆ D.cell) {a} (ha : a ∈ D.cell) : T.φ a ∈ star y E (T.φ '' A) ↔ a ∈ star x D A := by
  rw [← T.star_image hA]
  exact T.inj.mem_image_iff (T.touch_cell _) ha

theorem cont : ContinuousOn T.φ (inner x D) := by
  have := P70.flagSphere_t2 (representative x.1.1).1.val
  unfold P1948.inner
  rw [biUnion_eq_iUnion]
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun t => P1315.range_closed t.1) fun t => ?_
  have hq : IsQuotientMap (rangeFactorization (flagInclusion (representative x.1.1).1.val t.1)) :=
    IsClosedMap.isQuotientMap (Continuous.isClosedMap ((P84.inclusion_continuous _ _).subtype_mk _)) ((P84.inclusion_continuous _ _).subtype_mk _)
      rangeFactorization_surjective
  rw [continuousOn_iff_continuous_domRestrict,hq.continuous_iff]
  have hg : Continuous (gt tw) := by
    cases tw
    · exact continuous_id
    · exact P1817.turn_continuous
  exact ((P84.inclusion_continuous (representative y.1.1).1.val (T.Q t.1)).comp hg).congr fun p => (T.map t.1 t.2 p).symm

theorem to_joined {P : Set _} (hP : P ⊆ D.cell) {a b} (h : JoinedIn (inner x D \ P) a b) :
    JoinedIn (inner y E \ T.φ '' P) (T.φ a) (T.φ b) := by
  refine (h.map (T.cont.mono sdiff_subset)).mono ?_
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨T.to_inner hc.1,fun h1 => hc.2 ((T.inj.mem_image_iff hP (T.sub hc.1)).1 h1)⟩

theorem joined_iff {P : Set _} (hP : P ⊆ D.cell) {a b} (ha : a ∈ D.cell) (hb : b ∈ D.cell) :
    JoinedIn (inner y E \ T.φ '' P) (T.φ a) (T.φ b) ↔ JoinedIn (inner x D \ P) a b := by
  refine ⟨fun h => ?_,T.to_joined hP⟩
  have h1 := T.symm.to_joined (T.cell_image hP) h
  rwa [show T.symm.φ '' (T.φ '' P) = P from T.back_image hP,show T.symm.φ (T.φ a) = a from (T.back a ha).2,
    show T.symm.φ (T.φ b) = b from (T.back b hb).2] at h1

theorem to_toRim {P : Set _} (hP : P ⊆ D.cell) {a} (h : ToRim x D P a) : ToRim y E (T.φ '' P) (T.φ a) := by
  obtain ⟨b,hb,h1⟩ := h
  exact ⟨T.φ b,T.to_rim hb,T.to_joined hP h1⟩

theorem toRim_iff {P : Set _} (hP : P ⊆ D.cell) {a} (ha : a ∈ D.cell) : ToRim y E (T.φ '' P) (T.φ a) ↔ ToRim x D P a := by
  refine ⟨fun h => ?_,T.to_toRim hP⟩
  have h1 := T.symm.to_toRim (T.cell_image hP) h
  rwa [show T.symm.φ '' (T.φ '' P) = P from T.back_image hP,show T.symm.φ (T.φ a) = a from (T.back a ha).2] at h1

/-! ### Walks -/

theorem edge {u : Bool} {t} (ht : t ∈ D.flags) {s : ℝ} (hs : s ≤ 1/2 ∨ across (representative x.1.1).1.val (endCorner u) t ∈ D.flags) :
    edgeAlong (x := y) (tw ^^ u) (T.Q t) s = T.φ (edgeAlong (x := x) u t s) := by
  have hh : ∀ s, halfEdge (tw ^^ u) s = gt tw (halfEdge u s) := by
    intro s
    cases tw
    · simp [gt]
    · cases u
      · refine Subtype.ext (Prod.ext rfl ?_)
        change (0:ℝ) = 1 - max 0 (min 1 s) - (1 - max 0 (min 1 s)); ring
      · refine Subtype.ext (Prod.ext rfl ?_)
        change 1 - max 0 (min 1 s) = 1 - max 0 (min 1 s) - 0; ring
  have he : endCorner (tw ^^ u) = sw tw (endCorner u) := by cases tw <;> cases u <;> rfl
  unfold edgeAlong
  split_ifs with h
  · rw [T.map t ht,hh]
  · have h1 := hs.resolve_left h
    rw [T.map _ h1,hh,he,T.nb t ht _ h1]

/-- The walk along the matching flags. -/
def walk (w : FlagWalk k) : FlagWalk l := (T.Q w.1,w.2.map T.Q)

theorem walk_good {u : Bool} {w : FlagWalk k} (h : w.Good x D u) : (T.walk w).Good y E (tw ^^ u) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have he : endCorner (tw ^^ u) = sw tw (endCorner u) := by cases tw <;> cases u <;> rfl
  refine ⟨(T.flag _ h1).1,?_,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.1 ht'
    refine ⟨(T.flag _ (h2 t ht).1).1,?_⟩
    rw [he]; exact (T.ends (h2 t ht).1 _).2 (h2 t ht).2
  · intro t' ht'
    change t' ∈ (w.2.map T.Q).head? at ht'
    rw [List.head?_map] at ht'
    obtain ⟨t,ht,rfl⟩ := Option.mem_map.1 ht'
    change edgeAlong _ (T.Q t) 0 = edgeAlong _ (T.Q w.1) 0
    rw [T.edge (h2 t (List.mem_of_mem_head? ht)).1 (.inl (by norm_num)),T.edge h1 (.inl (by norm_num)),h3 t ht]
  · intro i r r' hr hr'
    change (w.2.map T.Q)[i]? = some r at hr
    change (w.2.map T.Q)[i+1]? = some r' at hr'
    rw [List.getElem?_map] at hr hr'
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨t',ht',rfl⟩ := Option.map_eq_some_iff.1 hr'
    have g := h2 t (List.mem_of_getElem? ht)
    have g' := h2 t' (List.mem_of_getElem? ht')
    rw [T.edge g.1 (.inr g.2),T.edge g'.1 (.inr g'.2),h4 i t t' ht ht']

theorem walk_path {u : Bool} {w : FlagWalk k} (h : w.Good x D u) (s : ℝ) : (T.walk w).path y (tw ^^ u) s = T.φ (w.path x u s) := by
  obtain ⟨h1,h2,-,-⟩ := h
  unfold FlagWalk.path
  have e1 : (T.walk w).2 = w.2.map T.Q := rfl
  have e2 : (T.walk w).1 = T.Q w.1 := rfl
  rw [e1,e2,List.getLast?_map,List.getElem?_map,List.length_map]
  simp only [List.map_eq_nil_iff]
  split_ifs with h3 h4
  · exact T.edge h1 (.inl (by norm_num))
  · push Not at h3
    obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 h3.1)
    have g := h2 t (List.mem_of_getLast? ht)
    rw [ht]; exact T.edge g.1 (.inr g.2)
  · push Not at h3 h4
    have hl : 0 < w.2.length := List.length_pos_iff.2 h3.1
    have hi : ⌊s * w.2.length⌋₊ < w.2.length := by
      rw [Nat.floor_lt (by have := h3.2; positivity)]
      have : (0:ℝ) < w.2.length := by exact_mod_cast hl
      nlinarith
    have g := h2 _ (List.getElem_mem hi)
    rw [List.getElem?_eq_getElem hi]
    exact T.edge g.1 (.inr g.2)

end Twin
end CriticalFK.P2000
