import CriticalFK.P2092Total
import CriticalFK.P1987Main

/-! P2092: the blueprints B_i of the charts and the blueprints of the keys: all clauses of `Tracks` but the strips and the rests. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)

/-- Charts with their blueprints, keys, and the common lists of pieces. -/
structure Scene (c : FiniteChartCode) (Q Q' : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (K : ℕ → RawChartKey c) (s : ChartScales)
    (σ : ℕ → F14.Side) (β : S12.Address → S12.Address) (L : S12.Address → List ℕ) (ι : S12.Address → ℕ) (B : ℕ → Blueprint) (W : ℕ → Views) : Prop where
  tan : Tandem c Q Q' M X K s
  site : ∀ i, Site c (Q i) (M i) (X i) σ β L
  legal : ∀ i, Legal c (B i) (W i)
  drawn : ∀ i, Drawn c (Q i) (M i) (X i) (Q i) (keyOf c (Q i) (M i) (X i)) (B i)
  roots : β [] = [] ∧ β [0] = [0]
  birth : ∀ i, ∀ a ∈ callers c, poolBirth (X i) a = β a
  view : ∀ i, ∀ a ∈ callers c, (W i).birth a = β a
  index : ∀ i a, readsTarget c a → targetPoolIndex (X i) a = some (ι a)

theorem le_markMax {c : FiniteChartCode} {b n} (h : (b, n) ∈ c.key.marks) : n ≤ markMax c :=
  List.le_sum_of_mem (List.mem_map.2 ⟨(b, n), h, rfl⟩)

variable {c : FiniteChartCode} {Q Q' : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {K : ℕ → RawChartKey c} {s : ChartScales}
variable {σ : ℕ → F14.Side} {β : S12.Address → S12.Address} {L : S12.Address → List ℕ} {ι : S12.Address → ℕ} {B : ℕ → Blueprint} {W : ℕ → Views}

/-- The blueprints of the keys. -/
abbrev twins (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (K : ℕ → RawChartKey c) (σ : ℕ → F14.Side) (β : S12.Address → S12.Address)
    (L : S12.Address → List ℕ) (i : ℕ) : Blueprint := twin c (Q i) (M i) (X i) (K i) σ β L

/-- The group of the caller b. -/
abbrev grp (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (K : ℕ → RawChartKey c) (b : S12.Address) : Set Pair :=
  Group c (P1986.ins c (Q 0) (M 0) (X 0) b) (mineOf c Q M X) K

namespace Scene
variable (H : Scene c Q Q' M X K s σ β L ι B W)
include H

omit H in
theorem mid_mem {j : ℕ} (h : j ∈ midRing c) : ∃ r, (requests c)[j]? = some r ∧ r.isChunk = true ∧ j ∈ P865.centrals (requests c) := by
  obtain ⟨t, u, h1⟩ := (Finset.mem_filter.1 h).2
  exact ⟨_, h1, rfl, P865.mem_centrals.2 ⟨t, u, h1⟩⟩

theorem ring_fit : ∀ᶠ i in atTop, RingDrawn c (Q i) (M i) (X i) (K i) (midRing c) (twins c Q M X K σ β L i).runs :=
  H.tan.fit.mono fun i F => (ring_drawn (H.site i).sep F (mid_apart (H.site i).draft)).1

theorem ring : Tied (grp c Q M X K []) (fun i => (B i).runs.length) fun i => (twins c Q M X K σ β L i).runs.length := by
  refine H.tan.ring_out _ (midRing c) (fun j hj => ?_) (H.ring_fit.mono fun i hi => ⟨(H.drawn i).middle.length, hi.length⟩)
  obtain ⟨r, h1, h2, -⟩ := mid_mem hj
  exact ⟨r, h1, h2, by rw [P1986.ins_nil]; exact notMem_empty _⟩

theorem ring' : Tied (grp c Q M X K [0]) (fun i => (B i).runs.sum) fun i => (twins c Q M X K σ β L i).runs.sum := by
  refine H.tan.ring_in _ (midRing c) (fun j hj => ?_) (H.ring_fit.mono fun i hi =>
    ⟨ring_total (mid_apart (H.site i).draft) (H.drawn i).middle, ring_total (mid_apart (H.site i).draft) hi⟩)
  obtain ⟨r, h1, h2, h3⟩ := mid_mem hj
  exact ⟨r, h1, h2, by rw [P1986.ins_red]; exact ⟨j, h3, rfl⟩⟩

/-- A caller without a reading request has no pieces. -/
theorem no_pieces {a : S12.Address} (ha : a ∈ callers c) (hn : ¬ readsTarget c a) : L a = [] := by
  by_contra h
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨r, h1, h2, h3, -⟩ := ((H.site 0).row a ha).kind j hj
  refine hn ⟨r, List.mem_of_getElem? h1, h2, ?_, ?_⟩
  · rintro rfl; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h3
  · rintro t u rfl; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h3

theorem no_steps {a : S12.Address} (ha : a ∈ callers c) (hn : ¬ readsTarget c a) (i : ℕ) : ((B i).sheet a).steps = [] := by
  have h := H.no_pieces ha hn
  have h1 := (((H.site i).row a ha).stop.2 (keyOf c (Q i) (M i) (X i)))
  rw [h] at h1
  exact List.length_eq_zero_iff.1 (((H.drawn i).length a ha).trans h1)

theorem idle : ∀ a ∈ callers c, ¬ readsTarget c a → ∀ᶠ i in atTop, ((B i).sheet a).steps = [] ∧ ((twins c Q M X K σ β L i).sheet a).steps = [] :=
  fun a ha hn => .of_forall fun i => ⟨H.no_steps ha hn i, by
    change (L a).flatMap _ = []
    rw [H.no_pieces ha hn]; rfl⟩

theorem births {a : S12.Address} (ha : a ∈ callers c) : β a ∈ callers c ∧ β (β a) = β a := by
  have h := (flow_of (H.legal 0)).birth_self _ a rfl ha
  rw [H.view 0 a ha] at h
  rw [H.view 0 _ h.1] at h; exact h

theorem heir_up {a : S12.Address} (ha : a ∈ callers c) (h : β a ≠ a) : a ≠ [] ∧ a ≠ [0] ∧ β a = β a.dropLast ∧ a.dropLast ∈ callers c := by
  obtain ⟨h1, h2, h3, h4⟩ := (flow_of (H.legal 0)).up ha (by rw [H.view 0 a ha]; exact h)
  rw [H.view 0 a ha, H.view 0 _ h4] at h3
  exact ⟨h1, h2, h3, h4⟩

theorem parent_reads {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : readsTarget c b.dropLast := by
  by_contra hn
  exact (flow_of (H.legal 0)).steps_ne hb h1 h2 (H.no_steps (P1596.drop_mem hb h1 h2) hn 0)

/-- The birth of a reader is a reader. -/
theorem reader_birth : ∀ (n : ℕ) (a : S12.Address), a.length = n → readsTarget c a → readsTarget c (β a) := by
  intro n
  induction n with
  | zero =>
    intro a ha hr
    obtain rfl := List.length_eq_zero_iff.1 ha
    rwa [H.roots.1]
  | succ n ih =>
    intro a ha hr
    by_cases h : β a = a
    · rwa [h]
    · obtain ⟨h1, h2, h3, h4⟩ := H.heir_up (reads_mem hr) h
      rw [h3]
      exact ih _ (by simp [ha]) (H.parent_reads (reads_mem hr) h1 h2)

theorem source_mark {a : S12.Address} (hr : readsTarget c a) : (β a, 0) ∈ c.key.marks := by
  have := P1923.birth_mark (H.tan.real 0) hr
  rwa [H.birth 0 a (reads_mem hr)] at this
theorem entry_mark {a : S12.Address} (hr : readsTarget c a) : (β a, ι a + 1) ∈ c.key.marks := by
  have := index_mark (H.site 0).code hr (H.index 0 a hr)
  rwa [H.birth 0 a (reads_mem hr)] at this

theorem heir_own {a : S12.Address} (ha : a ∈ callers c) (h : β a ≠ a) (i : ℕ) : ((B i).sheet a).source = 0 :=
  (((H.legal i).own a ha).2.2 (by rw [H.view i a ha]; exact h)).1

theorem source : ∀ a ∈ callers c, readsTarget c a → Tied (grp c Q M X K (β a)) (fun i => ((B i).sheet a).source) fun i => ((twins c Q M X K σ β L i).sheet a).source := by
  intro a ha hr
  have D := H.tan.duo (P1986.ins c (Q 0) (M 0) (X 0) (β a))
  by_cases h : β a = a
  · have hm := H.source_mark hr
    rw [h] at hm
    refine D.congr _ (D.nat_mem (H.tan.mark_tied _ hm)) _ (.of_forall fun i => ?_) (.of_forall fun i => ?_)
    · simp only
      rw [Int.toNat_of_nonneg (own_mark H.tan.nodup hm)]; exact ((H.drawn i).source a hm).symm
    · simp only [twins, twin, h, hr, and_self, ite_true]
  · refine D.congr _ (D.const 0) _ (.of_forall fun i => ?_) (.of_forall fun i => ?_)
    · simp only [H.heir_own ha h i]; rfl
    · simp [twins, twin, h]

omit H in
theorem still : ∀ a ∈ callers c, ¬ readsTarget c a → ∀ᶠ i in atTop, ((twins c Q M X K σ β L i).sheet a).source = 0 :=
  fun a _ hn => .of_forall fun i => by simp [twins, twin, hn]

omit H in
theorem heir : ∀ a ∈ callers c, β a ≠ a → ∀ᶠ i in atTop, ((twins c Q M X K σ β L i).sheet a).source = 0 ∧ ((twins c Q M X K σ β L i).sheet a).list = [] :=
  fun a _ hn => .of_forall fun i => by simp [twins, twin, hn]

omit H in
theorem list_get {b : S12.Address} {i j v : ℕ} (h : ((twins c Q M X K σ β L i).sheet b).list[j]? = some v) : v = 0 ∨ β b = b ∧ (b, j + 1) ∈ c.key.marks := by
  simp only [twins, twin] at h
  split_ifs at h with h1
  · rw [List.getElem?_map] at h
    obtain ⟨j', h2, h3⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h4, rfl⟩ := List.getElem?_eq_some_iff.1 h2
    rw [List.getElem_range] at h3
    split_ifs at h3 with h5
    · exact .inr ⟨h1, h5⟩
    · exact .inl h3.symm
  · simp at h

omit H in
theorem list_mark {b : S12.Address} (hb : β b = b) {j : ℕ} (h : (b, j + 1) ∈ c.key.marks) (i : ℕ) :
    ((twins c Q M X K σ β L i).sheet b).list[j]? = some (val c (K i) (.freshMark (Encodable.encode b) (j + 1))).toNat := by
  have h1 : j < markMax c := le_markMax h
  simp only [twins, twin, ite_eq_left hb]
  rw [List.getElem?_map, List.getElem?_range h1, Option.map_some, ite_eq_left h]

theorem entry : ∀ a ∈ callers c, readsTarget c a → ∃ v v' : ℕ → ℕ, Tied (grp c Q M X K (β a)) v v' ∧
    ∀ᶠ i in atTop, ((B i).sheet (β a)).list[ι a]? = some (v i) ∧ ((twins c Q M X K σ β L i).sheet (β a)).list[ι a]? = some (v' i) := by
  intro a ha hr
  have hm := H.entry_mark hr
  refine ⟨_, _, (H.tan.duo (P1986.ins c (Q 0) (M 0) (X 0) (β a))).nat_mem (H.tan.mark_tied _ hm), .of_forall fun i => ⟨?_, list_mark (H.births ha).2 hm i⟩⟩
  obtain ⟨v, h1, h2⟩ := (H.drawn i).entry _ _ hm
  rw [h1, ← h2]; rfl

theorem blank : ∀ b ∈ callers c, ∀ᶠ i in atTop, ∀ j v : ℕ, ((twins c Q M X K σ β L i).sheet b).list[j]? = some v →
    v = 0 ∨ ∃ a ∈ callers c, readsTarget c a ∧ β a = b ∧ ι a = j := by
  intro b _
  refine .of_forall fun i j v h => (list_get h).imp id fun ⟨_, h2⟩ => ?_
  obtain ⟨a, ha, hr, h3, h4⟩ := P1598.mark_source (H.tan.real 0) h2
  rcases h4 with h4 | ⟨n, h4, h5⟩
  · simp at h4
  · rw [H.index 0 a hr, Option.some.injEq] at h4
    simp only at h3 h5
    exact ⟨a, ha, hr, by rw [← H.birth 0 a ha]; exact h3.symm, by omega⟩

theorem fill : ∀ a ∈ callers c, ∀ᶠ i in atTop, ∀ (t : ℕ) (e : F14.Step × S08.Filling), ((twins c Q M X K σ β L i).sheet a).steps[t]? = some e →
    if t ∈ enteredOf c (twins c Q M X K σ β L i) a then e.2 = ⟨0, S03.pointDisk⟩ else e.2.1 = e.1.child :=
  fun _ ha => H.tan.fit.mono fun i F => (H.site i).fill_all F ha

end Scene
end CriticalFK.P2092
