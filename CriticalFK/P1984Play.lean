import CriticalFK.P1984Born
import CriticalFK.P1984Jumps
import CriticalFK.P1984Frames
import CriticalFK.P1598Sizes
import CriticalFK.P1921Forth

/-! P1984: a map y which plays the exchanged blueprint of the chart x has the same moves, births, sources and entries (`play_kin`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item)
open P1980 (mapF lab)
open P1921 (ent)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {R : List ℕ} {I : S12.Address → ℕ → Item}
  {Z : S12.Address → Filling}

/-- A chart x with exchanged data, and a map y which plays it. -/
structure Game (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) (R : List ℕ) (I : S12.Address → ℕ → Item) (Z : S12.Address → Filling) : Prop where
  whole : H22.Whole c P m x
  bx : 0 < palmBlue x
  aim : P1920.Aimed c x
  swap : Swap c P m x R I Z
  plays : Plays (trim c x) (print c P m x R I Z) (views x) y

theorem slotNo_eq {d : FanCaller (ST1.representative x.2.1.1.1)} (h : 0 < d.originalRim.length) (hn : d.originalRim.Nodup) (j : ℕ) :
    slotNo x d j = some (((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0) := by
  unfold slotNo FanCaller.targetAt
  rw [P961.cyclicSlot_pos h]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
  have hlt := Nat.mod_lt ⌊targetSeed x.2.1.2 d.poolKey j * d.originalRim.length⌋₊ h
  rw [List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, hn.idxOf_getElem]

namespace Game
variable (G : Game c P m x y R I Z)
include G

theorem st : P1921.St c P m x := P1921.st_of G.whole
theorem runs : P1302.centralRuns y = R := G.plays.1
theorem blue : palmBlue y = palmBlue x := by rw [← P1598.central_length y, G.runs, G.swap.len]

theorem reader (h : readsTarget c a) : a ∈ callers (trim c x) :=
  (trim_callers G.whole).2 ⟨P1920.reads_mem h, fun hk => hk.2.2.1 h⟩

/-- A caller of the smaller chart. -/
theorem kept (ha : a ∈ callers (trim c x)) : ∃ d d', mosaicCaller x a = some d ∧ mosaicCaller y a = some d' ∧ d'.disk.filling.1 = d.disk.filling.1 ∧
    (d'.fresh = true → d'.sourceIndex = d.sourceIndex) ∧ stopStep c x P m a ≤ (mosaicTrace y a).length ∧
    (∀ t < stopStep c x P m a, ∀ e', (mosaicTrace y a)[t]? = some e' → e'.step = (I a t).1 ∧ (t ∉ entered (trim c x) x a → e'.child.filling = (I a t).2)) ∧
    (0 < stopStep c x P m a → ∀ e', (mosaicTrace y a)[stopStep c x P m a - 1]? = some e' → e'.after.pointedDisk.filling = Z a) ∧
    (stopStep c x P m a = 0 → d'.disk.filling = Z a) := by
  obtain ⟨d, hd⟩ := P1920.caller_some G.whole ((trim_callers G.whole).1 ha).1
  obtain ⟨d', hd', -, -, -, hc, -, -⟩ := G.plays.2 a ha
  rw [print_length, view_length hd, print_source hd] at hc
  have h1 := congrArg P1302.CallerCode.size hc
  have h2 := congrArg P1302.CallerCode.source hc
  have h3 := congrArg P1302.CallerCode.steps hc
  have h4 := congrArg P1302.CallerCode.rest hc
  dsimp only [P1302.codeOf] at h1 h2 h3 h4
  have ht := P1921.trace_eq hd'
  have hlen : stopStep c x P m a ≤ (mosaicTrace y a).length := by
    have := congrArg List.length h3
    rw [print_length, List.length_map, List.length_zipIdx, List.length_take] at this
    rw [ht]; omega
  refine ⟨d, d', hd, hd', h1, fun hf => ?_, hlen, fun t hlt e' he' => ?_, fun h0 e' he' => ?_, fun h0 => ?_⟩
  · simpa [hf] using h2
  · have := congrArg (·[t]?) h3
    rw [print_get hlt, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_take, ite_eq_left hlt, ← ht, he'] at this
    simp only [Option.map_some, zero_add, Option.some.injEq, Prod.mk.injEq] at this
    refine ⟨this.1, fun hn => ?_⟩
    have h5 := this.2
    rw [ite_eq_right hn, ite_eq_right (fun h => hn ((print_entered G.whole).1 h))] at h5
    exact h5
  · rw [← ht, List.getLast?_eq_getElem?, List.length_take, min_eq_left hlen, List.getElem?_take, ite_eq_left (by omega), he'] at h4
    exact h4
  · rw [h0, List.take_zero] at h4
    exact h4

theorem red : palmRed y = palmRed x := by
  obtain ⟨d, d', hd, hd', h, -⟩ := G.kept ((trim_callers G.whole).2 ⟨G.whole.2.2.2.2, fun h => h.2.1 rfl⟩)
  obtain ⟨p, hp, -, r⟩ := root_callers hd
  obtain ⟨p', hp', -, r'⟩ := root_callers hd'
  cases hd.symm.trans r
  cases hd'.symm.trans r'
  rw [← (P874.central_split x hp).2.2.1, ← (P874.central_split y hp').2.2.1]
  exact h

theorem birth (ha : a ∈ callers (trim c x)) : poolBirth y a = poolBirth x a := by
  obtain ⟨_, _, _, h, -⟩ := G.plays.2 a ha
  exact h

/-- The steps of the two maps. -/
theorem step (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) : ∃ e e', (mosaicTrace x a)[t]? = some e ∧ (mosaicTrace y a)[t]? = some e' ∧
    e'.step = (I a t).1 ∧ Alike e.step e'.step ∧ (t ∈ entered c x a → e'.step.child = e.step.child) := by
  have hr := P1920.step_reads G.whole (by omega : 0 < stopStep c x P m a)
  obtain ⟨d, d', hd, hd', -, -, h1, h2, -⟩ := G.kept (G.reader hr)
  have he : (mosaicTrace x a)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le (G.st.stop_le ha))
  have he' : (mosaicTrace y a)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le h1)
  obtain ⟨s1, s2, -⟩ := G.swap.step a ha t ht _ he
  have h3 := (h2 t ht _ he').1
  exact ⟨_, _, he, he', h3, h3 ▸ s1, fun h => h3 ▸ s2 h⟩

/-- All callers are born at the same steps, also those which are kept whole. -/
theorem born (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : childStep y b = childStep x b := by
  obtain ⟨l, d, e, q1, q2, -⟩ := kid_at G.whole hb h1 h2
  obtain ⟨f, κ, r, k1, k2, k3⟩ := (name_step h1 h2).1 q1
  rw [q1, name_step h1 h2]
  refine ⟨f, κ, r, k1, k2, ?_⟩
  rw [G.blue]
  refine jumps_prefix (N := stopStep c x P m b.dropLast) (fun t ht => ?_) q2 k3
  obtain ⟨e, e', j1, j2, j3, -⟩ := G.step (P1596.drop_mem hb h1 h2) ht
  exact ⟨_, _, by rw [List.getElem?_map, j1]; rfl, by rw [List.getElem?_map, j2]; rfl, j3 ▸ G.swap.name b hb h1 h2 f κ r k1 k2 t ht _ j1⟩

theorem caller (ha : a ∈ callers c) : ∃ d', mosaicCaller y a = some d' := by
  by_cases h : a ∈ callers (trim c x)
  · obtain ⟨_, d', _, hd', -⟩ := G.kept h
    exact ⟨d', hd'⟩
  · have h' : Kept c x a := by
      by_contra h'; exact h ((trim_callers G.whole).2 ⟨ha, h'⟩)
    obtain ⟨h1, h2, -⟩ := h'
    obtain ⟨l, d, e, q1, q2, -⟩ := kid_at G.whole ha h1 h2
    obtain ⟨_, d', _, hd', -⟩ := G.kept (G.reader (P1920.child_reads G.whole ha h1 h2))
    obtain ⟨_, e', -, he', -⟩ := G.step (P1596.drop_mem ha h1 h2) q2
    obtain ⟨s, hs⟩ := P1596.child_of h1 h2
    have hl := (G.born ha h1 h2).trans q1
    rw [hs] at hl ⊢
    exact ⟨_, caller_next hd' hl he'⟩

theorem half : Half c y where
  caller := fun a ha => G.caller ha
  up := (whole_half G.whole).up
  kid := fun b hb h1 h2 => by rw [G.born hb h1 h2]; exact (whole_half G.whole).kid b hb h1 h2
  inj := fun b hb b' hb' h1 h2 h1' h2' hp h => by
    rw [G.born hb h1 h2, G.born hb' h1' h2'] at h
    exact (whole_half G.whole).inj b hb b' hb' h1 h2 h1' h2' hp h

/-- **The two maps are alike.** -/
theorem kin : Kin c x y (stopStep c x P m) (H22.poolLen c x) where
  left := whole_half G.whole
  right := G.half
  bx := G.bx
  blue := G.blue
  red := G.red
  par := fun b hb h1 h2 => P1920.child_reads G.whole hb h1 h2
  born := fun b hb h1 h2 => G.born hb h1 h2
  low := fun b hb h1 h2 l hl => P1597.entered_lt (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, hl⟩)
  step := fun a ha t ht => by
    obtain ⟨e, e', h1, h2, -, h3, h4⟩ := G.step ha ht
    exact ⟨e, e', h1, h2, h3, h4⟩
  full := fun a ha d hd => by rw [P656.boundary_length]; exact P1920.size_pos G.whole ha hd
  src := fun a hr d d' hd hd' _ hf' => by
    obtain ⟨_, _, g, g', -, h, -⟩ := G.kept (G.reader hr)
    cases hd.symm.trans g
    cases hd'.symm.trans g'
    exact h hf'
  idx := fun a hr d d' hd hd' hf hf' hl j hj => by
    have ha := G.reader hr
    have hac := ((trim_callers G.whole).1 ha).1
    have hself : poolBirth x a = a := (fresh_birth G.bx hd).1 hf
    obtain ⟨_, g', -, -, -, -, h, -⟩ := G.plays.2 a ha
    cases hd'.symm.trans g'
    have h := h hf'
    rw [print_list hself, List.length_map, List.length_range] at h
    have h2 := congrArg (·[j]?) h
    unfold P1920.slotsOf at h2
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.map_some] at h2
    have h2 := Option.some.inj h2
    have hpos := rim_pos hd G.st hac G.whole
    have K := P1921.kin_of G.st _ rfl hac hd
    obtain ⟨D, bb, rfl⟩ := P1920.fresh_form hd' hf'
    have K' := P1921.kin_fresh D (P1647.mosaic_valid hd').1 bb
    rw [slotNo_eq (hl ▸ hpos) K'.nodup, slotNo_eq hpos K.nodup, h2]
    have := P1921.ent_eq G.st hac hd j
    rw [hself] at this
    rw [this]
  few := fun a ha hu j hj => by
    unfold H22.poolLen
    refine P1302.le_foldr_max (n := j + 1) (List.mem_filterMap.2 ⟨a, ha, ?_⟩)
    rw [ite_eq_left ⟨rfl, hu.imp_right Ne.symm⟩, hj]; rfl
  aim := G.aim

end Game
end CriticalFK.P1984
