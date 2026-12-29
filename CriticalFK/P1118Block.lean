import CriticalFK.P1118Pieces
import CriticalFK.P553First
import CriticalFK.P562Payload

/-! P1118: the ranks of the disks of all blocks and their places. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1118
open I01

/-- No terminal is retained by two blocks. -/
def TerminalsOnce (c : FiniteChartCode) : Prop :=
  ∀ (b b' : Fin c.blocks) (i : ℕ), SlotRowQuery.terminal i ∈ c.rows[b] →
    SlotRowQuery.terminal i ∈ c.rows[b'] → b = b'

section code
variable {c : FiniteChartCode}

/-- One sweep cannot be retained by two blocks of a separable chart. -/
theorem sweep_owner (hc : c.Separable) {b b' : Fin c.blocks} {j : ℕ}
    (h1 : SlotRowQuery.left j ∈ c.rows[b]) (h2 : SlotRowQuery.left j ∈ c.rows[b']) : b = b' := by
  by_contra hb
  obtain ⟨i, hi, hq⟩ := List.getElem_of_mem h1
  obtain ⟨i', hi', hq'⟩ := List.getElem_of_mem h2
  have hk := P553.retained_key_mem c hc.1 b _ h1 rfl
  obtain ⟨k, hk, hkey⟩ := List.getElem_of_mem hk
  let M := (compiledProgram c).compile.M
  have e1 : ∀ y, M y b ⟨i,hi⟩ = (compiledRow c (.left j)).compile.first y := by
    intro y; rw [← hq]; rfl
  have e2 : ∀ y, M y b' ⟨i',hi'⟩ = (compiledRow c (.left j)).compile.first y := by
    intro y; rw [← hq']; rfl
  have e3 : (compiledRow c (.left j)).compile = (S12.SlotExpression.first ⟨k,hk⟩).compile := by
    have h0 : c.rows[b][(⟨i,hi⟩ : Fin (c.dim b))] = .left j := hq
    have := P553.retained_compiled c hc.1 b ⟨i,hi⟩ (by rw [h0]; rfl)
      ⟨k,hk⟩ (by rw [h0]; exact hkey)
    rw [h0] at this
    exact this
  let y : F07.IntVec c.key.schema.first.length := fun _ => 1
  have hv : (fun a => if a = b then M y a else 0) ∈ LinearMap.range M := by
    rw [hc.2.1]
    intro a _
    by_cases ha : a = b
    · simp only [ite_eq_left ha]; exact ⟨y, rfl⟩
    · simp only [ite_eq_right ha]; exact Submodule.zero_mem _
  obtain ⟨y', hy⟩ := hv
  have f1 := congrFun (congrFun hy b) ⟨i,hi⟩
  have f2 := congrFun (congrFun hy b') ⟨i',hi'⟩
  simp only [ite_true] at f1
  rw [ite_eq_right (show ¬ b' = b from fun h => hb h.symm)] at f2
  rw [e1, e1, e3] at f1
  rw [e2, e3] at f2
  have f1' : y' ⟨k,hk⟩ = 1 := f1
  have f2' : y' ⟨k,hk⟩ = 0 := f2
  omega

theorem layout_sweep {b : Fin c.blocks} {r : ℕ} (h : r ∈ (compiledLayout c b).sweeps) :
    SlotRowQuery.left r ∈ c.rows[b] := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap] at h
  obtain ⟨q, hq, h⟩ := h
  cases q <;> simp only [reduceCtorEq, Option.some.injEq] at h
  rwa [← h]

theorem layout_terminal {b : Fin c.blocks} {r : ℕ} (h : r ∈ (compiledLayout c b).terminals) :
    SlotRowQuery.terminal r ∈ c.rows[b] := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap] at h
  obtain ⟨q, hq, h⟩ := h
  cases q <;> simp only [reduceCtorEq, Option.some.injEq] at h
  rwa [← h]

/-- A block of a realized code belongs to a group; its terminal rows come from this group. -/
theorem terminal_group {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m)
    {b : Fin c.blocks} {i : ℕ} (h : SlotRowQuery.terminal i ∈ c.rows[b]) :
    (∃ g, c.groups[b.val]? = some g ∧ i ∈ g) ∧ retainedTerminal c.key.requests i = true := by
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  have he : c.rows[b] =
      ((c.groups[b.val]).flatMap (pieceRows c.key.requests) ++
        transportRows x P c.key.requests m (c.groups[b.val])).dedup := by
    simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
      congrArg (fun rows => rows[b.val]?) hs
  rw [he, List.mem_dedup, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    unfold pieceRows at h
    split at h
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h with ht
        · obtain rfl : i = j := by simpa using h
          exact ⟨⟨_, List.getElem?_eq_getElem hb, hj⟩, ht⟩
        · simp at h
    · simp at h
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    simp at h

/-- On retained charts the clause holds: a piece is assigned to one buffer. -/
theorem terminalsOnce_of_retained {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (hc : c.Compilable)
    {z : Ω × MosaicMarks} (hz : RetainedChart p buffers c z) : TerminalsOnce c := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc
  obtain ⟨j, -, -, hj⟩ := hz.2.2.exists
  have key : ∀ (b : Fin c.blocks) (i : ℕ), SlotRowQuery.terminal i ∈ c.rows[b] →
      ∃ a : Fin B, a.val = b.val ∧
        (finiteRetention p buffers j z.1 c.key.requests z.2).assignment i = some a := by
    intro b i h
    obtain ⟨⟨g, hg, hi⟩, -⟩ := terminal_group hx h
    rw [← hj] at hg
    unfold retentionGroups at hg
    rw [List.getElem?_map] at hg
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp ha
    refine ⟨a, ?_, by simpa using (List.mem_filter.mp hi).2⟩
    rw [← h2]
    simp
  intro b b' i h h'
  obtain ⟨a, ha, h1⟩ := key b i h
  obtain ⟨a', ha', h2⟩ := key b' i h'
  obtain rfl : a = a' := Option.some.inj (h1.symm.trans h2)
  exact Fin.ext (ha.symm.trans ha')

end code

section ranks
variable {c : FiniteChartCode} {b : Fin c.blocks}

theorem tags_nodup (a : BlockAtom c b) : ((blockDisks a).map Prod.snd).Nodup := by
  unfold blockDisks
  rw [List.map_append]
  refine List.Nodup.append ?_ ?_ ?_
  · rw [List.map_ofFn]
    refine List.nodup_ofFn.mpr fun i j h => ?_
    simpa [Fin.ext_iff] using h
  · refine (((List.mergeSort_perm _ _).map _).nodup_iff).mpr ?_
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · rw [List.map_ofFn]
      refine List.nodup_ofFn.mpr fun i j h => ?_
      simpa [Fin.ext_iff] using h
    · refine (List.nodup_finRange _).imp fun {i j} hij => ?_
      intro t h1 h2
      simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at h1 h2
      obtain ⟨k, rfl⟩ := h1
      obtain ⟨k', h2⟩ := h2
      apply hij
      simp only [Prod.mk.injEq, true_and] at h2
      exact (Fin.ext h2.1).symm
  · intro t h1 h2
    rw [((List.mergeSort_perm _ _).map _).mem_iff] at h2
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at h1
    obtain ⟨k, rfl⟩ := h1
    simp at h2

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The place of rank `i` of a block. -/
def placeOf (c : FiniteChartCode) (b : Fin c.blocks) (a : BlockAtom c b) (i : ℕ) : Option Place := do
  let d ← (blockDisks a)[i]?
  if d.2.1 then (compiledLayout c b).sweeps[d.2.2.1]?.map fun s => .inr (s,d.2.2.2)
  else (compiledLayout c b).terminals[d.2.2.1]?.map .inl

theorem layout_nodup (c : FiniteChartCode) (b : Fin c.blocks) :
    (compiledLayout c b).sweeps.Nodup ∧ (compiledLayout c b).terminals.Nodup :=
  ⟨List.nodup_dedup _, List.nodup_dedup _⟩

theorem tag_shape {a : BlockAtom c b} {d} (h : d ∈ blockDisks a) (hd : d.2.1 = false) :
    d.2.2.2 = 0 := by
  unfold blockDisks at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp h
    rfl
  · rw [(List.mergeSort_perm _ _).mem_iff] at h
    obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp h
    cases hd

theorem place_injective {a : BlockAtom c b} {i j : ℕ} {s : Place}
    (hi : placeOf c b a i = some s) (hj : placeOf c b a j = some s) : i = j := by
  obtain ⟨d, hd, hi⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨e, he, hj⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨h1, h2⟩ := layout_nodup c b
  have hde : d.2 = e.2 := by
    have md := List.mem_of_getElem? hd
    have me := List.mem_of_getElem? he
    have get : ∀ {l : List ℕ} {n n' r : ℕ}, l.Nodup → l[n]? = some r → l[n']? = some r → n = n' := by
      intro l n n' r hl hn hn'
      obtain ⟨q, rfl⟩ := List.getElem?_eq_some_iff.mp hn
      obtain ⟨q', h⟩ := List.getElem?_eq_some_iff.mp hn'
      exact (hl.getElem_inj_iff.mp h).symm
    cases hdt : d.2.1 <;> cases het : e.2.1 <;> rw [hdt] at hi <;> rw [het] at hj <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at hi hj <;>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi <;>
      obtain ⟨r', hr', h⟩ := Option.map_eq_some_iff.mp hj
    · obtain rfl : r' = r := Sum.inl.inj h
      exact Prod.ext (hdt.trans het.symm) (Prod.ext (get h2 hr hr')
        ((tag_shape md hdt).trans (tag_shape me het).symm))
    · cases h
    · cases h
    · obtain ⟨rfl, h3⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact Prod.ext (hdt.trans het.symm) (Prod.ext (get h1 hr hr') h3.symm)
  have hi' : ((blockDisks a).map Prod.snd)[i]? = some d.2 := by rw [List.getElem?_map, hd]; rfl
  have hj' : ((blockDisks a).map Prod.snd)[j]? = some d.2 := by
    rw [List.getElem?_map, he, hde]; rfl
  obtain ⟨q, h⟩ := List.getElem?_eq_some_iff.mp hi'
  obtain ⟨q', h'⟩ := List.getElem?_eq_some_iff.mp hj'
  exact (tags_nodup a).getElem_inj_iff.mp (h.trans h'.symm)

/-- Blocks do not share places. -/
theorem place_owner (hc : c.Separable) (ht : TerminalsOnce c) {b b' : Fin c.blocks}
    {a : BlockAtom c b} {a' : BlockAtom c b'} {i j : ℕ} {s : Place}
    (hi : placeOf c b a i = some s) (hj : placeOf c b' a' j = some s) : b = b' := by
  obtain ⟨d, -, hi⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨e, -, hj⟩ := Option.bind_eq_some_iff.mp hj
  split_ifs at hi hj <;>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi <;>
    obtain ⟨r', hr', h⟩ := Option.map_eq_some_iff.mp hj
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact sweep_owner hc (layout_sweep (List.mem_of_getElem? hr))
      (layout_sweep (List.mem_of_getElem? hr'))
  · cases h
  · cases h
  · obtain rfl := Sum.inl.inj h
    exact ht _ _ _ (layout_terminal (List.mem_of_getElem? hr))
      (layout_terminal (List.mem_of_getElem? hr'))

/-- Every disk which the tape reader finds stands at the place of its rank. -/
theorem disk_place (hx : c.Realized x P m) {i : ℕ}
    {D : EmbeddedDisk (ST1.representative x.2.1.1.1)}
    (h : P562.actualBlockDiskRepaired c b x P m i = some D) :
    ∃ s, placeOf c b (actualBlockAtom c b x P m) i = some s ∧ At x P c.key.requests m D s := by
  unfold P562.actualBlockDiskRepaired at h
  split_ifs at h with hi
  have hd : (blockDisks (actualBlockAtom c b x P m))[i]? =
      some (blockDiskAt (actualBlockAtom c b x P m) i) := by
    unfold blockDiskAt
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  unfold P562.actualBlockDiskLegacy at h
  dsimp only at h
  unfold placeOf
  rw [hd]
  simp only [bind, Option.bind_some]
  generalize blockDiskAt (actualBlockAtom c b x P m) i = d at h ⊢
  split_ifs at h ⊢ with ht
  · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hs]
    exact ⟨_, rfl, p, e, hp, he, Option.some.inj h⟩
  · obtain ⟨t, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hs]
    obtain ⟨-, hr⟩ := terminal_group hx (layout_terminal (List.mem_of_getElem? hs))
    have hq : ∃ a t, p.request = .terminal a t := by
      unfold finiteMosaicPieces at hp
      rw [List.getElem?_map] at hp
      obtain ⟨⟨q, i⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [List.getElem?_zipIdx] at hq
      obtain ⟨q', hq0, hq'⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨rfl, -⟩ := Prod.mk.inj hq'
      dsimp only
      rw [P873.read_request]
      unfold retainedTerminal at hr
      rw [hq0] at hr
      cases q' <;> first | exact ⟨_, _, rfl⟩ | cases hr
    obtain ⟨a, u, hq⟩ := hq
    exact ⟨_, rfl, p, a, u, hp, hq, h⟩

end ranks
#print axioms terminalsOnce_of_retained
#print axioms disk_place
end CriticalFK.P1118
