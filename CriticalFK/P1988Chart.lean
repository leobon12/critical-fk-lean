import CriticalFK.P1893Parts
import CriticalFK.P1920Reads
import CriticalFK.P1921Desig
import CriticalFK.P1649Child
import CriticalFK.P1649Loc
import CriticalFK.P1804Place

/-! P1988: facts about one chart without a statement on its code (`P1893.Draft`): its callers, the designated jump at which each of them is
born, and which slots two callers with one target list have in common. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P873 P872 P865 P1893 P1920
open P1302 (callers childStep readsTarget entered)
open P1751 (requests)
open P965 (BornAt jumpAt)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address}

/-- The chart read off the map is a whole chart, with the same requests. -/
theorem whole_code (h : Draft c P m x) : ∃ c' : FiniteChartCode, c'.key = c.key ∧ H22.Whole c' P m x := by
  have hk : (codeAt c P m x).key = c.key := by
    change (⟨c.key.requests, chartMarkKeys x c.key.requests⟩ : SlotChartKey) = c.key
    have := h.2.1; unfold SlotChartKey.Valid at this
    rw [← this]
  have hq : (codeAt c P m x).key.requests = c.key.requests := rfl
  exact ⟨codeAt c P m x, hk, ⟨h.1, rfl⟩, h.2.2.1⟩

theorem callers_congr {c' : FiniteChartCode} (h : c'.key = c.key) : callers c' = callers c := by unfold callers; rw [h]
theorem reads_congr {c' : FiniteChartCode} (h : c'.key = c.key) (a : S12.Address) : readsTarget c' a ↔ readsTarget c a := by
  unfold readsTarget; rw [h]
theorem requests_congr {c' : FiniteChartCode} (h : c'.key = c.key) : requests c' = requests c := by
  change mosaicRequests _ = mosaicRequests _; rw [h]

section draft
variable (hx : Draft c P m x)
include hx

theorem caller_ex (ha : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  exact caller_some h2 (by rwa [callers_congr h1])

theorem rim_pos (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : 0 < d.disk.filling.1 := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  exact size_pos h2 (by rwa [callers_congr h1]) hd

theorem parent_reads (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : readsTarget c b.dropLast := by
  obtain ⟨c', h3, h4⟩ := whole_code hx
  rw [← reads_congr h3]
  exact child_reads h4 (by rwa [callers_congr h3]) h1 h2

theorem unique (ha : a ∈ callers c) (hb : b ∈ callers c) {d e} (hd : mosaicCaller x a = some d) (he : mosaicCaller x b = some e)
    (h : d.disk.key = e.disk.key) : a = b := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  exact P1598.caller_unique h2.1 (by rwa [callers_congr h1]) (by rwa [callers_congr h1]) hd he h

theorem fresh_birth (ha : a ∈ callers c) : freshAt x a = true ↔ poolBirth x a = a := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  exact birth_iff h2 (by rwa [callers_congr h1])

theorem reader_alive (ha : readsTarget c a) : P1649.Alive x a := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  obtain ⟨d, hd, h3⟩ := read_steps h2.1 ((reads_congr h1 a).2 ha)
  exact ⟨⟨d, hd⟩, List.length_pos_of_ne_nil h3⟩

theorem reader_index (ha : readsTarget c a) : ∃ j, targetPoolIndex x a = some j := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  exact index_some h2.1 ((reads_congr h1 a).2 ha)

/-- Callers with one list have one rim, the rim of their birth. -/
theorem one_rim (ha : a ∈ callers c) (hb : b ∈ callers c) {d e} (hd : mosaicCaller x a = some d) (he : mosaicCaller x b = some e)
    (h : d.poolKey = e.poolKey) : d.originalRim = e.originalRim := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  rw [← callers_congr h1] at ha hb
  obtain ⟨g1, D, u, g2, g3, g4⟩ := P1598.birth_data h2.1 ha hd
  obtain ⟨g1', D', u', g2', g3', g4'⟩ := P1598.birth_data h2.1 hb he
  have := P1598.caller_unique h2.1 g1 g1' g2 g2' (g3.symm.trans (h.trans g3'))
  rw [this, g2'] at g2
  rw [g4, g4', Option.some.inj g2]

/-- A caller below its birth: the birth of its parent. -/
theorem birth_parent (ha : a ∈ callers c) (hf : poolBirth x a ≠ a) : a ≠ [] ∧ a ≠ [0] ∧ poolBirth x a = poolBirth x a.dropLast := by
  obtain ⟨c', h1, h2⟩ := whole_code hx
  rw [← callers_congr h1] at ha
  refine birth_up h2 ha ?_
  by_contra h
  exact hf ((birth_iff h2 ha).1 (by simpa using h))

/-- **Each caller is born at a designated jump.** -/
theorem designated (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ i r, (requests c)[i]? = some r ∧ r.isJump = true ∧ r.address = b.dropLast ∧
      ∃ l, childStep x b = some l ∧ designatedStep x P (requests c) m b.dropLast i = some l := by
  obtain ⟨c', h3, h4⟩ := whole_code hx
  rw [← callers_congr h3] at hb
  obtain ⟨d, l, e, -, h5, -, -⟩ := child_some h4 hb h1 h2
  have h6 : l ∈ entered c' x b.dropLast := P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h5⟩
  have G := P1921.st_of h4
  obtain ⟨i, r, hi, hj, ha, hl⟩ := (G.entered_iff (P1596.drop_mem hb h1 h2)).1 h6
  have h7 := P1921.piece_desig G hi hj
  rw [← requests_congr h3]
  refine ⟨i, r, hi, hj, ha, l, h5, ?_⟩
  rw [← ha, ← hl]; exact h7

end draft

/-- One name below another one, or names of disks without a common dart. -/
theorem apart_or (hx : Draft c P m x) (ha : a ∈ callers c) (hb : b ∈ callers c) (hab : a ≠ b) :
    (∃ s, Under (child a s) b) ∨ (∃ s, Under (child b s) a) ∨ Disjoint (nameDarts x a) (nameDarts x b) := by
  obtain ⟨d, hd⟩ := caller_ex hx ha
  obtain ⟨e, he⟩ := caller_ex hx hb
  have up : ∀ {a b : S12.Address}, Under a b → b ∈ callers c → a ∈ callers c := by
    intro a b h
    induction h with
    | refl => exact id
    | tail _ h ih => obtain ⟨s, rfl⟩ := h; exact fun h => ih (P1596.child_mem h)
  have key : ∀ ρ, Under ρ a → Under ρ b → (∃ s, Under (child a s) b) ∨ (∃ s, Under (child b s) a) ∨ Disjoint (nameDarts x a) (nameDarts x b) := by
    intro ρ h1 h2
    rcases under_cases h1 h2 with h3 | h3 | ⟨u, s, s', hs, h3, h4⟩
    · exact .inl ((P1404.split_under h3).resolve_left hab)
    · exact .inr (.inl ((P1404.split_under h3).resolve_left (Ne.symm hab)))
    · refine .inr (.inr ?_)
      obtain ⟨e1, c1, hc, k0, k1, k2⟩ := P1514.below_birth h3 hd
      obtain ⟨e2, -, -, k0', k1', k2'⟩ := P1514.below_birth h4 he
      refine (at_disj hc fun hl => hs ?_).mono (k1.trans k2) (k1'.trans k2')
      -- one step has one child
      obtain ⟨d1, hd1, -⟩ := under_some h3 hd
      obtain ⟨d2, hd2, -⟩ := under_some h4 he
      obtain ⟨f1, -, -, q1, r1, -⟩ := P1514.birth_data hd1
      obtain ⟨f2, -, -, q2, r2, -⟩ := P1514.birth_data hd2
      rw [hl, q2] at q1
      cases q1
      have := unique hx (up h3 ha) (up h4 hb) hd1 hd2 (by rw [r1, r2])
      exact P865.child_inj this
  have hr : Disjoint (nameDarts x []) (nameDarts x [0]) := P1804.roots_disjoint hd
  rcases under_root a with h1 | h1 <;> rcases under_root b with h2 | h2
  · exact key _ h1 h2
  · exact .inr (.inr (hr.mono (under_some h1 hd).choose_spec.2 (under_some h2 he).choose_spec.2))
  · exact .inr (.inr (hr.symm.mono (under_some h1 hd).choose_spec.2 (under_some h2 he).choose_spec.2))
  · exact key _ h1 h2

end CriticalFK.P1988
