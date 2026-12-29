import CriticalFK.P1925Defs
import CriticalFK.P1986Main
import CriticalFK.P1988Lists
import CriticalFK.P1598Share

/-! P2021. Entries of the target lists of one chart: which slot an entry is, who may take it, and that the entry number `targetPoolIndex` is the
first one which may be taken. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2021
open I01 P1925
open P1893 (Draft Loose codeAt keyOf)
open P1302 (callers readsTarget)
open P1751 (rimLen)
open P1921 (ent)
open H22 (pool poolLen TakenBy Shows)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address}

theorem st (D : Draft c P m x) (hc : codeAt c P m x = c) : P1921.St c P m x := P1921.st_of (D.whole hc)

section one
variable (D : Draft c P m x) (hc : codeAt c P m x = c)
include D hc

/-- The entry j of the list of the birth of a, as a slot of the rim. -/
theorem entry (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (j : ℕ) : ∃ B t, mosaicCaller x (poolBirth x a) = some B ∧
    B.originalRim = d.originalRim ∧ d.targetAt x.2.1 j = some t ∧ B.originalRim[ent x (poolBirth x a) j]? = some t := by
  have G := st D hc
  obtain ⟨B, h1, h2, -⟩ := P1988.birth_of D ha hd
  have hpos : 0 < d.originalRim.length := by
    obtain ⟨g1, E, u, g2, -, g3⟩ := P1598.birth_data G.real ha hd
    rw [g3, P1598.rim_length]
    exact P1988.rim_pos D g1 g2
  obtain ⟨t, h3, h4⟩ := P1921.entry (P1921.kin_of G _ rfl ha hd) hpos j
  exact ⟨B, t, h1, h2, h3, by rw [h2, P1921.ent_eq G ha hd]; exact h4⟩

theorem may_ent (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (j : ℕ) : May x (poolBirth x a) a (ent x (poolBirth x a) j) ↔
    ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := by
  obtain ⟨B, t, h1, -, h3, h4⟩ := entry D hc ha hd j
  constructor
  · rintro ⟨B', d', t', g1, g2, g3, g4⟩
    cases h1.symm.trans g1
    cases hd.symm.trans g2
    cases h4.symm.trans g3
    exact ⟨t, h3, g4⟩
  · rintro ⟨t', g1, g2⟩
    cases h3.symm.trans g1
    exact ⟨B, d, t, h1, hd, h4, g2⟩

theorem ent_lt (hb : b ∈ callers c) (h : poolBirth x b = b) (j : ℕ) : ent x b j < rimLen x b := by
  obtain ⟨d, hd⟩ := (st D hc).caller hb
  obtain ⟨B, t, h1, -, -, h4⟩ := entry D hc hb hd j
  rw [h] at h1 h4
  unfold rimLen
  rw [h1]
  exact (List.getElem?_eq_some_iff.1 h4).1

/-- The number `targetPoolIndex` is the first entry which the caller may take. -/
theorem index_iff (ha : a ∈ callers c) {i : ℕ} : targetPoolIndex x a = some i ↔
    May x (poolBirth x a) a (ent x (poolBirth x a) i) ∧ ∀ i' < i, ¬ May x (poolBirth x a) a (ent x (poolBirth x a) i') := by
  obtain ⟨d, hd⟩ := (st D hc).caller ha
  simp only [may_ent D hc ha hd]
  unfold targetPoolIndex
  simp only [hd]
  constructor
  · intro h
    split_ifs at h with hex
    cases h
    exact ⟨Nat.find_spec hex, fun i' hi' => Nat.find_min hex hi'⟩
  · rintro ⟨h1, h2⟩
    rw [dite_eq_left ⟨i, h1⟩, Option.some.injEq, Nat.find_eq_iff]
    exact ⟨h1, h2⟩

theorem taken (ha : a ∈ callers c) {i n : ℕ} (hi : targetPoolIndex x a = some i) (hn : i < n) :
    TakenBy x (poolBirth x a) a ((List.range n).map (ent x (poolBirth x a))) i := by
  obtain ⟨h1, h2⟩ := (index_iff D hc ha).1 hi
  have get : ∀ j < n, ((List.range n).map (ent x (poolBirth x a)))[j]? = some (ent x (poolBirth x a) j) := fun j hj => by
    rw [List.getElem?_map, List.getElem?_range hj]; rfl
  refine takenBy_iff.2 ⟨⟨_, get i hn, h1⟩, fun i' hi' v hv => ?_⟩
  rw [get i' (hi'.trans hn)] at hv
  cases hv
  exact h2 i' hi'

omit hc in
/-- A caller which may take a slot finds a target. -/
theorem index_ex (ha : a ∈ callers c) {v : ℕ} (h : May x (poolBirth x a) a v) : ∃ i, targetPoolIndex x a = some i := by
  obtain ⟨B, d, t, -, hd, -, h1, h2⟩ := h
  exact Option.isSome_iff_exists.1 (D.2.2.2.2.2.2.1 a ha d hd ⟨t, h1, h2⟩)

omit D hc in
theorem index_lt (ha : a ∈ callers c) (hs : Shows c a (poolBirth x a)) {i : ℕ} (hi : targetPoolIndex x a = some i) :
    i < poolLen c x (poolBirth x a) := by
  refine Nat.lt_of_succ_le (P1302.le_foldr_max (List.mem_filterMap.2 ⟨a, ha, ?_⟩))
  rw [ite_eq_left ⟨rfl, hs⟩, hi]; rfl

/-- The slot of an entry is the value of its mark. -/
theorem ent_mark (ha : readsTarget c a) (j : ℕ) : (ent x (poolBirth x a) j : ℤ) = birthMarkValue x (poolBirth x a, j + 1) := by
  obtain ⟨d, hd⟩ := (st D hc).caller (P1923.reads_mem ha)
  rw [← P1598.target_value (st D hc).real (P1923.reads_mem ha) hd, P1921.ent_eq (st D hc) (P1923.reads_mem ha) hd]

/-- **A loose caller may not take the target of a reader.** -/
theorem not_may (hr : readsTarget c b) (ha : Loose c x a) (hba : poolBirth x b = poolBirth x a) {i : ℕ} (hi : targetPoolIndex x b = some i) :
    ¬ May x (poolBirth x a) a (ent x (poolBirth x a) i) := by
  intro h
  obtain ⟨d, hd⟩ := (st D hc).caller (P1923.reads_mem hr)
  obtain ⟨e, he⟩ := (st D hc).caller ha.1
  obtain ⟨t, h1, h2, -⟩ := (may_ent D hc ha.1 he i).1 h
  obtain ⟨B, g1, -, g3⟩ := P1988.birth_of D (P1923.reads_mem hr) hd
  obtain ⟨B', g1', -, g3'⟩ := P1988.birth_of D ha.1 he
  rw [hba] at g1
  cases g1.symm.trans g1'
  obtain ⟨t', k1, k2⟩ := P1595.target_eq _ ((P1598.index_eq hd).trans hi)
  rw [← g3, g3', h1] at k1
  cases k1
  exact P1988.reader_not_loose D ha.1 ha.2.2 hr hd k2 ⟨e, he, h2⟩
end one

/-- **Which entry a reader takes is syntax.** -/
theorem index_same {P' : ℝ} {m' : MosaicMarks} {y : PalmSample} (D : Draft c P m x) (hc : codeAt c P m x = c) (D' : Draft c P' m' y)
    (hc' : codeAt c P' m' y = c) (hr : readsTarget c a) : targetPoolIndex x a = targetPoolIndex y a := by
  have hb : ∀ {a}, readsTarget c a → poolBirth x a = poolBirth y a := fun h => P1923.birth_same (st D hc).real (st D' hc').real h
  have h := P1986.dedup_map (P1986.symVal x) (P1986.symVal y) (P1986.syms c) ((P1986.marks_syms D).symm.trans (P1986.marks_syms D')) (by
    rintro ⟨a, i⟩ hs ⟨a', i'⟩ ht
    replace hs : readsTarget c a := P1986.syms_mem.1 hs
    replace ht : readsTarget c a' := P1986.syms_mem.1 ht
    cases i <;> cases i' <;> simp only [P1986.symVal, ite_true, Bool.false_eq_true, ite_false]
    · rw [hb hs, hb ht]
    · simp [P1986.mu]
    · simp [P1986.mu]
    · constructor
      · intro e; rw [P1986.mu_inj D hs ht e]
      · intro e; rw [P1986.mu_inj D' hs ht e]) (a, true) (P1986.syms_mem.2 hr)
  obtain ⟨i, hi⟩ := P1923.index_some (st D hc).real hr
  obtain ⟨i', hi'⟩ := P1923.index_some (st D' hc').real hr
  have h : P1986.mu x a = P1986.mu y a := by simpa [P1986.symVal] using h
  simp only [P1986.mu, hi, hi', Option.getD_some, Prod.mk.injEq, add_left_inj] at h
  rw [hi, hi', h.2]

/-- Equal keys, also at different marks: equal values of the marks. -/
theorem mark_same {m' : MosaicMarks} {y : PalmSample} (h : keyOf c P m' y = keyOf c P m x) {q : BirthMark} (hq : q ∈ c.key.marks) :
    birthMarkValue y q = birthMarkValue x q := by
  have h1 : S12.CoordinateKey.freshMark (Encodable.encode q.1) q.2 ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  obtain ⟨n, hn, hin⟩ := List.getElem_of_mem h1
  have h2 := congrArg (fun k : RawChartKey c => k.2.2.1 ⟨n, hn⟩) h
  have h3 : ∀ (w : PalmSample) (m : MosaicMarks), (keyOf c P m w).2.2.1 ⟨n, hn⟩ = birthMarkValue w q := by
    intro w m
    simp only [keyOf, rawChartKey, chartCoordinates, Fin.getElem_fin, hin, Encodable.encodek, Option.getD_some]
  simpa only [h3] using h2

end CriticalFK.P2021
