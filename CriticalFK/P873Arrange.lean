import CriticalFK.P873Rename

/-! P873: finitely many blocks are written into one schedule, all terminals last. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

/-- Requests with fixed jump ranks. -/
structure Block where
  q : MosaicRequests
  l : List ℕ

def isTerminal : MosaicRequest → Bool
  | .terminal _ _ => true
  | _ => false

@[simp] theorem isTerminal_ren (σ κ r) : isTerminal (renReq σ κ r) = isTerminal r := by
  cases r <;> rfl

def reqAt (bs : List Block) (e : ℕ × ℕ) : Option MosaicRequest := (bs[e.1]?).bind (·.q[e.2]?)

def allSlots (bs : List Block) : List (ℕ × ℕ) :=
  (List.range bs.length).flatMap fun f =>
    (List.range (((bs[f]?).map (·.q.length)).getD 0)).map (Prod.mk f)

def termAt (bs : List Block) (e : ℕ × ℕ) : Bool := ((reqAt bs e).map isTerminal).getD false

def slots (bs : List Block) : List (ℕ × ℕ) :=
  (allSlots bs).filter (fun e => !termAt bs e) ++ (allSlots bs).filter (termAt bs)

theorem mem_allSlots {bs : List Block} {e : ℕ × ℕ} :
    e ∈ allSlots bs ↔ ∃ r, reqAt bs e = some r := by
  obtain ⟨f, i⟩ := e
  simp only [allSlots, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, reqAt,
    Option.bind_eq_some_iff, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨g, hg, k, hk, rfl, rfl⟩
    simp only [List.getElem?_eq_getElem hg, Option.map_some, Option.getD_some] at hk
    exact ⟨_, _, ⟨hg, rfl⟩, hk, rfl⟩
  · rintro ⟨r, b, ⟨hf, rfl⟩, hi, rfl⟩
    refine ⟨f, hf, i, ?_, rfl, rfl⟩
    simpa only [List.getElem?_eq_getElem hf, Option.map_some, Option.getD_some] using hi

theorem mem_slots {bs : List Block} {e : ℕ × ℕ} : e ∈ slots bs ↔ ∃ r, reqAt bs e = some r := by
  rw [← mem_allSlots, slots, List.mem_append, List.mem_filter, List.mem_filter]
  cases termAt bs e <;> simp

theorem slots_nodup (bs : List Block) : (slots bs).Nodup := by
  have h : (allSlots bs).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun f _ => List.nodup_range.map (Prod.mk_right_injective f), ?_⟩
    refine List.nodup_range.imp fun {f g} hfg => ?_
    rw [Function.onFun, List.disjoint_left]
    intro e he he'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, _, h⟩ := List.mem_map.mp he'
    exact hfg (Prod.mk.inj h).1.symm
  refine (h.filter _).append (h.filter _) ?_
  rw [List.disjoint_left]
  intro e he he'
  simp_all [List.mem_filter]

def place (bs : List Block) (f i : ℕ) : ℕ :=
  if (f, i) ∈ slots bs then (slots bs).idxOf (f, i) else (slots bs).length + i

def joined (bs : List Block) : MosaicRequests :=
  (slots bs).map fun e => renReq (place bs e.1) id ((reqAt bs e).getD (.fresh []))

def joinedRanks (bs : List Block) : List ℕ :=
  (slots bs).map fun e => ((bs[e.1]?).bind (·.l[e.2]?)).getD 0

theorem getElem?_place {bs : List Block} {f i : ℕ} (h : (f, i) ∈ slots bs) :
    (slots bs)[place bs f i]? = some (f, i) := by
  rw [place, ite_eq_left h]
  exact List.getElem?_idxOf h

theorem sits {bs : List Block} {f : ℕ} {b : Block} (hf : bs[f]? = some b)
    (hl : b.l.length = b.q.length) :
    Sits (place bs f) id b.q b.l (joined bs) (joinedRanks bs) := by
  intro i
  have hr : reqAt bs (f, i) = b.q[i]? := by simp [reqAt, hf]
  rcases hq : b.q[i]? with - | r
  · have hn : (f, i) ∉ slots bs := by
      rw [mem_slots, hr, hq]
      simp
    have hle : b.l[i]? = none := by
      rw [List.getElem?_eq_none_iff] at hq ⊢
      omega
    have hp : (slots bs)[place bs f i]? = none := by
      rw [place, ite_eq_right hn, List.getElem?_eq_none_iff]
      omega
    simp [joined, joinedRanks, hp, hle]
  · have hm : (f, i) ∈ slots bs := mem_slots.mpr ⟨r, hr.trans hq⟩
    have hil : i < b.l.length := by
      rw [hl]
      exact (List.getElem?_eq_some_iff.mp hq).1
    simp only [joined, joinedRanks, List.getElem?_map, getElem?_place hm, Option.map_some, hr, hq,
      hf, Option.getD_some, Option.bind_some, List.getElem?_eq_getElem hil]
    exact ⟨trivial, trivial⟩

/-- Every place of the long schedule belongs to one place of one block. -/
theorem slot_block {bs : List Block} {k : ℕ} {e : ℕ × ℕ} (h : (slots bs)[k]? = some e) :
    ∃ b r, bs[e.1]? = some b ∧ b.q[e.2]? = some r ∧ k = place bs e.1 e.2 := by
  have hm := List.mem_of_getElem? h
  obtain ⟨r, hr⟩ := mem_slots.mp hm
  obtain ⟨b, hb, hr⟩ := Option.bind_eq_some_iff.mp hr
  refine ⟨b, r, hb, hr, ?_⟩
  obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp h
  have hm' : (e.1, e.2) ∈ slots bs := hm
  rw [place, ite_eq_left hm', ← hk']
  exact ((slots_nodup bs).idxOf_getElem k hk).symm

/-- Terminals stand after all other requests. -/
theorem terminal_last {bs : List Block} {i j : ℕ} {e e' : ℕ × ℕ} (hij : i < j)
    (hi : (slots bs)[i]? = some e) (hj : (slots bs)[j]? = some e') (ht : termAt bs e = true) :
    termAt bs e' = true := by
  rw [slots] at hi hj
  set A := (allSlots bs).filter (fun e => !termAt bs e)
  have hA : A.length ≤ i := by
    by_contra! hlt
    rw [List.getElem?_append_left hlt] at hi
    have := (List.mem_filter.mp (List.mem_of_getElem? hi)).2
    simp [ht] at this
  rw [List.getElem?_append_right (hA.trans hij.le)] at hj
  exact (List.mem_filter.mp (List.mem_of_getElem? hj)).2

end CriticalFK.P873
