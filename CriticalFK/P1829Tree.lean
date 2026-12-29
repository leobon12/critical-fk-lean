import CriticalFK.P1159Owner
import CriticalFK.P946
import CriticalFK.P560Subtrees
import CriticalFK.P964Pool
import CriticalFK.P873Node
import CriticalFK.P505Measurable
import CriticalFK.P505Marks
import CriticalFK.P1829Seeds

/-! P1829: the key which the caller at an address reads for the first time. Keys at two addresses are different; new seeds of the
key at a change no key at the addresses which are not longer than a. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1829
open I01 P946

/-- A new disk with a boundary. -/
def New {n : ℕ+} {M : ST1.Decorated n} (c : FanCaller M) : Prop := c.fresh = true ∧ 0 < c.disk.filling.1

def keyOf {n : ℕ+} {M : ST1.Decorated n} (o : Option (FanCaller M)) : Option (List ℕ) :=
  o.bind fun c => if New c then some c.disk.key else none

/-- The key of the pool which is read for the first time at a. -/
def firstKey (x : PalmSample) (a : S12.Address) : Option (List ℕ) := keyOf (finiteCaller x a)

theorem firstKey_some {x : PalmSample} {a : S12.Address} {K} :
    firstKey x a = some K ↔ ∃ c, finiteCaller x a = some c ∧ New c ∧ c.disk.key = K := by
  unfold firstKey keyOf
  rw [Option.bind_eq_some_iff]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  by_cases h : New c <;> simp [h]

theorem perimeter_of_key {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} (h : D.key = E.key) : D.filling.1 = E.filling.1 := by
  rw [← P656.boundary_length, ← P656.boundary_length]
  simp only [EmbeddedDisk.key, List.cons.injEq] at h
  have := congrArg List.length h.2.2
  simpa using this

/-- Strictly below a new disk loses a slot of the disk above. -/
theorem under_ne {x : PalmSample} {a b : S12.Address} (h : P1159.Under a b) (hab : a ≠ b) {c d} (hc : finiteCaller x a = some c)
    (hd : finiteCaller x b = some d) (hf : d.fresh = true) : d.disk.key ≠ c.disk.key := by
  obtain ⟨h1, l, hl⟩ := h
  have ha := P661.sideAddress_sideOf a
  have hb := P661.sideAddress_sideOf b
  rw [← ha] at hc
  rw [← hb] at hd
  obtain ⟨p, hp, hc⟩ := P1483.finite_root hc
  obtain ⟨p', hp', hd⟩ := P1483.finite_root hd
  cases hp.symm.trans hp'
  rw [← h1, ← hl, P560.descendCaller_append, hc, Option.bind_some] at hd
  cases l with
  | nil =>
    refine absurd ?_ hab
    rw [← ha, ← hb, h1, ← hl, List.append_nil]
  | cons i l => exact (fresh_lost (D := c.disk) l i c (.inl rfl) hd hf).key_ne

/-- **Different addresses have different keys.** -/
theorem firstKey_inj {x : PalmSample} {a b : S12.Address} {K} (ha : firstKey x a = some K) (hb : firstKey x b = some K) : a = b := by
  obtain ⟨c, hc, nc, rfl⟩ := firstKey_some.1 ha
  obtain ⟨d, hd, nd, hk⟩ := firstKey_some.1 hb
  by_contra hab
  by_cases h1 : P1159.Under a b
  · exact under_ne h1 hab hc hd nd.1 hk
  by_cases h2 : P1159.Under b a
  · exact under_ne h2 (Ne.symm hab) hd hc nc.1 hk.symm
  exact P874.key_ne_of_disjoint nc.2 (P1159.apart_of hc hd h1 h2) hk.symm

theorem child_length (a : S12.Address) (i : ℕ) : (P873.child a i).length = a.length + 1 := by
  unfold P873.child; split_ifs with h
  · simp [h]
  · simp

theorem root_fresh {x : PalmSample} {b : S12.Address} (hb : b = [] ∨ b = [0]) {c} (h : finiteCaller x b = some c) :
    ∃ D, c = freshCaller x.2.1 D true := by
  unfold finiteCaller at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  rcases hb with rfl | rfl
  · cases h; exact ⟨_, rfl⟩
  · cases h; exact ⟨_, rfl⟩

/-- A new caller has its own pool. -/
theorem fresh_pool {x : PalmSample} {b : S12.Address} {c} (h : finiteCaller x b = some c) (hf : c.fresh = true) : c.poolKey = c.disk.key := by
  induction b using P964.name_induction with
  | h0 => obtain ⟨D, rfl⟩ := root_fresh (.inl rfl) h; rfl
  | h1 => obtain ⟨D, rfl⟩ := root_fresh (.inr rfl) h; rfl
  | h2 b i _ =>
    rw [P873.finiteCaller_child] at h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    rcases child_shape (List.mem_of_getElem? h) with ⟨_, _, h⟩ | ⟨h, _⟩
    · exact h
    · rw [hf] at h; cases h

/-- The pool of a caller is the pool of a new caller which is not longer. -/
theorem pool_birth {x : PalmSample} {b : S12.Address} : ∀ {c}, finiteCaller x b = some c →
    ∃ b' c', b'.length ≤ b.length ∧ finiteCaller x b' = some c' ∧ c'.fresh = true ∧ c'.disk.key = c.poolKey := by
  induction b using P964.name_induction with
  | h0 => intro c h; obtain ⟨D, rfl⟩ := root_fresh (.inl rfl) h; exact ⟨_, _, le_rfl, h, rfl, rfl⟩
  | h1 => intro c h; obtain ⟨D, rfl⟩ := root_fresh (.inr rfl) h; exact ⟨_, _, le_rfl, h, rfl, rfl⟩
  | h2 b i ih =>
    intro c h
    have h' := h
    rw [P873.finiteCaller_child] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    rcases child_shape (List.mem_of_getElem? h) with ⟨h1, _, h2⟩ | ⟨_, h2⟩
    · exact ⟨_, c, le_rfl, h', h1, h2.symm⟩
    · obtain ⟨b', c', h3, h4, h5, h6⟩ := ih hd
      exact ⟨b', c', by rw [child_length]; omega, h4, h5, h6.trans h2.symm⟩

/-- A caller above or beside a does not use the pool of a. -/
theorem pool_ne {x : PalmSample} {a b : S12.Address} {K} (ha : firstKey x a = some K) (hb : b.length < a.length) {c}
    (hc : finiteCaller x b = some c) : c.poolKey ≠ K := by
  intro h
  obtain ⟨b', c', h1, h2, h3, h4⟩ := pool_birth hc
  obtain ⟨d, -, nd, hk⟩ := firstKey_some.1 ha
  have h5 : firstKey x b' = some K := firstKey_some.2 ⟨c', h2, ⟨h3, by
    rw [perimeter_of_key ((h4.trans h).trans hk.symm)]; exact nd.2⟩, h4.trans h⟩
  have := congrArg List.length (firstKey_inj ha h5)
  omega

section change
variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} {K : List ℕ}

/-- The same caller, or two new callers at one disk with the key K. -/
def Twin (K : List ℕ) (c d : FanCaller (ST1.representative y.1)) : Prop :=
  c = d ∨ (c.disk.key = K ∧ c.disk = d.disk ∧ c.fresh = true ∧ d.fresh = true)

theorem fresh_twin (h : Agree K u v) (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool) :
    Twin K (freshCaller (k := k) (y,u) D b) (freshCaller (k := k) (y,v) D b) := by
  by_cases hD : D.key = K
  · exact .inr ⟨hD, rfl, rfl, rfl⟩
  · left
    simp only [freshCaller, sourceSeed, (h.2 _ hD 0).1]

theorem detached_twin (h : Agree K u v) (c : FanCaller (ST1.representative y.1)) (a : PeelEvent (ST1.representative y.1)) :
    Twin K (detachedCaller (k := k) (y,u) c a) (detachedCaller (k := k) (y,v) c a) := by
  unfold detachedCaller
  cases a.step with
  | face => exact fresh_twin h _ _
  | bridge =>
    dsimp only
    split_ifs
    · exact fresh_twin h _ _
    · exact .inl rfl

theorem children_twin (h : Agree K u v) (c : FanCaller (ST1.representative y.1)) (hc : c.poolKey ≠ K) (i : ℕ) {d}
    (hd : (callerChildren (k := k) (y,u) c)[i]? = some d) :
    ∃ d', (callerChildren (k := k) (y,v) c)[i]? = some d' ∧ Twin K d d' := by
  let r : FanCaller (ST1.representative y.1) → FanCaller (ST1.representative y.1) → Bool :=
    fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1)
  let L := (callerTrace (k := k) (y,v) c).map
      (fun a => (detachedCaller (k := k) (y,u) c a, detachedCaller (k := k) (y,v) c a)) ++
    (terminalCaller (k := k) (y,v) c).toList.map (fun d => (d,d))
  have hL : ∀ p ∈ L, Twin K p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact detached_twin h c a
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact .inl rfl
  have hdisk : ∀ p ∈ L, p.1.disk = p.2.disk := fun p hp => by
    rcases hL p hp with h | h
    · rw [h]
    · exact h.2.1
  have h1 : callerChildren (k := k) (y,u) c = (L.mergeSort (fun a b => r a.1 b.1)).map Prod.fst := by
    rw [List.map_mergeSort (s := r) (fun a _ b _ => rfl)]
    unfold callerChildren
    rw [trace_congr h c hc, terminal_congr h c hc]
    simp only [L, List.map_append, List.map_map, Function.comp_def, List.map_id']
    rfl
  have h2 : callerChildren (k := k) (y,v) c = (L.mergeSort (fun a b => r a.1 b.1)).map Prod.snd := by
    rw [List.map_mergeSort (s := r) (fun a ha b hb => by simp only [r, hdisk a ha, hdisk b hb])]
    unfold callerChildren
    simp only [L, List.map_append, List.map_map, Function.comp_def, List.map_id']
    rfl
  rw [h1, List.getElem?_map, Option.map_eq_some_iff] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  refine ⟨p.2, by rw [h2, List.getElem?_map, hp]; rfl, hL p ?_⟩
  exact List.mem_mergeSort.mp (List.mem_of_getElem? hp)

/-- If the pool K is not used above b, the caller at b is the same for the new seeds of K, up to its own source. -/
theorem caller_twin (h : Agree K u v) (t : ST1.Flag (ST4.size k)) (b : S12.Address) :
    (∀ b' : S12.Address, b'.length < b.length → ∀ c : FanCaller (ST1.representative y.1),
      finiteCaller ⟨k,(y,u),t⟩ b' = some c → c.poolKey ≠ K) →
    (finiteCaller ⟨k,(y,u),t⟩ b = none ∧ finiteCaller ⟨k,(y,v),t⟩ b = none) ∨
      ∃ c d : FanCaller (ST1.representative y.1), finiteCaller ⟨k,(y,u),t⟩ b = some c ∧ finiteCaller ⟨k,(y,v),t⟩ b = some d ∧ Twin K c d := by
  have root : ∀ b : S12.Address, b = [] ∨ b = [0] → (finiteCaller ⟨k,(y,u),t⟩ b = none ∧ finiteCaller ⟨k,(y,v),t⟩ b = none) ∨
      ∃ c d : FanCaller (ST1.representative y.1), finiteCaller ⟨k,(y,u),t⟩ b = some c ∧ finiteCaller ⟨k,(y,v),t⟩ b = some d ∧ Twin K c d := by
    intro b hb
    have hm : markedLoop ⟨k,(y,u),t⟩ = markedLoop ⟨k,(y,v),t⟩ := rfl
    unfold finiteCaller
    cases hp : embeddedCut (markedLoop ⟨k,(y,v),t⟩) with
    | none =>
      have hp' : embeddedCut (markedLoop ⟨k,(y,u),t⟩) = none := hp
      rw [hp']; exact .inl ⟨rfl, rfl⟩
    | some pair =>
      have hp' : embeddedCut (markedLoop ⟨k,(y,u),t⟩) = some pair := hp
      rw [hp']
      rcases hb with rfl | rfl
      · exact .inr ⟨_, _, rfl, rfl, fresh_twin h pair.1 true⟩
      · exact .inr ⟨_, _, rfl, rfl, fresh_twin h pair.2 true⟩
  induction b using P964.name_induction with
  | h0 => exact fun _ => root _ (.inl rfl)
  | h1 => exact fun _ => root _ (.inr rfl)
  | h2 b i ih =>
    intro hh
    have hl := child_length b i
    rw [P873.finiteCaller_child, P873.finiteCaller_child]
    rcases ih fun b' hb' => hh b' (by omega) with ⟨h1, h2⟩ | ⟨c, d, h1, h2, h3⟩
    · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · have hc := hh b (by omega) c h1
      obtain rfl : c = d := h3.resolve_right fun h4 => hc ((fresh_pool (x := ⟨k,(y,u),t⟩) h1 h4.2.2.1).trans h4.1)
      rw [h1, h2]
      change ((callerChildren (k := k) (y,u) c)[i]? = none ∧ (callerChildren (k := k) (y,v) c)[i]? = none) ∨
        ∃ e f, (callerChildren (k := k) (y,u) c)[i]? = some e ∧ (callerChildren (k := k) (y,v) c)[i]? = some f ∧ Twin K e f
      cases he : (callerChildren (k := k) (y,u) c)[i]? with
      | some e =>
        obtain ⟨f, h5, h6⟩ := children_twin h c hc i he
        exact .inr ⟨e, f, rfl, h5, h6⟩
      | none =>
        left
        refine ⟨rfl, ?_⟩
        cases hf : (callerChildren (k := k) (y,v) c)[i]? with
        | none => rfl
        | some f =>
          obtain ⟨e, h5, -⟩ := children_twin h.symm c hc i hf
          rw [he] at h5; cases h5

/-- **New seeds of the key at a change no key at the addresses which are not longer.** -/
theorem firstKey_agree (h : Agree K u v) (t : ST1.Flag (ST4.size k)) {a b : S12.Address} (ha : firstKey ⟨k,(y,u),t⟩ a = some K)
    (hb : b.length ≤ a.length) : firstKey ⟨k,(y,v),t⟩ b = firstKey ⟨k,(y,u),t⟩ b := by
  unfold firstKey
  rcases caller_twin h t b fun b' hb' c hc => pool_ne ha (by omega) hc with ⟨h1, h2⟩ | ⟨c, d, h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
    rcases h3 with rfl | ⟨-, h4, h5, h6⟩
    · rfl
    · simp only [keyOf, New, Option.bind_some, h4, h5, h6]

theorem put_agree (K : List ℕ) (u : Seeds) (s : Slot) : Agree K u (put K u s) := by
  refine ⟨fun q => (put_sign K u s q).symm, fun l hl j => ?_⟩
  unfold put Of
  simp [hl]

end change

open P505 in
theorem firstKey_measurable {k : ℕ} (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) (a : S12.Address) (o : Option (List ℕ)) :
    MeasurableSet {u : Seeds | firstKey ⟨k,(y,u),t⟩ a = o} := by
  have h := finiteCaller_measurable y t a
  exact h (MeasurableSpace.measurableSet_top (s := {c : Option (FanCaller (ST1.representative y.1)) | keyOf c = o}))

theorem firstKey_marks {k : ℕ} {M : ST1.F (ST4.size k)} (m l : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds)
    (t : ST1.Flag (ST4.size k)) (a : S12.Address) : firstKey ⟨k,(⟨M,m⟩,u),t⟩ a = firstKey ⟨k,(⟨M,l⟩,u),t⟩ a := by
  unfold firstKey
  exact congrArg _ (P505.finiteCaller_marks m l u t a)

end CriticalFK.P1829
