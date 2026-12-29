import CriticalFK.P798Interfaces
import CriticalFK.P800Route
import CriticalFK.P656Initial

/-! P960: at good root numbers the observation and the detached fillings of the root caller are a
fixed function of the numbers and of the route readout. Deterministic.
The comparison of the first hits follows the argument written for P953 (P953Root), which treats the word
only; here the whole trace is kept, because the fillings are needed. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P960
open I01 S48 P798

theorem mem_window {l : List ℕ} (hl : l.Nodup) {m p q : ℕ} (hm : m < l.length) :
    l[m] ∈ (l.take q).drop p ↔ p ≤ m ∧ m < q := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,hi⟩
    rw [List.getElem?_drop,List.getElem?_take] at hi
    split_ifs at hi with h
    obtain ⟨h1,h2⟩ := List.getElem?_eq_some_iff.1 hi
    have := (hl.getElem_inj_iff).1 h2
    omega
  · rintro ⟨h1,h2⟩
    refine ⟨m-p,?_⟩
    rw [List.getElem?_drop,List.getElem?_take,ite_eq_left (by omega)]
    rw [show p+(m-p) = m by omega]
    exact List.getElem?_eq_getElem hm

/-- The side lengths see the rim only through its length. -/
theorem frameAt_lengths (l : List ℕ) (s t : ℕ) :
    (frameAt l s t).lengths = P800.canonicalSplit l.length s t := by
  simp only [P800.canonicalSplit,frameAt,S08.SlotFrame.lengths,List.length_reverse,List.length_drop,
    List.length_take,List.length_rotate,List.length_range]

variable {n : ℕ} {x : FiniteSample n}

/-- What is common to a birth and to a window at the root. -/
structure Start (k : ℕ) (w : P657.Window) (s : ℕ)
    (c : FanCaller (ST1.representative x.1.1)) : Prop where
  nodup : c.disk.boundary.Nodup
  length : c.disk.boundary.length = k
  source : c.sourceIndex = s
  lt : s < k
  rim : c.originalRim = c.disk.boundary.rotate s
  elig : ∀ t (_ : t < k) (h : (t+s) % k < c.disk.boundary.length),
    c.disk.boundary[(t+s) % k] ∈ c.eligible ↔ (w.getD (0,k)).1 ≤ t ∧ t < (w.getD (0,k)).2

variable {k s : ℕ} {w : P657.Window} {c : FanCaller (ST1.representative x.1.1)}

theorem Start.targetAt (h : Start k w s c) (j : ℕ) :
    c.targetAt x j = c.disk.boundary[(slot k (targetSeed x.2 c.poolKey j) + s) % k]? := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h.lt
  have hl : c.originalRim.length = k := by rw [h.rim,List.length_rotate,h.length]
  have hsl : slot k (targetSeed x.2 c.poolKey j) < k := Nat.mod_lt _ hk
  unfold FanCaller.targetAt
  rw [hl]
  simp only [cyclicSlot,dite_eq_left hk]
  change c.originalRim[slot k (targetSeed x.2 c.poolKey j)]? = _
  rw [h.rim,List.getElem?_rotate (by rw [h.length]; exact hsl),h.length]

theorem Start.good (h : Start k w s c) (j : ℕ) :
    (∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active) ↔
      Eligible k w (slot k (targetSeed x.2 c.poolKey j)) := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h.lt
  rw [h.targetAt j]
  generalize ht : slot k (targetSeed x.2 c.poolKey j) = t
  have htk : t < k := ht ▸ Nat.mod_lt _ hk
  have hm : (t+s) % k < c.disk.boundary.length := by rw [h.length]; exact Nat.mod_lt _ hk
  have hs : s < c.disk.boundary.length := by rw [h.length]; exact h.lt
  have ha : c.active = c.disk.boundary[s] := by
    simp only [FanCaller.active,h.source,List.getElem?_eq_getElem hs,Option.getD_some]
  rw [List.getElem?_eq_getElem hm]
  have hne : c.disk.boundary[(t+s) % k] ≠ c.active ↔ 0 < t := by
    rw [ha,Ne,h.nodup.getElem_inj_iff,← not_iff_not,not_not,not_lt,Nat.le_zero]
    have hsk := h.lt
    constructor
    · intro he
      rcases lt_or_ge (t+s) k with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at he; omega
      · rw [Nat.mod_eq_sub_mod h1,Nat.mod_eq_of_lt (by omega)] at he; omega
    · rintro rfl
      rw [Nat.zero_add,Nat.mod_eq_of_lt hsk]
  constructor
  · rintro ⟨v,hv,h1,h2⟩
    cases hv
    exact ⟨hne.1 h2,(h.elig t htk hm).1 h1⟩
  · rintro ⟨h1,h2⟩
    exact ⟨_,rfl,(h.elig t htk hm).2 h2,hne.2 h1⟩

theorem Start.target (h : Start k w s c) (r : ℝ)
    (hg : 0 < firstSlot k w (r,targetSeed x.2 c.poolKey)) :
    c.target x = c.disk.boundary[(firstSlot k w (r,targetSeed x.2 c.poolKey) + s) % k]? := by
  have he : ∃ j, Eligible k w (slot k (targetSeed x.2 c.poolKey j)) := by
    by_contra hn
    simp only [firstSlot,dite_eq_right hn,lt_irrefl] at hg
  have he' : ∃ j, ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active :=
    he.imp fun j => (h.good j).2
  unfold FanCaller.target
  rw [dite_eq_left he',h.targetAt]
  have hf : Nat.find he' = Nat.find he := by
    apply le_antisymm
    · exact Nat.find_min' _ ((h.good _).2 (Nat.find_spec he))
    · exact Nat.find_min' _ ((h.good _).1 (Nat.find_spec he'))
  rw [hf]
  simp only [firstSlot,dite_eq_left he]

/-- Absolute target slot, as a function of the root numbers alone. -/
def targetSlot (k : ℕ) (w : P657.Window) (z : Numbers) : ℕ :=
  (firstSlot k w z + sourceSlot k w z) % k

theorem Start.readout (h : Start k w s c) (r : ℝ)
    (hg : 0 < firstSlot k w (r,targetSeed x.2 c.poolKey)) :
    callerSplit x c = P800.canonicalSplit k s
      ((firstSlot k w (r,targetSeed x.2 c.poolKey) + s) % k) ∧
    callerTrace x c = routeTrace x c.disk s
      ((firstSlot k w (r,targetSeed x.2 c.poolKey) + s) % k) := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h.lt
  have ht := h.target r hg
  generalize firstSlot k w (r,targetSeed x.2 c.poolKey) = t at *
  have hm : (t+s) % k < c.disk.boundary.length := by rw [h.length]; exact Nat.mod_lt _ hk
  rw [List.getElem?_eq_getElem hm] at ht
  have hi : c.disk.boundary.idxOf c.disk.boundary[(t+s) % k] = (t+s) % k :=
    h.nodup.idxOf_getElem _ _
  constructor
  · unfold callerSplit
    rw [ht,Option.getD_some,hi,h.source,frameAt_lengths,h.length]
  · unfold callerTrace
    rw [ht]
    simp only [hi,h.source]

theorem start_root {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w) (hk : 0 < D.1) :
    Start (x := seeded J u) D.1 w (sourceSlot D.1 w (P657.numbersAt J.interior.key u))
      (startCaller J u w) := by
  have hn : J.interior.boundary.Nodup := P656.boundary_nodup _
    (J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  have hl : J.interior.boundary.length = D.1 := P656.boundary_length _
  cases w with
  | none =>
    have hc : ((cyclicSlot J.interior.filling.1 (sourceSeed u J.interior.key)).map Fin.val).getD 0 =
        slot D.1 (sourceSeed u J.interior.key) := by
      change ((cyclicSlot D.1 (sourceSeed u J.interior.key)).map Fin.val).getD 0 = _
      simp only [cyclicSlot,dite_eq_left hk,Option.map_some,Option.getD_some,slot]
    refine ⟨hn,hl,hc,Nat.mod_lt _ hk,?_,?_⟩
    · exact congrArg (J.interior.boundary.rotate) hc
    · intro t ht h
      exact ⟨fun _ => ⟨Nat.zero_le _,ht⟩,fun _ => List.getElem_mem _⟩
  | some p =>
    refine ⟨hn,hl,rfl,hk,(List.rotate_zero _).symm,?_⟩
    intro t ht h
    refine (mem_window hn h).trans ?_
    simp only [sourceSlot,Nat.add_zero,Nat.mod_eq_of_lt ht,Option.getD_some]

/-- Put the split, the word, the numbers and the fillings into their places. -/
def glue (k s t : ℕ) (z : Numbers) (p : List F14.Step × P800.Fillings) :
    P800.Observation × P800.Fillings :=
  (((P800.canonicalSplit k s t,p.1),z),p.2)

theorem root_eq_glue (D : S08.Filling) (hk : 0 < D.1) (u : Seeds) (w)
    (hg : 0 < firstSlot D.1 w (rootNumbers (D,u))) :
    (P800.observation w (D,u),P657.fillings w (D,u)) =
      glue D.1 (sourceSlot D.1 w (rootNumbers (D,u))) (targetSlot D.1 w (rootNumbers (D,u)))
        (rootNumbers (D,u))
        (P800.routeReadout D (sourceSlot D.1 w (rootNumbers (D,u)))
          (targetSlot D.1 w (rootNumbers (D,u))) u) := by
  obtain ⟨J,hJ,-⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D hk).1
  have hr : rootNumbers (D,u) = P657.numbersAt J.interior.key u := by
    simp only [rootNumbers,hJ]; rfl
  have hp : (startCaller J u w).poolKey = J.interior.key := by cases w <;> rfl
  have hd : (startCaller J u w).disk = J.interior := by cases w <;> rfl
  rw [hr] at hg
  obtain ⟨h1,h2⟩ := (start_root J u w hk).readout (sourceSeed u J.interior.key)
    (by rw [hp]; exact hg)
  rw [hp] at h1 h2
  rw [hd] at h2
  have hf : P657.fillings w (D,u) = P480.seqOf
      ((callerTrace (seeded J u) (startCaller J u w)).map (fun a => a.child.filling)) := by
    funext i
    simp only [P657.fillings,hJ,P480.seqOf,List.getElem?_map]
    rfl
  have ho : P800.observation w (D,u) = ((callerSplit (seeded J u) (startCaller J u w),
      (callerTrace (seeded J u) (startCaller J u w)).map (·.step)),rootNumbers (D,u)) := by
    simp only [P800.observation,P800.wordOf,rootRecord,hJ,callerSteps]
  rw [hf,ho,h1,h2,hr]
  simp only [glue,P800.routeReadout,hJ,targetSlot]
  rfl

end CriticalFK.P960

#print axioms CriticalFK.P960.root_eq_glue
