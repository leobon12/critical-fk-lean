import CriticalFK.P798Plan
import CriticalFK.P656Initial

/-! P953: at a good record of root numbers, the split and the word of the root caller are the numerical
split and the physical word along the fixed route. Deterministic. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P953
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

theorem frameAt_lengths (l : List ℕ) {s t : ℕ} (hs : s < l.length) (ht : 0 < t)
    (htl : t < l.length) :
    (frameAt l s ((s+t) % l.length)).lengths = relativeSplit l.length t := by
  have hv : (s + l.length - ((s+t) % l.length) % l.length) % l.length = l.length - t := by
    rw [Nat.mod_mod]
    rcases lt_or_ge (s+t) l.length with h | h
    · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show s+t-l.length < l.length by omega)]
      rw [show s + l.length - (s+t-l.length) = (l.length - t) + l.length by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  simp only [frameAt,S08.SlotFrame.lengths,relativeSplit,hv,List.length_reverse,List.length_drop,
    List.length_take,List.length_rotate,S08.SideLengths.mk.injEq]
  omega

variable {n : ℕ} {x : FiniteSample n}

/-- What is common to a birth and to a window at the root. -/
structure Start (k : ℕ) (w : Option (ℕ × ℕ)) (s : ℕ)
    (c : FanCaller (ST1.representative x.1.1)) : Prop where
  nodup : c.disk.boundary.Nodup
  length : c.disk.boundary.length = k
  source : c.sourceIndex = s
  lt : s < k
  rim : c.originalRim = c.disk.boundary.rotate s
  elig : ∀ t (_ : t < k) (h : (t+s) % k < c.disk.boundary.length),
    c.disk.boundary[(t+s) % k] ∈ c.eligible ↔ (w.getD (0,k)).1 ≤ t ∧ t < (w.getD (0,k)).2

variable {k s : ℕ} {w : Option (ℕ × ℕ)} {c : FanCaller (ST1.representative x.1.1)}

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

theorem Start.readout (h : Start k w s c) (r : ℝ)
    (hg : 0 < firstSlot k w (r,targetSeed x.2 c.poolKey))
    (hg' : firstSlot k w (r,targetSeed x.2 c.poolKey) < k) :
    callerSplit x c = numberSplit k w (r,targetSeed x.2 c.poolKey) ∧
    callerSteps x c = (routeTrace x c.disk s
      ((s + firstSlot k w (r,targetSeed x.2 c.poolKey)) % k)).map (·.step) := by
  have hk : 0 < k := by omega
  have ht := h.target r hg
  unfold numberSplit
  generalize firstSlot k w (r,targetSeed x.2 c.poolKey) = t at *
  have hm : (t+s) % k < c.disk.boundary.length := by rw [h.length]; exact Nat.mod_lt _ hk
  rw [List.getElem?_eq_getElem hm] at ht
  have hi : c.disk.boundary.idxOf c.disk.boundary[(t+s) % k] = (s+t) % k := by
    rw [h.nodup.idxOf_getElem,Nat.add_comm]
  constructor
  · unfold callerSplit
    rw [ht,Option.getD_some,hi,h.source]
    have := frameAt_lengths c.disk.boundary (s := s) (t := t)
      (by rw [h.length]; exact h.lt) hg (by rw [h.length]; exact hg')
    rwa [h.length] at this
  · unfold callerSteps callerTrace
    rw [ht]
    simp only [hi,h.source]

theorem start_root {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w) (hk : 0 < D.1)
    (hw : P657.ValidWindow D.1 w) :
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

/-- The root record at good numbers. -/
theorem rootRecord_good (D : S08.Filling) (hk : 0 < D.1) (u : Seeds) (w)
    (hw : P657.ValidWindow D.1 w) (hg : GoodNumbers D.1 w (rootNumbers (D,u))) :
    (rootRecord w (D,u)).1 = numberSplit D.1 w (rootNumbers (D,u)) ∧
    (rootRecord w (D,u)).2.1 = fixedWord (sourceSlot D.1 w (rootNumbers (D,u)))
      (firstSlot D.1 w (rootNumbers (D,u))) (D,u) := by
  obtain ⟨J,hJ,-⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D hk).1
  have hr : rootNumbers (D,u) = P657.numbersAt J.interior.key u := by
    simp only [rootNumbers,hJ]; rfl
  rw [hr] at hg ⊢
  have hp : (startCaller J u w).poolKey = J.interior.key := by cases w <;> rfl
  have hd : (startCaller J u w).disk = J.interior := by cases w <;> rfl
  have h := (start_root J u w hk hw).readout (sourceSeed u J.interior.key)
    (by rw [hp]; exact hg.2.1) (by rw [hp]; exact hg.2.2)
  rw [hp,hd] at h
  simp only [rootRecord,fixedWord,hJ]
  exact h

end CriticalFK.P953
