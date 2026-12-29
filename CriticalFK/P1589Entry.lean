import CriticalFK.P1589Defs
import CriticalFK.P564LabelChecks
import CriticalFK.P1291Local
import CriticalFK.P955Fibre

/-! P1589: the caller of an entry in its cap: direction of the cap loop, labels, eligible slots, first target. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S48 P564 P1193 P656 P659 P490

variable {n : ℕ} {D : Disk n} {J : JoinedDisk n D}

/-- The loop around the interior carries the coin of the anchor. -/
theorem cap_outer (hJ : joinedDisk D = some J) (hn : 0 < n) :
    physicalLoopKey (ST1.representative J.sample.1) J.interior.outerFlag =
      physicalLoopKey (ST1.representative J.sample.1) J.anchor := by
  have h := P1118.joined_exact hJ
  let J' : JoinedDisk (⟨n, D⟩ : S08.Filling).1 (⟨n, D⟩ : S08.Filling).2 := J
  obtain ⟨a, ha⟩ := bd_exists D hn 0
  have hs : Slot D a := ⟨0, ha⟩
  have hl := cap_located (D := ⟨n, D⟩) (J := J') h
  have htri : ∃ q, J.interior.dart a = .inr q := by
    cases hd : J.interior.dart a with
    | inl t => exact (hs.uncrossed ((hl.cross a).2 ⟨t, hd⟩)).elim
    | inr q => exact ⟨q, rfl⟩
  obtain ⟨q, hq⟩ := htri
  have ho : J.interior.outerFlag = triangleFlag _ q := by
    unfold EmbeddedDisk.outerFlag
    have : boundaryDart J.interior.filling.2 0 = some a := ha
    rw [this]
    dsimp only
    rw [hq]
  have hr : Ring J' J.interior.outerFlag := by
    have hx : J.darts (J.interior.dart a) = .inl (.inl a) := J.darts.apply_symm_apply _
    rcases darts_next (J := J') h hx with ⟨i, -, h2⟩ | ⟨h1, -⟩
    · refine ⟨(i, true), ?_⟩
      rw [ho, ← h2, hq]
      rfl
    · exact (h1 hs).elim
  exact ring_ind (J := J') h (Q := fun t => physicalLoopKey (ST1.representative J.sample.1) t =
      physicalLoopKey (ST1.representative J.sample.1) J.anchor) rfl
    (fun t _ ht => (physicalLoopKey_eq _ _ _ (P70.link_component _ t)).trans ht)
    (fun t _ ht => (physicalLoopKey_eq _ _ _ (P70.seam_component _ t)).trans ht) hr

theorem cap_direction (hJ : joinedDisk D = some J) (hn : 0 < n) (u : Seeds) (m : EntryMode) :
    physicalDirection (J.sample, entryTape J u m) J.interior.outerFlag = m.2.1.2 := by
  unfold physicalDirection loopSign
  dsimp only
  rw [cap_outer hJ hn]
  cases hc : m.2.1.2 <;> simp [entryTape, hc]
  norm_num

theorem cap_injective : Function.Injective J.interior.dart :=
  J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)

theorem cap_length : J.interior.boundary.length = n := boundary_length J.interior
theorem cap_nodup : J.interior.boundary.Nodup := boundary_nodup _ cap_injective

/-- The rim of an inherited entry, with the slot for the outside. -/
def rim (J : JoinedDisk n D) : List ℕ := J.interior.boundary ++ [8 * (ST4.size J.index : ℕ)]

theorem rim_inside {s : ℕ} (hs : s < n) : (rim J)[s]? = J.interior.boundary[s]? :=
  List.getElem?_append_left (by rw [cap_length]; exact hs)

theorem rim_outside : (rim J)[n]? = some (8 * (ST4.size J.index : ℕ)) := by
  unfold rim
  rw [List.getElem?_append_right cap_length.le, cap_length, Nat.sub_self]
  rfl

theorem slotOf_le (l : Unit ⊕ ℝ) : slotOf n l ≤ n := by
  cases l with
  | inl => exact le_rfl
  | inr r => exact min_le_right _ _

theorem labelSeed_slot (l : Unit ⊕ ℝ) : cyclicSlot (n+1) (labelSeed n l) = some ⟨slotOf n l, Nat.lt_succ_of_le (slotOf_le l)⟩ := by
  cases l with
  | inl => exact slot_of_middle le_rfl
  | inr r => exact slot_of_middle (min_le_right _ _)

theorem slot_at (l : Unit ⊕ ℝ) (N : ℕ) (hN : N = n + 1) :
    ∃ i : Fin N, cyclicSlot N (labelSeed n l) = some i ∧ i.1 = slotOf n l := by
  subst hN
  exact ⟨_, labelSeed_slot l, rfl⟩

section inherited
variable (J) (u v : Seeds) {m : EntryMode} (hm : m.1 = false)
include hm

theorem entry_eq : entryCaller J v m = ⟨J.interior, [2], rim J, J.interior.boundary.filter (fun a =>
    ∃ j r, m.2.2.1 j = .inr r ∧ ⌊r * n⌋₊ = J.interior.boundary.idxOf a), 0, false, false⟩ := by
  unfold entryCaller
  rw [ite_eq_right (by simp [hm])]
  rfl

/-- **Every label is read at its slot.** -/
theorem entry_targetAt (j : ℕ) : (entryCaller J v m).targetAt (J.sample, entryTape J u m) j =
    (rim J)[slotOf n (m.2.2.1 j)]? := by
  rw [entry_eq J v hm]
  have hl : (rim J).length = n + 1 := by simp [rim, cap_length]
  have hs : targetSeed (entryTape J u m) [2] j = labelSeed n (m.2.2.1 j) := by
    unfold targetSeed entryTape
    rw [ite_eq_right (by simp), ite_eq_left ⟨hm, rfl, rfl⟩]
  obtain ⟨i, h1, h2⟩ := slot_at (n := n) (m.2.2.1 j) (rim J).length hl
  unfold FanCaller.targetAt
  simp only [hs, h1, bind, Option.bind]
  rw [← h2]

theorem entry_elig (t : ℕ) : t ∈ (entryCaller J v m).eligible ↔
    t ∈ J.interior.boundary ∧ ∃ j, (entryCaller J v m).targetAt (J.sample, entryTape J u m) j = some t := by
  simp only [entry_targetAt J u v hm]
  rw [entry_eq J v hm]
  simp only [List.mem_filter, decide_eq_true_eq]
  refine and_congr_right fun ht => ?_
  have hi : J.interior.boundary.idxOf t < n := by
    have := List.idxOf_lt_length_iff.2 ht
    rwa [cap_length] at this
  have hg : J.interior.boundary[J.interior.boundary.idxOf t]? = some t := List.getElem?_idxOf ht
  constructor
  · rintro ⟨j, r, h1, h2⟩
    refine ⟨j, ?_⟩
    have h3 : slotOf n (m.2.2.1 j) = J.interior.boundary.idxOf t := by
      rw [h1]; change min ⌊r * n⌋₊ n = _; rw [h2]; exact min_eq_left hi.le
    rw [h3, rim_inside hi, hg]
  · rintro ⟨j, h1⟩
    have h2 : slotOf n (m.2.2.1 j) < n := by
      refine lt_of_le_of_ne (slotOf_le _) fun he => ?_
      rw [he, rim_outside] at h1
      exact (outside_off J.interior).not_mem (Option.some.inj h1 ▸ ht)
    rw [rim_inside h2] at h1
    have h3 : J.interior.boundary.idxOf t = slotOf n (m.2.2.1 j) := by
      obtain ⟨p, hp⟩ := List.getElem?_eq_some_iff.1 h1
      rw [← hp]; exact cap_nodup.idxOf_getElem _ _
    refine ⟨j, ?_⟩
    cases hl : m.2.2.1 j with
    | inl => rw [hl] at h2; exact absurd h2 (lt_irrefl n)
    | inr r =>
      refine ⟨r, rfl, ?_⟩
      rw [h3, hl]
      rw [hl] at h2
      change min ⌊r * n⌋₊ n < n at h2
      change ⌊r * n⌋₊ = min ⌊r * n⌋₊ n
      omega

/-- **The first target.** -/
theorem entry_target (ha : 0 < aim n m) : (entryCaller J v m).target (J.sample, entryTape J u m) = J.interior.boundary[aim n m]? := by
  have hlt := aim_lt ha
  have h0 : 0 < n := by omega
  have hact : (entryCaller J v m).active = J.interior.boundary[0]?.getD 0 := by rw [entry_eq J v hm]; rfl
  have hp : ∀ j, (∃ t, (entryCaller J v m).targetAt (J.sample, entryTape J u m) j = some t ∧ t ∈ (entryCaller J v m).eligible ∧
      t ≠ (entryCaller J v m).active) ↔ 0 < slotOf n (m.2.2.1 j) ∧ slotOf n (m.2.2.1 j) < n := by
    intro j
    have hz : 0 < J.interior.boundary.length := by rw [cap_length]; exact h0
    rw [hact, List.getElem?_eq_getElem hz, Option.getD_some]
    constructor
    · rintro ⟨t, h1, h2, h3⟩
      have h4 := ((entry_elig J u v hm t).1 h2).1
      rw [entry_targetAt J u v hm] at h1
      have h5 : slotOf n (m.2.2.1 j) < n := by
        refine lt_of_le_of_ne (slotOf_le _) fun he => ?_
        rw [he, rim_outside] at h1
        exact (outside_off J.interior).not_mem (Option.some.inj h1 ▸ h4)
      refine ⟨Nat.pos_of_ne_zero fun he => h3 ?_, h5⟩
      rw [rim_inside h5, he, List.getElem?_eq_getElem hz] at h1
      exact (Option.some.inj h1).symm
    · rintro ⟨h1, h2⟩
      have h3 : slotOf n (m.2.2.1 j) < J.interior.boundary.length := by rw [cap_length]; exact h2
      have h4 : (entryCaller J v m).targetAt (J.sample, entryTape J u m) j = some J.interior.boundary[slotOf n (m.2.2.1 j)] := by
        rw [entry_targetAt J u v hm, rim_inside h2, List.getElem?_eq_getElem h3]
      refine ⟨_, h4, (entry_elig J u v hm _).2 ⟨List.getElem_mem _, j, h4⟩, fun he => ?_⟩
      have := cap_nodup.getElem_inj_iff.1 he
      omega
  have ha' := ha
  unfold aim at ha' ⊢
  split_ifs at ha' ⊢ with hex
  · have hex' := hex.imp fun j hj => (hp j).2 hj
    unfold FanCaller.target
    rw [dite_eq_left hex', entry_targetAt J u v hm]
    have hf : Nat.find hex' = Nat.find hex := by
      apply le_antisymm
      · exact Nat.find_min' _ ((hp _).2 (Nat.find_spec hex))
      · exact Nat.find_min' _ ((hp _).1 (Nat.find_spec hex'))
    rw [hf, rim_inside (Nat.find_spec hex).2]
  · exact absurd ha' (by simp)

end inherited

/-- The caller of an entry is good. -/
theorem entry_good (hJ : joinedDisk D = some J) (hn : 0 < n) (u : Seeds) (m : EntryMode) :
    Good (x := (J.sample, u)) (k := J.index) (entryCaller J u m) := by
  have hl := cap_located (D := ⟨n, D⟩) (J := J) (P1118.joined_exact hJ)
  unfold entryCaller
  split_ifs
  · exact ⟨fresh_valid (x := (J.sample, u)) J.interior cap_injective _, hl⟩
  · exact ⟨⟨cap_injective, fun t ht => (List.mem_filter.1 ht).1, .inl hn⟩, hl⟩

end CriticalFK.P1589
