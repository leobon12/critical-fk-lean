import CriticalFK.P1558Slots
import CriticalFK.P1558Defs
import CriticalFK.P799Boundary

/-! P1558: a bridge seen from a target in the detached disk. The two pieces change places, and the
route goes on from the slot of the detached disk next to the paired slot. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1558
open I01 S03 S08 P656 P659 P1291 P799

variable {k : ℕ} {x : FiniteSample k}

/-- The slot rule of a bridge contains its length rule. -/
theorem bridge_length {b c : SlotFrame} {s j p} (h : applySlot b (.bridge s j p) = some c) :
    S08.lengthStep b.lengths (.bridge s j) = some c.lengths := by
  change bridgeSlots b s j p = some c at h
  rw [P160.bridge_eq] at h
  split_ifs at h with h1 h2
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, a, ha, h⟩ := h
  split_ifs at h with h3
  cases h
  cases s
  · refine (ite_eq_left h2).trans ?_
    simp only [SlotFrame.lengths, SideLengths.get, SideLengths.set, SlotFrame.replace,
      SlotFrame.sideList, List.length_take] at h2 ⊢
    congr 2; omega
  · refine (ite_eq_left h2).trans ?_
    simp only [SlotFrame.lengths, SideLengths.get, SideLengths.set, SlotFrame.replace,
      SlotFrame.sideList, List.length_take] at h2 ⊢
    congr 2; omega

/-- The other piece, and the slots, for list positions: `X` is the side of the bridge, `Y` the other
side, `g = X[i]`, the detached slots are those from `m - j` on. -/
theorem switch_slot {s : F14.Side} {f g f' : SlotFrame} {i j p u : ℕ} (H : Fork s i f g)
    (hf : f.Valid) (hi : applySlot f (.bridge s j p) = some f')
    (hij : (f.sideList s).length - j ≤ i) (hu : (f.sideList s)[(f.sideList s).length - j]? = some u)
    (hgu : g.target ≠ u) :
    ∃ g', applySlot g (.bridge s.other f'.lengths.perimeter p) = some g' ∧ g'.active = u ∧
      g'.target = g.target ∧ g'.sideList s = (f.sideList s).drop (i + 1) ∧
      g'.sideList s.other = (((f.sideList s).take i).drop ((f.sideList s).length - j + 1)).reverse ∧
      g'.lengths.perimeter = j := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := side_nodup hf s
  have hm : g.target ∈ f.sideList s := List.mem_of_getElem? H.target
  have hga : g.active ≠ g.target := by rw [H.active]; exact fun e => n2 (e ▸ hm)
  have hlt := H.lt
  have huniq {l : ℕ} (hl : (f.sideList s)[l]? = some g.target) : l = i := by
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 hl
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 H.target
    exact n1.getElem_inj_iff.1 (q1.trans q2.symm)
  change bridgeSlots f s j p = some f' at hi
  rw [P160.bridge_eq, ite_eq_right n5] at hi
  split_ifs at hi with h2
  simp only [Option.bind_eq_some_iff] at hi
  obtain ⟨d, hd, a, ha, hi⟩ := hi
  split_ifs at hi with h3
  obtain ⟨rfl, h3, h4⟩ := h3
  cases hi
  have hne : i ≠ (f.sideList s).length - j := fun e => hgu (by
    have := H.target; rw [e, hu] at this; exact (Option.some.inj this).symm)
  have hlt' : i < (f.sideList s).length := hlt
  set o := (f.sideList s.other).length with ho
  have hper : (f.replace s ((f.sideList s).take ((f.sideList s).length - j - 2)) a).lengths.perimeter =
      (f.sideList s).length - j - 2 + o + 2 := by
    rw [ho]; cases s <;> simp [SlotFrame.replace, SlotFrame.lengths, SideLengths.perimeter,
      SlotFrame.sideList, F14.Side.other] <;> omega
  rw [hper]
  have hl : (g.sideList s.other).length = o + (i + 1) := H.far_length
  have hA : (((f.sideList s).take i).reverse).length = i := by simp; omega
  have hfar (r : ℕ) (hr : r < i) : (g.sideList s.other)[r]? = (f.sideList s)[i - 1 - r]? := by
    rw [H.far, List.getElem?_append_left (by omega), List.getElem?_reverse (by rw [List.length_take]; omega),
      List.length_take, List.getElem?_take_of_lt (by omega)]
    congr 1; omega
  change ∃ g', bridgeSlots g s.other _ d = some g' ∧ _
  rw [P160.bridge_eq, ite_eq_right hga, ite_eq_left (by omega), hl,
    show o + (i + 1) - ((f.sideList s).length - j - 2 + o + 2) - 1 = i - ((f.sideList s).length - j) by omega,
    show o + (i + 1) - ((f.sideList s).length - j - 2 + o + 2) - 2 = i - ((f.sideList s).length - j) - 1 by omega,
    hfar _ (by omega), hfar _ (by omega),
    show i - 1 - (i - ((f.sideList s).length - j)) = (f.sideList s).length - j - 1 by omega,
    show i - 1 - (i - ((f.sideList s).length - j) - 1) = (f.sideList s).length - j by omega, hd, hu]
  have hdg : d ≠ g.target := fun e => by have := huniq (e ▸ hd); omega
  refine ⟨_, by simp only [Option.bind_some]; exact ite_eq_left ⟨trivial, hdg, hgu.symm⟩,
    by simp, by simp, ?_, ?_, ?_⟩
  · rw [replace_other']; exact H.near
  · rw [replace_same, H.far, List.take_append_of_le_length (by omega), List.take_reverse,
      List.length_take]
    congr 2; omega
  · have h1 : ((g.replace s.other ((g.sideList s.other).take (i - ((f.sideList s).length - j) - 1)) u).sideList s).length =
        (f.sideList s).length - (i + 1) := by rw [replace_other', H.near, List.length_drop]
    have h2 : ((g.replace s.other ((g.sideList s.other).take (i - ((f.sideList s).length - j) - 1)) u).sideList
        s.other).length = i - ((f.sideList s).length - j) - 1 := by
      rw [replace_same, List.length_take, hl]; omega
    rw [← lengths_side] at h1 h2
    generalize (g.replace s.other ((g.sideList s.other).take (i - ((f.sideList s).length - j) - 1)) u).lengths = b at h1 h2
    have : b.perimeter = b.get s + b.get s.other + 2 := by
      cases s <;> simp [SideLengths.perimeter, SideLengths.get, F14.Side.other] <;> omega
    omega

/-- **The second target goes into the detached disk** of a bridge. -/
theorem switch_event {z : PeelState (ST1.representative x.1.1)} {a} (ha : IsPeelEvent x z a) {g u : ℕ}
    (h0 : g ∈ z.disk.boundary) (h1 : g ∈ a.child.boundary) {s j} (hs : a.step = .bridge s j)
    (hu : (z.frame.sideList s)[(z.frame.sideList s).length - j]? = some u) (hgu : g ≠ u) :
    ∃ (f f' : SlotFrame) (b : PeelEvent (ST1.representative x.1.1)), f.target = g ∧
      f.active = z.frame.active ∧ IsPeelEvent x ⟨z.disk, f⟩ b ∧ b.after = ⟨a.child, f'⟩ ∧ f'.active = u := by
  have hC := bridgeBoundaries_of k x z a ha s j hs
  have hinj := event_child_injective ha
  have hz := ha.1
  obtain ⟨i, hi, hgi⟩ := (P1230.mem_bridgeList _ _ _ _).1 (hC ▸ h1)
  obtain ⟨n1, n2, n3, n4, n5⟩ := side_nodup hz.2.1 s
  have hgm : g ∈ z.frame.sideList s := List.mem_of_getElem? hgi
  have hga : g ≠ z.frame.active := fun e => n2 (e ▸ hgm)
  have hgt : g ≠ z.frame.target := fun e => n3 (e ▸ hgm)
  obtain ⟨f, H, rfl⟩ : ∃ f, Fork s i z.frame f ∧ f.target = g := by
    obtain ⟨s', h, f, H, hf⟩ := fork_exists ((mem_boundary_slots hz).1 h0) hga hgt
    have h2 : (z.frame.sideList s')[h]? = some g := hf ▸ H.target
    obtain ⟨rfl, rfl⟩ := P1230.sides_disjoint hz.2.1 h2 hgi
    exact ⟨f, H, hf⟩
  have hfv := H.valid hz
  rcases a with ⟨step, inst, C, Z⟩
  obtain ⟨-, hZ, hsl, hle, hm⟩ := ha
  dsimp only at hs hC hinj hZ hsl hle hm h1 ⊢
  subst hs
  cases inst with
  | face => cases hm
  | bridge s' j' p =>
    obtain ⟨rfl, rfl, hj, hB, hd⟩ := hm
    obtain ⟨g', hg', hact, htar, hnear, hfar, hper⟩ := switch_slot H hz.2.1 hsl hi hu hgu
    have hZp : Z.disk.filling.1 = Z.frame.lengths.perimeter := valid_perimeter hZ
    have hlt := H.lt
    have hjl : j ≤ (z.frame.sideList s).length := by
      have := boundary_length C
      rw [hC] at this
      cases s <;> simp [bridgeList] at this <;> omega
    have hne : (z.frame.sideList s).length - j ≠ i := fun e => hgu (by
      rw [e, H.target] at hu; exact Option.some.inj hu)
    -- the boundary of the detached disk, cut at the new active slot and at the target
    have hsplit : (z.frame.sideList s).drop ((z.frame.sideList s).length - j) =
        u :: (((z.frame.sideList s).take i).drop ((z.frame.sideList s).length - j + 1) ++
          f.target :: (z.frame.sideList s).drop (i + 1)) := by
      obtain ⟨hu1, hu2⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨hg1, hg2⟩ := List.getElem?_eq_some_iff.1 hgi
      rw [List.drop_eq_getElem_cons hu1, hu2]
      congr 1
      generalize (z.frame.sideList s).length - j = M at hi hne
      have e : z.frame.sideList s = (z.frame.sideList s).take i ++ f.target ::
          (z.frame.sideList s).drop (i + 1) := by
        rw [← hg2, List.cons_getElem_drop_succ, List.take_append_drop]
      conv_lhs => rw [e]
      rw [List.drop_append_of_le_length (by simp; omega)]
    have hval : (PeelState.mk C g').Valid := by
      have hrim : ∃ l, C.boundary.rotate l = g'.slots.reverse := by
        obtain ⟨t', a', le, ri⟩ := g'
        dsimp only at hact htar
        subst hact htar
        rw [hC]
        cases s with
        | left =>
          simp only [SlotFrame.sideList, F14.Side.other] at hnear hfar hsplit
          subst hnear hfar
          simp only [bridgeList, SlotFrame.sideList]
          rw [hsplit]
          refine ⟨(z.frame.left.drop (i + 1)).length + 1, ?_⟩
          rw [show ∀ A B : List ℕ, (a' :: (A ++ f.target :: B)).reverse =
            (B.reverse ++ [f.target]) ++ (A.reverse ++ [a']) by intro A B; simp]
          rw [show (z.frame.left.drop (i + 1)).length + 1 =
            ((z.frame.left.drop (i + 1)).reverse ++ [f.target]).length by simp]
          rw [List.rotate_append_length_eq]
          simp [SlotFrame.slots]
        | right =>
          simp only [SlotFrame.sideList, F14.Side.other] at hnear hfar hsplit
          subst hnear hfar
          simp only [bridgeList, SlotFrame.sideList]
          rw [hsplit]
          generalize ((z.frame.right.take i).drop (z.frame.right.length - j + 1)) = A
          generalize z.frame.right.drop (i + 1) = B
          refine ⟨(a' :: (A ++ [f.target])).length, ?_⟩
          rw [show a' :: (A ++ f.target :: B) = (a' :: (A ++ [f.target])) ++ B by simp,
            List.rotate_append_length_eq]
          simp [SlotFrame.slots]
      obtain ⟨l, hl⟩ := hrim
      refine ⟨hinj, ?_, l, hl.symm⟩
      have : g'.slots.reverse.Nodup := hl ▸ List.nodup_rotate.2 (boundary_nodup _ hinj)
      exact List.nodup_reverse.1 this
    refine ⟨f, g', ⟨.bridge s.other Z.frame.lengths.perimeter, .bridge s.other Z.frame.lengths.perimeter p,
      Z.disk, ⟨C, g'⟩⟩, rfl, H.active, ⟨hfv, hval, hg', ?_, rfl, rfl, hZp.symm, ?_, ?_⟩, rfl, hact⟩
    · exact bridge_length hg'
    · have key : ∀ {A B : EmbeddedDisk (ST1.representative x.1.1)}, EmbeddedBridge z A B →
          EmbeddedBridge ⟨z.disk, f⟩ A B := fun ⟨e, ⟨a1, a2, a3, a4⟩, h⟩ =>
        ⟨e, ⟨a1, a2, a3, a4.trans H.active.symm⟩, h⟩
      cases s
      · exact key (by simpa using hB)
      · exact key (by simpa using hB)
    · obtain ⟨d, h3, h4⟩ := hd
      exact ⟨d, h3.trans H.active.symm, h4⟩

/-- For a right bridge slot 0 of the detached disk is the right start. -/
theorem goes_right {e : PeelEvent (ST1.representative x.1.1)} {j : ℕ} (he : e.step = .bridge .right j)
    {u : ℕ} (hu : e.child.boundary[0]? = some u) : Goes x e u := by
  intro z s j' hz hs
  rw [he] at hs
  cases hs
  rw [bridgeBoundaries_of k x z e hz _ _ he] at hu
  simpa [bridgeList, List.getElem?_drop] using hu

end CriticalFK.P1558
