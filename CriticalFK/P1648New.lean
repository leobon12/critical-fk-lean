import CriticalFK.P1648Born
import CriticalFK.P1647Track

/-! P1648: where a label which is new after a step can be seen again. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1648
open I01 S08 S03 P799 P873 P872 P865 P1514

variable {x : PalmSample} {n a : S12.Address}

theorem zero_state {c} (hc : mosaicCaller x n = some c) : ∃ z, mosaicState x n 0 = some z ∧ z.disk = c.disk :=
  ⟨_, P874.requestState_zero hc, rfl⟩

/-- Darts with labels of `E` are slots: this passes to all later states. -/
theorem old_run {E : List ℕ} {c} (hc : mosaicCaller x n = some c) (h : OldBoundary E c.disk) {l : ℕ} {w} (hw : mosaicState x n l = some w) :
    OldBoundary E w.disk := by
  obtain ⟨z, hz, hd⟩ := zero_state hc
  exact P1647.old_state hc (Nat.zero_le _) hz hw (hd ▸ h)

/-- The child `s` is the caller of the event at its birth. -/
theorem birth_call {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (c : _) (e : PeelEvent (ST1.representative x.2.1.1.1)), mosaicCaller x n = some c ∧ (mosaicTrace x n)[birthStep x n s]? = some e ∧
      d = detachedCaller x.2.1 c e ∧ ((∃ a b, e.step = .face a b) ↔ OfKind true s) := by
  obtain ⟨e, c, hc, he, h1, -, -, hk⟩ := birth_data h
  refine ⟨c, e, hc, he, ?_, hk⟩
  have h0 := h
  rw [mosaicCaller_child] at h
  obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have ht : callerTrace x.2.1 c = mosaicTrace x n := by rw [mosaicTrace, hc]; rfl
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, κ, r⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  rw [ht] at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  have hj' : (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some j := hj
  have hb : birthStep x n s = j := by simp [birthStep, h2, hj']
  rw [hb, he'] at he
  cases he
  cases h
  rfl

theorem old_child {E : List ℕ} {c} (hc : mosaicCaller x n = some c) {l : ℕ} {z e} (hz : mosaicState x n l = some z)
    (he : (mosaicTrace x n)[l]? = some e) (h : OldBoundary E z.disk) : OldBoundary E e.child := by
  obtain ⟨z', hz', hpe, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨f, hf, h1⟩ := (P659.event_sub hpe).1
  exact oldBoundary_sub h hf h1

/-- The same for all disks below. -/
theorem old_down {E : List ℕ} {c c'} (hc : mosaicCaller x a = some c) (h : OldBoundary E c.disk) (hu : Under a n)
    (hc' : mosaicCaller x n = some c') : OldBoundary E c'.disk := by
  induction hu generalizing c' with
  | refl => cases hc.symm.trans hc'; exact h
  | @tail u v _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    obtain ⟨d, l, e, hd, he, h1⟩ := child_step hc'
    obtain ⟨z, hz, -⟩ := step_data hd he
    rw [h1]
    exact old_child hd hz he (old_run hd (ih hd) hz)

/-- **A label which is new after the state `z` of `n`** is seen only below `n`, or at later states of `n`. -/
theorem new_seen {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} (S : Sit x P q m) (B : Births x q) (hn : Named q n) (ha : Named q a)
    {i0 : ℕ} {z} (hz : mosaicState x n i0 = some z) {d} (hd : d ∈ range z.disk.dart) (hv : sideNumber d ∉ z.disk.boundary)
    {l : ℕ} {w} (hw : mosaicState x a l = some w) (hm : sideNumber d ∈ w.disk.boundary) :
    (a = n ∧ i0 < l) ∨ ∃ s, Under (child n s) a := by
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨ca, hca⟩ := S.caller ha
  have hdn : d ∈ nameDarts x n := st_sub hc i0 ⟨z, hz, hd⟩
  have hwd : d ∈ range w.disk.dart := by
    obtain ⟨d', h1, h2⟩ := P1647.slot_of hm
    rwa [P656.sideNumber_injective h2] at h1
  have hda : d ∈ nameDarts x a := st_sub hca l ⟨w, hw, hwd⟩
  have h0 : 0 < (mosaicTrace x a).length := by
    obtain ⟨l, e, t, -, he, -⟩ := S.flag a ha .zero trivial
    exact (Nat.zero_le l).trans_lt (List.getElem?_eq_some_iff.1 he).1
  have hwi : OldBoundary w.disk.boundary w.disk := oldBoundary_of_subset (P1647.valid_state hca h0 hw).1 fun _ h => h
  have stop : OldBoundary w.disk.boundary z.disk → False := fun h => hv (P1647.old_mem h hm ⟨d, hd, rfl⟩)
  rcases nest S B hn ha with rfl | ⟨s, hu⟩ | ⟨s, hu⟩ | h
  · refine .inl ⟨rfl, ?_⟩
    by_contra hl
    exact stop (P1647.old_state hc (not_lt.1 hl) hw hz hwi)
  · exact .inr ⟨s, hu⟩
  · exfalso
    obtain ⟨d', hd', hsub⟩ := under_some hu hc
    obtain ⟨c1, e, hc1, he, h1, -⟩ := birth_call hd'
    obtain rfl := Option.some.inj (hca.symm.trans hc1)
    obtain ⟨e', -, -, he', -, h2, h3, -⟩ := birth_data hd'
    rcases Nat.lt_or_ge (birthStep x a s) l with hl | hl
    · refine Set.disjoint_left.mp (at_st hca hl) (h3 (h2 ▸ hsub hdn)) ⟨w, hw, hwd⟩
    · obtain ⟨y, hy, -⟩ := step_data hca he
      have h4 := old_child hca hy he (P1647.old_state hca hl hw hy hwi)
      have h5 : OldBoundary w.disk.boundary d'.disk := by rw [h1, P505.detachedCaller_disk]; exact h4
      exact stop (old_run hc (old_down hd' h5 hu hc) hz)
  · exact (Set.disjoint_left.mp h hdn hda).elim

end CriticalFK.P1648
