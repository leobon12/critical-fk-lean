import CriticalFK.P2129Touch
import CriticalFK.P2129Ring
import CriticalFK.P1646
import CriticalFK.P1647Slots
import CriticalFK.P2130Side

/-! P2242: the labels of one side of a state. Labels at consecutive heights have triangles with a common corner (`next_touch`). Labels which one step makes
lie in a slice of its ring which is as long as the difference of their heights (`made_slice`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2242
open I01 S03 S08 P872

/-- Places of neighbours: the side list with the active slot at its end, seen in the reversed list of slots. -/
theorem next_slots (b : SlotFrame) (s : F14.Side) {y u v : ℕ} (hu : (b.sideList s ++ [b.active])[y]? = some u) (hv : (b.sideList s ++ [b.active])[y+1]? = some v) :
    ∃ q, (b.slots.reverse[q]? = some u ∧ b.slots.reverse[q+1]? = some v) ∨ (b.slots.reverse[q]? = some v ∧ b.slots.reverse[q+1]? = some u) := by
  have l2 := (List.getElem?_eq_some_iff.1 hv).1
  cases s with
  | right =>
    refine ⟨y, .inl ?_⟩
    have e : b.slots.reverse = (b.right ++ [b.active]) ++ (b.left.reverse ++ [b.target]) := by simp [SlotFrame.slots]
    simp only [SlotFrame.sideList] at hu hv l2
    rw [e, List.getElem?_append_left (by omega), List.getElem?_append_left l2]
    exact ⟨hu, hv⟩
  | left =>
    simp only [SlotFrame.sideList] at hu hv l2
    have e : b.slots = (b.target :: (b.left ++ [b.active])) ++ b.right.reverse := by simp [SlotFrame.slots]
    have h1 : b.slots[y+1]? = some u := by
      rw [e, List.getElem?_append_left (by rw [List.length_cons]; omega), List.getElem?_cons_succ]; exact hu
    have h2 : b.slots[y+2]? = some v := by
      rw [e, List.getElem?_append_left (by rw [List.length_cons]; omega), List.getElem?_cons_succ]; exact hv
    have l3 := (List.getElem?_eq_some_iff.1 h2).1
    refine ⟨b.slots.length - 1 - (y+2), .inr ⟨?_, ?_⟩⟩
    · rw [List.getElem?_reverse (by omega), ← h2]; congr 1; omega
    · rw [List.getElem?_reverse (by omega), ← h1]; congr 1; omega

section scene
open P1856 P2051 P2129
variable {S : Scene}

/-- **Consecutive heights.** -/
theorem next_touch {z : PeelState S.map} (hz : z.Valid) (hD : P659.Located z.disk) {s : F14.Side} {y u v : ℕ}
    (hu : (z.frame.sideList s ++ [z.frame.active])[y]? = some u) (hv : (z.frame.sideList s ++ [z.frame.active])[y+1]? = some v) : Touch S u v := by
  obtain ⟨-, -, i, hi⟩ := hz
  obtain ⟨q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := next_slots z.frame s hu hv <;> rw [hi] at h1 h2
  · exact rot_touch hD h1 h2
  · exact (rot_touch hD h1 h2).symm
end scene

section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

/-- All flags of the triangle over the label V. -/
def Lab {n : ℕ+} (M : ST1.Decorated n) (V : ℕ) : Set (ST1.FlagSphere M.1.val) :=
  {q | ∃ t, sideNumber (M := M) (.inr (triangleOf M t)) = V ∧ q ∈ range (ST1.flagInclusion M.1.val t)}

theorem lab_slice {s : F14.Side} {runs : List ℕ} (hz : Exact z.disk) (h : IsPeelEvent x z e) (hs : e.step = .face s runs) {i V lo hi}
    (hl : (facePanel x z e).label i = some V) (h1 : lo ≤ (facePanel x z e).baseIndex i) (h2 : (facePanel x z e).baseIndex i < hi) :
    Lab (ST1.representative x.1.1) V ⊆ (facePanel x z e).slice lo hi := by
  obtain ⟨φ, R⟩ := P2129.face_ringed hz h hs
  obtain ⟨b, hb⟩ := R.flag i
  rintro q ⟨t, ht, hq⟩
  have h3 := Option.some.inj ((R.label i b).symm.trans hl)
  have h4 : triangleOf _ t = triangleOf _ (φ i b) := Sum.inr.inj (P656.sideNumber_injective (ht.trans h3.symm))
  exact P1312.slice_flag h1 h2 hb h4 hq

/-- Number of the base of a new label. -/
theorem new_base {s : F14.Side} {runs : List ℕ} (hz : Exact z.disk) (h : IsPeelEvent x z e) (hs : e.step = .face s runs) {m V : ℕ}
    (hm : e.after.disk.boundary[m]? = some V) (hV : V ∉ z.disk.boundary) : m + 1 < runs.length ∧
      ∃ i, (facePanel x z e).label i = some V ∧ (facePanel x z e).baseIndex i = if s = .left then m + 1 else runs.length - 1 - (m + 1) := by
  have hF := P1343.event_face h hs
  have hp := P874.valid_pos h.1
  have h1 := (P1646.new_slots hz h.1.1 h.2.1.1 hF hp hm).1 hV
  obtain ⟨ρ, -, ⟨R, S, hR, -, hb, -, -, hl, -⟩⟩ := P1646.face_ring h.1.1 hs hF hp
  obtain ⟨i, hi, hi'⟩ := hR.surj (m+1) h1
  refine ⟨h1, i, ?_, ?_⟩
  · rw [hl i hi, hi', ite_eq_right (by omega), Nat.add_sub_cancel, hm]; rfl
  · rw [hb i hi, hi']; cases s <;> simp

/-- Two new labels at consecutive heights stand side by side in the survivor. -/
theorem new_next (h : IsPeelEvent x z e) (hz : Exact z.disk) {s' : F14.Side} {runs : List ℕ} (hs : e.step = .face s' runs) (ht : z.frame.target = e.after.frame.target)
    {s : F14.Side} {y u v m m' : ℕ} (hu : (e.after.frame.sideList s)[y]? = some u) (hv : (e.after.frame.sideList s)[y+1]? = some v)
    (nu : u ∉ z.disk.boundary) (nv : v ∉ z.disk.boundary) (hm : e.after.disk.boundary[m]? = some u) (hm' : e.after.disk.boundary[m']? = some v) :
    m = m' + 1 ∨ m' = m + 1 := by
  have hF := P1343.event_face h hs
  have hp := P874.valid_pos h.1
  have new {m v} := P1646.new_slots (m := m) (v := v) hz h.1.1 h.2.1.1 hF hp
  have m1 := (new hm).1 nu
  have m2 := (new hm').1 nv
  have hB := P656.boundary_nodup _ h.2.1.1
  -- the target is old
  have hN : runs.length ≤ e.after.disk.boundary.length := by
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (P1232.slots_mem h.2.1 (t := e.after.frame.target) (by simp [SlotFrame.slots]))
    have h1 : ¬ q + 1 < runs.length := fun h' => (new hq).2 h' (ht ▸ P1232.slots_mem h.1 (by simp [SlotFrame.slots]))
    have := (List.getElem?_eq_some_iff.1 hq).1
    omega
  obtain ⟨-, -, i, hi⟩ := h.2.1
  have key : ∀ {q a b ma mb}, e.after.frame.slots.reverse[q]? = some a → e.after.frame.slots.reverse[q+1]? = some b → e.after.disk.boundary[ma]? = some a →
      e.after.disk.boundary[mb]? = some b → ma + 1 < runs.length → mb + 1 < runs.length → mb = ma + 1 := by
    intro q a b ma mb h1 h2 h3 h4 h5 h6
    rw [hi] at h1 h2
    have l1 := (List.getElem?_eq_some_iff.1 h1).1
    have l2 := (List.getElem?_eq_some_iff.1 h2).1
    rw [List.length_rotate] at l1 l2
    rw [List.getElem?_rotate l1] at h1
    rw [List.getElem?_rotate l2] at h2
    have inj {i j : ℕ} {v} (hi : e.after.disk.boundary[i]? = some v) (hj : e.after.disk.boundary[j]? = some v) : i = j :=
      (hB.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1).1 (hi.trans hj.symm)
    have e1 := inj h3 h1
    have e2 := inj h4 h2
    rw [show q + 1 + i = (q + i) + 1 by omega, Nat.add_mod_eq_ite, Nat.mod_eq_of_lt (show 1 < e.after.disk.boundary.length by omega)] at e2
    split_ifs at e2 <;> omega
  have l2 := (List.getElem?_eq_some_iff.1 hv).1
  have l1 := (List.getElem?_eq_some_iff.1 hu).1
  obtain ⟨q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := next_slots e.after.frame s (y := y) (u := u) (v := v) (by rw [List.getElem?_append_left l1]; exact hu)
    (by rw [List.getElem?_append_left l2]; exact hv)
  · exact .inr (key h1 h2 hm hm' m1 m2)
  · exact .inl (key h1 h2 hm' hm m2 m1)

/-- **Labels made by one step** lie in a short slice of its ring. -/
theorem made_slice (h : IsPeelEvent x z e) (hz : Exact z.disk) {s' : F14.Side} {runs : List ℕ} (hs : e.step = .face s' runs)
    (ht : z.frame.target = e.after.frame.target) {s : F14.Side} {y d u v : ℕ} (hu : (e.after.frame.sideList s)[y]? = some u) (hv : (e.after.frame.sideList s)[y+d]? = some v)
    (new : ∀ i ≤ d, ∀ w, (e.after.frame.sideList s)[y+i]? = some w → w ∉ z.disk.boundary) :
    ∃ lo hi, hi ≤ lo + (d + 1) ∧ Lab (ST1.representative x.1.1) u ⊆ (facePanel x z e).slice lo hi ∧ Lab (ST1.representative x.1.1) v ⊆ (facePanel x z e).slice lo hi := by
  have place : ∀ i ≤ d, ∃ w m, (e.after.frame.sideList s)[y+i]? = some w ∧ e.after.disk.boundary[m]? = some w := fun i hi => by
    have l := (List.getElem?_eq_some_iff.1 hv).1
    have h1 := List.getElem?_eq_getElem (l := e.after.frame.sideList s) (show y + i < _ by omega)
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (P1232.slots_mem h.2.1 (P1232.side_slots _ s (List.mem_of_getElem? h1)))
    exact ⟨_, m, h1, hm⟩
  have key : ∀ i ≤ d, ∀ w m m₀, (e.after.frame.sideList s)[y+i]? = some w → e.after.disk.boundary[m]? = some w → e.after.disk.boundary[m₀]? = some u → m ≤ m₀ + i ∧ m₀ ≤ m + i := by
    intro i
    induction i with
    | zero =>
      intro _ w m m₀ h1 h2 h3
      cases hu.symm.trans h1
      have := ((P656.boundary_nodup _ h.2.1.1).getElem?_inj (List.getElem?_eq_some_iff.1 h2).1).1 (h2.trans h3.symm)
      omega
    | succ i ih =>
      intro hi w m m₀ h1 h2 h3
      obtain ⟨w', m', h4, h5⟩ := place i (by omega)
      have := ih (by omega) w' m' m₀ h4 h5 h3
      have := new_next h hz hs ht h4 h1 (new i (by omega) _ h4) (new _ hi _ h1) h5 h2
      omega
  obtain ⟨u', m₀, h1, h2⟩ := place 0 (Nat.zero_le _)
  cases hu.symm.trans h1
  obtain ⟨v', m, h3, h4⟩ := place d le_rfl
  cases hv.symm.trans h3
  have h5 := key d le_rfl v m m₀ hv h4 h2
  obtain ⟨a1, i, a2, a3⟩ := new_base hz h hs h2 (new 0 (Nat.zero_le _) _ hu)
  obtain ⟨b1, j, b2, b3⟩ := new_base hz h hs h4 (new d le_rfl _ hv)
  refine ⟨min ((facePanel x z e).baseIndex i) ((facePanel x z e).baseIndex j), max ((facePanel x z e).baseIndex i) ((facePanel x z e).baseIndex j) + 1, ?_,
    lab_slice hz h hs a2 (min_le_left _ _) (Nat.lt_succ_of_le (le_max_left _ _)), lab_slice hz h hs b2 (min_le_right _ _) (Nat.lt_succ_of_le (le_max_right _ _))⟩
  rw [a3, b3]
  split_ifs <;> omega
end step
end CriticalFK.P2242
#print axioms CriticalFK.P2242.made_slice
#print axioms CriticalFK.P2242.next_touch
