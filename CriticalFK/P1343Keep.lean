import CriticalFK.P1343Ring
import CriticalFK.P865Rings
import CriticalFK.P1118Pieces

/-! P1343: a boundary slot stays on the boundary as long as its dart belongs to the disk. So the
labels of two different rings are different. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1343
open I01 S03 P872 P873 P865

section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
  {e : PeelEvent (ST1.representative x.1.1)}

theorem bridge_keep {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} {D E : EmbeddedDisk M}
    (hz : Function.Injective z.disk.dart) (h : EmbeddedBridge z D E) {v : ℕ} (hv : v ∈ z.disk.boundary) :
    ((∃ d ∈ range D.dart, sideNumber d = v) → v ∈ D.boundary) ∧
    ((∃ d ∈ range E.dart, sideNumber d = v) → v ∈ E.boundary) := by
  obtain ⟨g, ⟨-, hn, hc, -⟩, hD, hE, -⟩ := h
  obtain ⟨b, hb, hbv⟩ := P1312.mem_boundary.mp hv
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    refine P1312.mem_boundary.2 ⟨a, ?_, ha⟩
    rw [hD] at ha
    obtain rfl := hz (P656.sideNumber_injective (hbv.trans ha.symm))
    have hu := hb.uncrossed
    have hx := P1312.next_uncrossed hb
    rw [← hn, ← hc] at hx
    rw [← hc] at hu
    by_contra hs
    simp only [bridgeNext, ite_eq_right (P1312.off hs _)] at hx
    exact hx (P1312.next_crossed hs hu)
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    refine P1312.mem_boundary.2 ⟨a, ?_, ha⟩
    rw [hE] at ha
    obtain rfl := hz (P656.sideNumber_injective (hbv.trans ha.symm))
    have hu := hb.uncrossed
    have hx := P1312.next_uncrossed hb
    rw [← hn, ← hc] at hx
    rw [← hc] at hu
    by_contra hs
    simp only [bridgeNext, ite_eq_right (P1312.off hs _)] at hx
    exact hx (P1312.next_crossed hs hu)

theorem face_keep {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (ST1.representative x.1.1)}
    (hz : Function.Injective z.disk.dart) (h : EmbeddedFace x z s runs D E) {v : ℕ} (hv : v ∈ z.disk.boundary) :
    ((∃ d ∈ range D.dart, sideNumber d = v) → v ∈ D.boundary) ∧
    ((∃ d ∈ range E.dart, sideNumber d = v) → v ∈ E.boundary) := by
  obtain ⟨-, -, -, g, ⟨-, hn, hc, -⟩, hD, hE, -⟩ := h
  obtain ⟨b, hb, hbv⟩ := P1312.mem_boundary.mp hv
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    refine P1312.mem_boundary.2 ⟨a, ?_, ha⟩
    rw [hD] at ha
    obtain rfl := hz (P656.sideNumber_injective (hbv.trans ha.symm))
    have hu := hb.uncrossed
    have hx := P1312.next_uncrossed hb
    rw [← hn, ← hc] at hx
    rw [← hc] at hu
    by_contra hs
    have hno : ¬ ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some (.inl (.inl (.inl a))) := by
      rintro ⟨i, hi⟩
      rcases P1312.base_slot hi with ⟨d', h1, h2⟩ | ⟨d', h1, h2⟩ | h2
      · simp only [Sum.inl.injEq] at h2; exact hs (h2 ▸ h1)
      · simp at h2
      · simp at h2
    simp only [faceNext, dite_eq_right hno] at hx
    exact hx (P1312.next_crossed hs hu)
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    refine P1312.mem_boundary.2 ⟨a, ?_, ha⟩
    rw [hE] at ha
    obtain rfl := hz (P656.sideNumber_injective (hbv.trans ha.symm))
    have hu := hb.uncrossed
    have hx := P1312.next_uncrossed hb
    rw [← hn, ← hc] at hx
    rw [← hc] at hu
    by_contra hs
    have hno : ¬ ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some (.inl (.inl (.inr a))) := by
      rintro ⟨i, hi⟩
      rcases P1312.base_slot hi with ⟨d', h1, h2⟩ | ⟨d', h1, h2⟩ | h2
      · simp at h2
      · simp only [Sum.inl.injEq, Sum.inr.injEq] at h2; exact hs (h2 ▸ h1)
      · simp at h2
    simp only [faceNext, dite_eq_right hno, ite_eq_right (P1312.off hs _)] at hx
    exact hx (P1312.next_crossed hs hu)

/-- One step. -/
theorem step_keep (h : IsPeelEvent x z e) {v : ℕ} (hv : v ∈ z.disk.boundary) :
    ((∃ d ∈ range e.child.dart, sideNumber d = v) → v ∈ e.child.boundary) ∧
    ((∃ d ∈ range e.after.disk.dart, sideNumber d = v) → v ∈ e.after.disk.boundary) := by
  obtain ⟨hz, -, -, -, h⟩ := h
  split at h
  · obtain ⟨-, -, -, h, -⟩ := h
    split_ifs at h
    · exact bridge_keep hz.1 h hv
    · exact (bridge_keep hz.1 h hv).symm
  · exact face_keep hz.1 h.2.2.1 hv
  · exact h.elim
end step

variable {x : PalmSample}

/-- The label `v` belongs to a dart of the set. -/
def Has (S : Darts x) (v : ℕ) : Prop := ∃ d ∈ S, sideNumber d = v

theorem Has.mono {S T : Darts x} {v : ℕ} (h : Has S v) (hST : S ⊆ T) : Has T v :=
  let ⟨d, h1, h2⟩ := h; ⟨d, hST h1, h2⟩

theorem Has.clash {S T : Darts x} {v : ℕ} (h : Has S v) (h' : Has T v) (hd : Disjoint S T) : False := by
  obtain ⟨d, h1, h2⟩ := h
  obtain ⟨d', h3, h4⟩ := h'
  exact Set.disjoint_left.1 hd h1 (P656.sideNumber_injective (h4.trans h2.symm) ▸ h3)

/-- Through the steps of one caller. -/
theorem state_keep {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {i j : ℕ} (hij : i ≤ j) {y w}
    (hy : mosaicState x n i = some y) (hw : mosaicState x n j = some w) {v : ℕ} (hv : v ∈ y.disk.boundary)
    (hd : Has (range w.disk.dart) v) : v ∈ w.disk.boundary := by
  induction j generalizing w with
  | zero =>
    obtain rfl : i = 0 := by omega
    cases hy.symm.trans hw
    exact hv
  | succ j ih =>
    rcases Nat.lt_or_ge j i with h | h
    · obtain rfl : i = j + 1 := by omega
      cases hy.symm.trans hw
      exact hv
    · have hw' := hw
      rw [P874.requestState_eq hc] at hw'
      simp only [P874.stateAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw'
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hw'
      obtain ⟨u, hu, hpe, -, hs, -⟩ := step_data hc he
      exact (step_keep hpe (ih h hu (hd.mono hs.after))).2 hd

/-- Down the names. -/
theorem down_keep {n a : S12.Address} (h : Under n a) {c d} (hc : mosaicCaller x n = some c)
    (hd : mosaicCaller x a = some d) {v : ℕ} (hv : v ∈ c.disk.boundary) (hm : Has (nameDarts x a) v) :
    v ∈ d.disk.boundary := by
  induction h generalizing d with
  | refl => cases hc.symm.trans hd; exact hv
  | @tail u w hu hw ih =>
    obtain ⟨s, rfl⟩ := hw
    obtain ⟨c', l, e, hc', he, hde⟩ := child_step hd
    obtain ⟨z, hz, hpe, -, hs, -⟩ := step_data hc' he
    rw [nameDarts_eq hd, hde] at hm
    have hzc : Has (range z.disk.dart) v := hm.mono hs.child
    have h1 : v ∈ c'.disk.boundary := ih hc' (hzc.mono fun q hq => st_sub hc' l ⟨z, hz, hq⟩)
    have h2 := state_keep hc' (Nat.zero_le l) (P874.requestState_zero hc') hz h1 hzc
    rw [hde]
    exact (step_keep hpe h2).1 hm

/-- `v` is a label of the ring which step `l` of the caller `n` exposes. -/
def RingLabel (x : PalmSample) (n : S12.Address) (l v : ℕ) : Prop :=
  ∃ z e, mosaicState x n l = some z ∧ (mosaicTrace x n)[l]? = some e ∧ Sits z e v

theorem RingLabel.st {n : S12.Address} {l v : ℕ} (h : RingLabel x n l v) : Has (St x n l) v := by
  obtain ⟨z, e, hz, -, h⟩ := h
  obtain ⟨d, hd, h1⟩ := h.dart
  exact ⟨d, ⟨z, hz, hd⟩, h1⟩

/-- A ring below a disk has no label on the boundary of this disk. -/
theorem below_clash {a n : S12.Address} (h : Under a n) {c d} (hc : mosaicCaller x a = some c)
    (hd : mosaicCaller x n = some d) {l v : ℕ} (hr : RingLabel x n l v) (hv : v ∈ c.disk.boundary) : False := by
  obtain ⟨z, e, hz, he, hs⟩ := id hr
  have h1 := down_keep h hc hd hv (hr.st.mono (st_sub hd l))
  exact hs.off (state_keep hd (Nat.zero_le l) (P874.requestState_zero hd) hz h1 hs.dart)

/-- Two steps of one caller. -/
theorem ring_same {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l l' v : ℕ} (hl : l < l')
    (h : RingLabel x n l v) (h' : RingLabel x n l' v) : False := by
  obtain ⟨z, e, hz, he, hs⟩ := h
  obtain ⟨z', e', hz', -, hs'⟩ := h'
  obtain ⟨u, -, -, -, -, hn⟩ := step_data hc he
  have h1 : Has (range e.after.disk.dart) v := Has.mono hs'.dart (state_anti hc hl hn hz').2
  obtain ⟨d, hd, hdv⟩ := h1
  exact hs'.off (state_keep hc hl hn hz' (hs.after d hd hdv) hs'.dart)

/-- A ring of a caller and a ring of a caller strictly below. -/
theorem ring_below {n n' : S12.Address} (h : Under n n') (hne : n ≠ n') {c c'} (hc : mosaicCaller x n = some c)
    (hc' : mosaicCaller x n' = some c') {l l' v : ℕ} (hr : RingLabel x n l v) (hr' : RingLabel x n' l' v) : False := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, ⟨s, rfl⟩, hw⟩
  · exact hne rfl
  obtain ⟨d, hd, hsub⟩ := under_some hw hc'
  obtain ⟨k, e, he, hde, hn, ha⟩ := child_darts hd
  have h1 : Has (range e.child.dart) v := by
    rw [← hn]; exact (hr'.st.mono (st_sub hc' l')).mono hsub
  obtain ⟨z, e₁, hz, he₁, hs⟩ := id hr
  obtain ⟨d₁, hd₁, hdv⟩ := id h1
  rcases lt_trichotomy k l with hk | rfl | hk
  · exact (h1.mono ha).clash hr.st (at_st hc hk)
  · cases he.symm.trans he₁
    exact below_clash hw hd hc' hr' (by rw [hde]; exact hs.child d₁ hd₁ hdv)
  · obtain ⟨u, hu, -, -, -, hn1⟩ := step_data hc he₁
    obtain ⟨y, hy, hpe, -, hsp, -⟩ := step_data hc he
    have h2 : Has (range y.disk.dart) v := h1.mono hsp.child
    obtain ⟨d₂, hd₂, hdv₂⟩ := h2.mono (state_anti hc hk hn1 hy).2
    have h3 := state_keep hc hk hn1 hy (hs.after d₂ hd₂ hdv₂) h2
    exact below_clash hw hd hc' hr' (by rw [hde]; exact (step_keep hpe h3).1 h1)

/-- **Different rings have different labels.** -/
theorem ring_clash {q : MosaicRequests} (U : Unique x q) {n n' : S12.Address} (h : Occurs q n) (h' : Occurs q n')
    {c c'} (hc : mosaicCaller x n = some c) (hc' : mosaicCaller x n' = some c') {l l' v : ℕ}
    (hne : (n, l) ≠ (n', l')) (hr : RingLabel x n l v) (hr' : RingLabel x n' l' v) : False := by
  by_cases hn : n = n'
  · subst hn
    rcases lt_trichotomy l l' with hl | rfl | hl
    · exact ring_same hc hl hr hr'
    · exact hne rfl
    · exact ring_same hc hl hr' hr
  rcases nest U h h' hc hc' with k | k | k
  · exact ring_below k hn hc hc' hr hr'
  · exact ring_below k (Ne.symm hn) hc' hc hr' hr
  · exact (hr.st.mono (st_sub hc l)).clash (hr'.st.mono (st_sub hc' l')) k

/-- The central ring. -/
theorem central_clash {pair} (hp : embeddedCut (markedLoop x) = some pair) {n : S12.Address} {c}
    (hc : mosaicCaller x n = some c) {l v : ℕ} (hr : RingLabel x n l v)
    (hv : v ∈ pair.1.boundary ∨ v ∈ pair.2.boundary) : False := by
  have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
    rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
  have c1 : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by simp [mosaicCaller, hp]
  have c2 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by
    simp [mosaicCaller, hp, descendMosaicCaller]
  have m1 : v ∈ pair.1.boundary → Has (nameDarts x []) v := fun h => by
    rw [(root_darts hp).1]
    obtain ⟨d, -, h⟩ := P1312.mem_boundary.1 h
    exact ⟨_, ⟨d, rfl⟩, h⟩
  have m2 : v ∈ pair.2.boundary → Has (nameDarts x [0]) v := fun h => by
    rw [(root_darts hp).2]
    obtain ⟨d, -, h⟩ := P1312.mem_boundary.1 h
    exact ⟨_, ⟨d, rfl⟩, h⟩
  have hn := hr.st.mono (st_sub hc l)
  rcases under_root n with h | h <;> rcases hv with hv | hv
  · exact below_clash h c1 hc hr hv
  · exact (hn.mono (under_some h hc).choose_spec.2).clash (m2 hv) hroot
  · exact (m1 hv).clash (hn.mono (under_some h hc).choose_spec.2) hroot
  · exact below_clash h c2 hc hr hv

end CriticalFK.P1343
