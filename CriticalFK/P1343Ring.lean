import CriticalFK.P1646
import CriticalFK.P880Plan

/-! P1343: the slots of a slice of a ring. Different bases carry different labels; no label of an
exposed ring lies on the boundary before the step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1343
open I01 S03 P872

section panel
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M}

/-- Every base has a label, and different bases have different ones. -/
structure Tidy (r : RingPanel M) : Prop where
  all : ∀ i, ∃ v, r.label i = some v
  uniq : ∀ i j v, r.label i = some v → r.label j = some v → i = j

def slots (r : RingPanel M) (lo hi : ℕ) (o : Bool) : List ℕ := (r.interface lo hi o).map Prod.fst

theorem slots_eq (lo hi : ℕ) (o : Bool) : slots r lo hi o = ((List.finRange r.length).filter fun i =>
    lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = o).filterMap r.label := by
  unfold slots RingPanel.interface; exact List.zipIdx_map_fst _ _

theorem mem_slots {lo hi : ℕ} {o : Bool} {v : ℕ} : v ∈ slots r lo hi o ↔
    ∃ i, (lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = o) ∧ r.label i = some v := by
  rw [slots_eq]; simp [List.mem_filterMap]

theorem slots_nodup (H : Tidy r) (lo hi : ℕ) (o : Bool) : (slots r lo hi o).Nodup := by
  rw [slots_eq]
  refine List.Nodup.filterMap (fun i j v hi hj => H.uniq i j v hi hj) ((List.nodup_finRange _).filter _)

theorem slots_apart (H : Tidy r) {lo hi lo' hi' : ℕ} {o o' : Bool} {v : ℕ} (h : v ∈ slots r lo hi o)
    (h' : v ∈ slots r lo' hi' o') : o = o' ∧ lo < hi' ∧ lo' < hi := by
  obtain ⟨i, ⟨a1, a2, a3⟩, a4⟩ := mem_slots.1 h
  obtain ⟨j, ⟨b1, b2, b3⟩, b4⟩ := mem_slots.1 h'
  obtain rfl := H.uniq i j v a4 b4
  exact ⟨a3.symm.trans b3, by omega, by omega⟩

theorem ranks_inj {N : ℕ} {w : Fin N → Bool} {b : Bool} {R : Fin N → ℕ} {T : ℕ} (H : P1646.Ranks w b R T)
    {i j} (hi : w i = b) (hj : w j = b) (h : R i = R j) : i = j := by
  rcases lt_trichotomy i j with k | k | k
  · have := H.mono i j hi hj k; omega
  · exact k
  · have := H.mono j i hj hi k; omega

theorem tidy_of {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ} (H : P1646.Ring r rev k l f g) (hf : InjOn f (Iio k))
    (hg : InjOn g (Iio l)) (hd : ∀ i j v, r.outerBase i = true → r.outerBase j = false → r.label i = some v →
      r.label j = some v → False) : Tidy r := by
  obtain ⟨R, S, hR, hS, -, -, -, h1, h2⟩ := H.ex
  refine ⟨fun i => ?_, fun i j v hi hj => ?_⟩
  · cases h : r.outerBase i
    · exact ⟨_, h2 i h⟩
    · exact ⟨_, h1 i h⟩
  · cases h : r.outerBase i <;> cases h' : r.outerBase j
    · rw [h2 i h] at hi; rw [h2 j h'] at hj
      exact ranks_inj hS h h' (hg (hS.lt i h) (hS.lt j h') (Option.some.inj (hi.trans hj.symm)))
    · exact (hd j i v h' h hj hi).elim
    · exact (hd i j v h h' hi hj).elim
    · rw [h1 i h] at hi; rw [h1 j h'] at hj
      exact ranks_inj hR h h' (hf (hR.lt i h) (hR.lt j h') (Option.some.inj (hi.trans hj.symm)))

/-- The inner slots of a slice, counted. -/
theorem inner_length {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ} (H : P1646.Ring r rev k l f g) {lo hi : ℕ} (hhi : hi ≤ k)
    (hk : 0 < k) : P965.innerBefore r hi - P965.innerBefore r lo ≤ (slots r lo hi false).length := by
  have h1 : P965.innerBefore r hi ≤ l := by
    rw [← H.before_all hk, P1646.before_eq, P1646.before_eq]
    refine List.Sublist.length_le (List.monotone_filter_right _ fun i h => ?_)
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨by omega, h.2⟩
  unfold slots
  rw [H.inner lo hi]
  split_ifs <;> simp only [List.length_map, List.length_range'] <;> omega

end panel

theorem boundary_inj {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (hD : Function.Injective D.dart) :
    InjOn (fun r => D.boundary[r]?.getD 0) (Iio D.filling.1) := by
  intro a ha b hb h
  rw [mem_Iio, ← P656.boundary_length] at ha hb
  simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at h
  exact ((P656.boundary_nodup D hD).getElem_inj_iff).1 h

theorem back_inj (l : ℕ) : InjOn (fun r => (l - r) % l) (Iio l) := by
  intro a ha b hb h
  simp only [mem_Iio] at ha hb h
  rcases Nat.eq_zero_or_pos a with rfl | ha' <;> rcases Nat.eq_zero_or_pos b with rfl | hb'
  · rfl
  · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

section face
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
  {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

theorem event_face (h : IsPeelEvent x z e) (hs : e.step = .face s runs) :
    EmbeddedFace x z s runs e.child e.after.disk := by
  obtain ⟨-, -, -, -, h⟩ := h
  rcases e with ⟨st, ins, C, E⟩
  dsimp only at hs
  subst hs
  cases ins with
  | bridge => exact h.elim
  | face => exact h.2.2.1

/-- What a label of an exposed ring is. -/
structure Sits (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) (v : ℕ) : Prop where
  dart : ∃ d ∈ range z.disk.dart, sideNumber d = v
  off : v ∉ z.disk.boundary
  child : ∀ d ∈ range e.child.dart, sideNumber d = v → v ∈ e.child.boundary
  after : ∀ d ∈ range e.after.disk.dart, sideNumber d = v → v ∈ e.after.disk.boundary

theorem label_sits (h : IsPeelEvent x z e) (hs : e.step = .face s runs) {i : Fin (facePanel x z e).length} {v}
    (hl : (facePanel x z e).label i = some v) : Sits z e v ∧
      ((facePanel x z e).outerBase i = false → v ∈ e.child.boundary) ∧
      ((facePanel x z e).outerBase i = true → v ∉ e.child.boundary) := by
  have hz := h.1.1
  obtain ⟨-, -, -, e₀, q1, q2, q3, -⟩ := event_face h hs
  have hex : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, q1, q2, q3⟩
  have key : ∀ r : RingPanel (ST1.representative x.1.1), r = facePanel x z e → ∀ i : Fin r.length, r.label i = some v →
      Sits z e v ∧ (r.outerBase i = false → v ∈ e.child.boundary) ∧ (r.outerBase i = true → v ∉ e.child.boundary) := by
    intro r hr
    have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length,
        (fun i => let j := ((runWord s runs).take (i.val+1)).count true - 1
          if s = .left then j else runs.length-1-j),
        (fun i => crossedFlag (z.disk.dart (hex.choose (.inr (i,(runWord s runs)[i]))))),
        (fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map
          (fun b => sideNumber (z.disk.dart (hex.choose b)))),
        (fun i => (runWord s runs)[i])⟩ := by
      unfold facePanel; rw [hs]; exact dite_eq_left hex
    rw [hF] at hr
    subst hr
    intro i hl
    dsimp only at hl ⊢
    obtain ⟨⟨hf, hn, hc, hr⟩, hD, hE⟩ := hex.choose_spec
    set g := hex.choose
    obtain ⟨b, hb, hv⟩ := Option.map_eq_some_iff.mp hl
    have hcD : ∀ d ∈ range e.child.dart, sideNumber d = v → ∃ a, b = .inl (.inl (.inl a)) ∧ d = e.child.dart a := by
      rintro _ ⟨a, rfl⟩ ha
      refine ⟨a, ?_, rfl⟩
      rw [hD, ← hv] at ha
      exact (g.injective (hz (P656.sideNumber_injective ha))).symm
    have hcE : ∀ d ∈ range e.after.disk.dart, sideNumber d = v → ∃ a, b = .inl (.inl (.inr a)) ∧ d = e.after.disk.dart a := by
      rintro _ ⟨a, rfl⟩ ha
      refine ⟨a, ?_, rfl⟩
      rw [hE, ← hv] at ha
      exact (g.injective (hz (P656.sideNumber_injective ha))).symm
    refine ⟨⟨⟨_, ⟨g b, rfl⟩, hv⟩, ?_, fun d hd hdv => ?_, fun d hd hdv => ?_⟩, fun ho => ?_, fun ho hm => ?_⟩
    · intro hm
      obtain ⟨d, hd, hd'⟩ := P1312.mem_boundary.1 hm
      obtain rfl := hz (P656.sideNumber_injective (hd'.trans hv.symm))
      refine P1312.next_uncrossed hd ?_
      rcases P1312.base_slot hb with ⟨a', h1, rfl⟩ | ⟨a', h1, rfl⟩ | rfl
      all_goals
        obtain ⟨i', -, hi'⟩ := P490.next_base ⟨_, hb⟩
        rw [← hn, hi', ← hc]; trivial
    · obtain ⟨a, rfl, rfl⟩ := hcD d hd hdv
      rcases P1312.base_slot hb with ⟨a', h1, h2⟩ | ⟨a', h1, h2⟩ | h2
      · simp only [Sum.inl.injEq] at h2; subst h2
        exact P1312.mem_boundary.2 ⟨a, h1, hdv⟩
      · simp at h2
      · simp at h2
    · obtain ⟨a, rfl, rfl⟩ := hcE d hd hdv
      rcases P1312.base_slot hb with ⟨a', h1, h2⟩ | ⟨a', h1, h2⟩ | h2
      · simp at h2
      · simp only [Sum.inl.injEq, Sum.inr.injEq] at h2; subst h2
        exact P1312.mem_boundary.2 ⟨a, h1, hdv⟩
      · simp at h2
    · unfold faceBase at hb
      dsimp only at hb
      rw [ite_eq_right (by simpa using ho)] at hb
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact P1312.mem_boundary.2 ⟨a, ⟨_, ha⟩, by rw [hD]; exact hv⟩
    · obtain ⟨d, -, hdv⟩ := P1312.mem_boundary.1 hm
      obtain ⟨a, rfl, -⟩ := hcD _ ⟨d, rfl⟩ hdv
      unfold faceBase at hb
      dsimp only at hb
      rw [ite_eq_left (by simpa using ho)] at hb
      split_ifs at hb
      · simp at hb
      · obtain ⟨a, ha, h2⟩ := Option.map_eq_some_iff.mp hb
        simp at h2
  exact key _ rfl i hl

/-- The ring of a face step is tidy; its inner slots are counted by the runs. -/
theorem face_tidy (h : IsPeelEvent x z e) (hs : e.step = .face s runs) :
    Tidy (facePanel x z e) ∧ ∃ f g, P1646.Ring (facePanel x z e) (!decide (s = .left)) runs.length runs.sum f g := by
  have hF := event_face h hs
  have hp := P874.valid_pos h.1
  obtain ⟨ρ, hρ, H⟩ := P1646.face_ring h.1.1 hs hF hp
  obtain ⟨hi1, hi2⟩ := P505.isPeelEvent_injective h
  refine ⟨tidy_of H ?_ ?_ ?_, _, _, H⟩
  · have hlen : ∀ a ∈ Iio runs.length, a ≠ 0 → a - 1 < e.after.disk.filling.1 := by
      intro a ha h0
      have := hF.2.2.1
      simp only [mem_Iio] at ha
      omega
    have hm : ∀ a ∈ Iio runs.length, a ≠ 0 → e.after.disk.boundary[a - 1]?.getD 0 ∈ e.after.disk.boundary := by
      intro a ha h0
      have h1 := hlen a ha h0
      rw [← P656.boundary_length] at h1
      rw [List.getElem?_eq_getElem h1]; exact List.getElem_mem _
    intro a ha b hb hab
    by_cases h0 : a = 0 <;> by_cases h1 : b = 0
    · omega
    · simp only [h0, h1, ite_true, ite_false] at hab
      exact absurd (hab ▸ hm b hb h1) hρ
    · simp only [h0, h1, ite_true, ite_false] at hab
      exact absurd (hab ▸ hm a ha h0) hρ
    · simp only [h0, h1, ite_false] at hab
      have := boundary_inj _ hi2 (hlen a ha h0) (hlen b hb h1) hab
      omega
  · intro a ha b hb hab
    have hsum := hF.2.1
    have hm : ∀ a ∈ Iio runs.sum, (runs.sum - a) % runs.sum ∈ Iio e.child.filling.1 := fun a ha => by
      rw [← hsum]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt ha)
    exact back_inj _ ha hb (boundary_inj _ hi1 (hm a ha) (hm b hb) hab)
  · intro i j v ho ho' hi hj
    exact (label_sits h hs hi).2.2 ho ((label_sits h hs hj).2.1 ho')
end face

theorem central_tidy {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    Tidy (centralPanel x) ∧ (∃ f g, P1646.Ring (centralPanel x) false (palmBlue x) (palmRed x) f g) ∧
      ∀ i v, (centralPanel x).label i = some v →
        ((centralPanel x).outerBase i = true → v ∈ pair.1.boundary) ∧
        ((centralPanel x).outerBase i = false → v ∈ pair.2.boundary) := by
  have H := P1646.central_ring hp
  obtain ⟨hd, hb, hr, -⟩ := P874.central_split x hp
  obtain ⟨h1, h2⟩ := P505.embeddedCut_injective _ hp
  have hin : ∀ i v, (centralPanel x).label i = some v →
        ((centralPanel x).outerBase i = true → v ∈ pair.1.boundary) ∧
        ((centralPanel x).outerBase i = false → v ∈ pair.2.boundary) := by
    obtain ⟨R, S, hR, hS, -, -, -, k1, k2⟩ := H.ex
    refine fun i v hv => ⟨fun ho => ?_, fun ho => ?_⟩
    · rw [k1 i ho] at hv
      have := hR.lt i ho
      rw [← hb, ← P656.boundary_length] at this
      rw [← Option.some.inj hv, List.getElem?_eq_getElem this]; exact List.getElem_mem _
    · rw [k2 i ho] at hv
      have := Nat.mod_lt (palmRed x - S i) (Nat.zero_lt_of_lt (hS.lt i ho))
      rw [← Option.some.inj hv]
      generalize (palmRed x - S i) % palmRed x = c at this ⊢
      rw [← hr, ← P656.boundary_length] at this
      rw [List.getElem?_eq_getElem this]; exact List.getElem_mem _
  refine ⟨tidy_of H ?_ ?_ ?_, ⟨_, _, H⟩, hin⟩
  · rw [← hb]; exact boundary_inj _ h1
  · intro a ha b hb' hab
    have hm : ∀ a ∈ Iio (palmRed x), (palmRed x - a) % palmRed x ∈ Iio pair.2.filling.1 := fun a ha => by
      rw [hr]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt ha)
    exact back_inj _ ha hb' (boundary_inj _ h2 (hm a ha) (hm b hb') hab)
  · intro i j v ho ho' hi hj
    obtain ⟨d, -, h3⟩ := P1312.mem_boundary.1 ((hin i v hi).1 ho)
    obtain ⟨d', -, h4⟩ := P1312.mem_boundary.1 ((hin j v hj).2 ho')
    exact Set.disjoint_left.1 hd ⟨d, rfl⟩ ⟨d', P656.sideNumber_injective (h4.trans h3.symm)⟩

end CriticalFK.P1343
