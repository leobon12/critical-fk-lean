import CriticalFK.P1685Slots

/-! P1685: the number of slots with a role is bounded by the code. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1685
open I01 S03 ST1 S08 P872 P1312 P875 P1630

theorem bounded_union {α : Type*} (Q : α → ℕ → Prop) (B : ℕ) : ∀ l : List α,
    (∀ a ∈ l, ∃ S : Finset ℕ, S.card ≤ B ∧ ∀ n, Q a n → n ∈ S) →
    ∃ T : Finset ℕ, T.card ≤ B * l.length ∧ ∀ a ∈ l, ∀ n, Q a n → n ∈ T
  | [], _ => ⟨∅, by simp, by simp⟩
  | a :: l, h => by
    obtain ⟨T, h1, h2⟩ := bounded_union Q B l fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨S, h3, h4⟩ := h a List.mem_cons_self
    refine ⟨S ∪ T, (Finset.card_union_le _ _).trans ?_, fun b hb n hn => ?_⟩
    · rw [List.length_cons, Nat.mul_succ]; omega
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Finset.mem_union_left _ (h4 n hn)
      · exact Finset.mem_union_right _ (h2 b hb n hn)

/-- An outer base of a new ring is the root base or a slot of the survivor. -/
theorem outer_label {k : ℕ} {x : FiniteSample k} (z : PeelState (representative x.1.1)) (a) :
    ∃ q, ∀ i v, (facePanel x z a).outerBase i = true → (facePanel x z a).label i = some v → v = q ∨ v ∈ a.after.disk.boundary := by
  generalize hr : facePanel x z a = r
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩
  · simp only [facePanel] at hr
    subst hr; exact ⟨0, fun i => i.elim0⟩
  by_cases hex : ∃ e, FacePanelIdentification x z s runs C E.disk e
  swap
  · simp only [facePanel, dite_eq_right hex] at hr
    subst hr; exact ⟨0, fun i => i.elim0⟩
  simp only [facePanel, dite_eq_left hex] at hr
  subst hr
  refine ⟨sideNumber (z.disk.dart (hex.choose (.inl (.inr true)))), fun i v h hv => ?_⟩
  change (runWord s runs)[i] = true at h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hv
  unfold faceBase at hb
  dsimp only at hb
  rw [ite_eq_left h] at hb
  split_ifs at hb
  · rw [← Option.some.inj hb]; exact .inl rfl
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact .inr (P1312.mem_boundary.2 ⟨d, ⟨_, hd⟩, by rw [hex.choose_spec.2.2]; rfl⟩)

/-- What the code allows. -/
def bound (c : FiniteChartCode) : ℕ :=
  7 * (mosaicRequests c.key.requests).length + 3 * c.key.marks.length + 1 * (mosaicRequests c.key.requests).length

theorem taboo_bound (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (hx : c.Realized x P m) :
    ∃ T : Finset ℕ, T.card ≤ bound c ∧ ∀ n, Taboo c x P m n → n ∈ T := by
  obtain ⟨T1, a1, b1⟩ := bounded_union (fun (p : MosaicPiece x) n =>
    (∃ z, (p.before = some z ∨ p.after = some z) ∧ (n = z.frame.active ∨ n = z.frame.target)) ∨
    (p.request.isJump = true ∧ ∃ z, p.before = some z ∧ ∃ e ∈ p.events, n ∈ z.disk.boundary ++ sliceLabels p true ∧
      n ∉ e.after.disk.boundary ∧ n ∉ e.child.boundary)) 7 (finiteMosaicPieces x P c.key.requests m) (by
    intro p hmem
    obtain ⟨i, hp⟩ := List.mem_iff_getElem?.1 hmem
    let A : Option (PeelState (representative x.2.1.1.1)) → Finset ℕ := fun o =>
      {(o.map (·.frame.active)).getD 0, (o.map (·.frame.target)).getD 0}
    have hA : ∀ o, (A o).card ≤ 2 := fun o => Finset.card_le_two
    have hA' : ∀ z n, (n = z.frame.active ∨ n = z.frame.target) → n ∈ A (some z) := fun z n h => by simpa [A] using h
    obtain ⟨S, h1, h2⟩ : ∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ n, (p.request.isJump = true ∧ ∃ z, p.before = some z ∧ ∃ e ∈ p.events,
        n ∈ z.disk.boundary ++ sliceLabels p true ∧ n ∉ e.after.disk.boundary ∧ n ∉ e.child.boundary) → n ∈ S := by
      by_cases hj : p.request.isJump = true
      swap
      · exact ⟨∅, by simp, fun n h => absurd h.1 hj⟩
      obtain ⟨a, d, l, z, e, -, -, -, hE, -, hb, -, hev, hch⟩ := jump_data hp (hx.1.2.1 p hmem) hj
      obtain ⟨q, hq, -⟩ := gone hE
      obtain ⟨q', hq'⟩ := outer_label z e
      refine ⟨{z.frame.active, q, q'}, Finset.card_le_three, ?_⟩
      rintro n ⟨-, z', hz', e', he', h3, h4, h5⟩
      cases hb.symm.trans hz'
      rw [hev, List.mem_singleton] at he'
      subst he'
      rcases List.mem_append.1 h3 with h3 | h3
      · rcases hq n h3 h4 h5 with h | h <;> simp [h]
      · by_cases hc : p.request.isChunk = true
        · obtain ⟨-, hP, -⟩ := hch hc
          rw [slice_eq, hP] at h3
          obtain ⟨k, hk, hv⟩ := List.mem_filterMap.1 h3
          have h6 := of_decide_eq_true (List.mem_filter.1 hk).2
          rcases hq' k n h6.2.2 hv with h | h
          · simp [h]
          · exact absurd h h4
        · have hP : p.panel = facePanel x.2.1 z e' := P1312.panel_of (fun t u h => hc (by rw [h]; rfl)) hb hev
          rw [slice_eq, hP] at h3
          obtain ⟨k, hk, hv⟩ := List.mem_filterMap.1 h3
          have h6 := of_decide_eq_true (List.mem_filter.1 hk).2
          rcases hq' k n h6.2.2 hv with h | h
          · simp [h]
          · exact absurd h h4
    refine ⟨A p.before ∪ A p.after ∪ S, ?_, ?_⟩
    · have := Finset.card_union_le (A p.before ∪ A p.after) S
      have := Finset.card_union_le (A p.before) (A p.after)
      have := hA p.before
      have := hA p.after
      omega
    · rintro n (⟨z, hz | hz, h⟩ | h)
      · rw [hz]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (hA' z n h))
      · rw [hz]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (hA' z n h))
      · exact Finset.mem_union_right _ (h2 n h))
  obtain ⟨T2, a2, b2⟩ := bounded_union (fun (k : BirthMark) n => ∃ d, mosaicCaller x k.1 = some d ∧
    ((n = d.active ∨ ∃ j, k.2 = j+1 ∧ d.targetAt x.2.1 j = some n) ∨ d.disk.boundary[0]? = some n)) 3 c.key.marks (by
    intro k _
    cases hd : mosaicCaller x k.1 with
    | none => exact ⟨∅, by simp, by simp⟩
    | some d =>
      refine ⟨{d.active, (d.targetAt x.2.1 (k.2-1)).getD 0, (d.disk.boundary[0]?).getD 0}, Finset.card_le_three, ?_⟩
      rintro n ⟨d', h, h'⟩
      cases h
      rcases h' with (h | ⟨j, h, h'⟩) | h
      · simp [h]
      · simp [h, h']
      · simp [h])
  obtain ⟨T3, a3, b3⟩ := bounded_union (fun (r : MosaicRequest) n => ∃ d, mosaicCaller x r.address = some d ∧ d.disk.boundary[0]? = some n)
    1 (mosaicRequests c.key.requests) (by
    intro r _
    cases hd : mosaicCaller x r.address with
    | none => exact ⟨∅, by simp, by simp⟩
    | some d =>
      refine ⟨{(d.disk.boundary[0]?).getD 0}, by simp, ?_⟩
      rintro n ⟨d', h, h'⟩
      cases h
      simp [h'])
  have hl : (finiteMosaicPieces x P c.key.requests m).length = (mosaicRequests c.key.requests).length := by simp [finiteMosaicPieces]
  rw [hl] at a1
  refine ⟨T1 ∪ T2 ∪ T3, ?_, ?_⟩
  · have := Finset.card_union_le (T1 ∪ T2) T3
    have := Finset.card_union_le T1 T2
    unfold bound; omega
  · rintro n ((((⟨p, hp, h⟩ | ⟨p, hp, h⟩ | ⟨k, hk, d, hd, h⟩)) | ⟨k, hk, d, hd, h⟩) | ⟨r, hr, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (b1 p hp n (.inl h)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (b1 p hp n (.inr h)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (b2 k hk n ⟨d, hd, .inl h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (b2 k hk n ⟨d, hd, .inr h⟩))
    · exact Finset.mem_union_right _ (b3 r hr n h)

end CriticalFK.P1685
