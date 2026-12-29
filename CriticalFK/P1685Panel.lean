import CriticalFK.P1312Pieces
import CriticalFK.P1630Rows
import CriticalFK.P70Permutations

/-! P1685: the labels of an exposed ring. A label names the flag which opens the triangle of its base, so two pieces
which share no triangle share no label; the base numbers move by at most one from letter to letter. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1685
open I01 S03 ST1 P872 P1312

variable {n : ℕ+} {M : Decorated n}

theorem next_inj : Function.Injective (tutteNext M) := by
  intro a b h
  rw [← P70.tutteNext_cube M a, ← P70.tutteNext_cube M b, h]

/-- The triangle which the flag `u` opens has the base with the label `v`. -/
def Opens (M : Decorated n) (u : Flag n) (v : ℕ) : Prop :=
  ∃ w q, tutteNext M (.inl u) = .inl w ∧ tutteNext M (.inl w) = .inr q ∧ sideNumber (M := M) (.inr q) = v

theorem Opens.unique {u u' : Flag n} {v : ℕ} (h : Opens M u v) (h' : Opens M u' v) : u = u' := by
  obtain ⟨w, q, h1, h2, h3⟩ := h
  obtain ⟨w', q', h1', h2', h3'⟩ := h'
  have e : (.inr q : TutteSide M) = .inr q' := P656.sideNumber_injective (h3.trans h3'.symm)
  rw [← h2, ← h2'] at e
  have e2 := next_inj e
  rw [← h1, ← h1'] at e2
  exact Sum.inl.inj (next_inj e2)

/-- What is used of a ring. -/
structure Fine (r : RingPanel M) : Prop where
  opens : ∀ i v, r.label i = some v → ∃ u, r.flag i = some u ∧ Opens M u v
  inj : ∀ i i' u, r.flag i = some u → r.flag i' = some u → i = i'
  outer : ∀ i, r.outerBase i = true → (r.label i).isSome
  steps : (∀ i i' : Fin r.length, i'.val = i.val + 1 → r.baseIndex i ≤ r.baseIndex i' ∧
      r.baseIndex i' ≤ r.baseIndex i + if r.outerBase i' then 1 else 0) ∨
    ∀ i i' : Fin r.length, i'.val = i.val + 1 → r.baseIndex i' ≤ r.baseIndex i ∧
      r.baseIndex i ≤ r.baseIndex i' + if r.outerBase i' then 1 else 0

theorem Fine.same {r : RingPanel M} (h : Fine r) {i i' : Fin r.length} {v : ℕ} (h1 : r.label i = some v)
    (h2 : r.label i' = some v) : i = i' := by
  obtain ⟨u, a1, a2⟩ := h.opens i v h1
  obtain ⟨u', b1, b2⟩ := h.opens i' v h2
  obtain rfl := a2.unique b2
  exact h.inj i i' u a1 b1

theorem empty_fine : Fine (emptyPanel M) :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, .inl fun i => i.elim0⟩

theorem count_step (w : List Bool) {i : ℕ} (h : i + 1 < w.length) :
    (w.take (i + 1 + 1)).count true = (w.take (i + 1)).count true + if w[i+1] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.count_append]
  cases w[i+1] <;> simp

/-- The dart of a base closes the triangle which its first letter opens. -/
theorem letter_opens {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (representative x.1.1)}
    (hz : Exact z.disk) {e} (h : FacePanelIdentification x z s runs D E e)
    {i : Fin (runWord s runs).length} {b}
    (hb : faceBase D.filling.2 E.filling.2 (runWord s runs) i = some b) :
    ∃ u, z.disk.dart (e (.inr (i, (runWord s runs)[i]))) = .inl u ∧
      Opens (representative x.1.1) u (sideNumber (z.disk.dart (e b))) := by
  obtain ⟨⟨-, hn, hc, -⟩, -, -⟩ := h
  have hub : ¬ diskCrossed z.disk.filling.2 (e b) := by
    rw [← hc]
    rcases base_slot hb with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | rfl
    · exact hd.uncrossed
    · exact hd.uncrossed
    · exact fun h => h
  obtain ⟨q, hq⟩ := uncrossed hz hub
  generalize hw : (runWord s runs)[i] = c
  have hc1 := (hc (.inr (i, c))).1 trivial
  have hc2 := (hc (.inr (i, !c))).1 trivial
  obtain ⟨u, hu⟩ := (hz.2.1 _).1 hc1
  obtain ⟨u', hu'⟩ := (hz.2.1 _).1 hc2
  have n1 := hz.2.2 _ hc1
  have n2 := hz.2.2 _ hc2
  have m1 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr (i, c)) = .inr (i, !c) :=
    ite_eq_left hw.symm
  have m2 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr (i, !c)) = b := by
    refine (ite_eq_right ?_).trans (by rw [hb]; rfl)
    rw [hw]; simp
  rw [← hn, m1, hu, hu'] at n1
  rw [← hn, m2, hu', hq] at n2
  exact ⟨u, hu, u', q, n1.symm, n2.symm, by rw [hq]⟩

theorem central_opens {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {e} (h : RingInOriginal m w D E e) {i : Fin (k+l)} {b} (hb : ringBase w D E i = some b) :
    ∃ u, e.symm (.inr (i, w.val i)) = .inl u ∧ Opens (representative m.map) u (sideNumber (e.symm b)) := by
  obtain ⟨-, hn, hc, -⟩ := h
  have keyn : ∀ b, e.symm (ringNext w D E b) = tutteNext _ (e.symm b) := fun b => by
    rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
  have keyc : ∀ b, ringCrossed D E b ↔ ∃ t, e.symm b = .inl t := fun b => by
    rw [hc, Equiv.apply_symm_apply]
  have hub : ¬ ringCrossed D E b := by
    unfold ringBase at hb
    split_ifs at hb
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact P490.Slot.uncrossed ⟨_, hd⟩
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact P490.Slot.uncrossed ⟨_, hd⟩
  generalize hw : w.val i = c
  obtain ⟨u, hu⟩ := (keyc (.inr (i, c))).1 trivial
  obtain ⟨u', hu'⟩ := (keyc (.inr (i, !c))).1 trivial
  have n1 := keyn (.inr (i, c))
  have n2 := keyn (.inr (i, !c))
  have m1 : ringNext w D E (.inr (i, c)) = .inr (i, !c) := ite_eq_left hw.symm
  have m2 : ringNext w D E (.inr (i, !c)) = b := by
    refine (ite_eq_right ?_).trans (by rw [hb]; rfl)
    rw [hw]; simp
  rw [m1, hu, hu'] at n1
  rw [m2, hu'] at n2
  cases hq : e.symm b with
  | inl t => exact absurd ((keyc b).2 ⟨t, hq⟩) hub
  | inr T => exact ⟨u, hu, u', T, n1.symm, by rw [← n2, hq], rfl⟩

theorem crossed_eq {s : TutteSide M} {u : Flag n} (h : crossedFlag s = some u) : s = .inl u := P874.crossed_some h

/-- The ring of a step. -/
theorem face_fine {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} {a}
    (hz : Exact z.disk) (hv : IsPeelEvent x z a) : Fine (facePanel x z a) := by
  have hE := P874.valid_pos hv.2.1
  have hi := hv.1.1
  generalize hr : facePanel x z a = r
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩
  · simp only [facePanel] at hr
    subst hr; exact empty_fine
  by_cases hex : ∃ e, FacePanelIdentification x z s runs C E.disk e
  swap
  · simp only [facePanel, dite_eq_right hex] at hr
    subst hr; exact empty_fine
  simp only [facePanel, dite_eq_left hex] at hr
  subst hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i v hv
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨u, hu, ho⟩ := letter_opens hz hex.choose_spec hb
    exact ⟨u, (congrArg crossedFlag hu).trans rfl, ho⟩
  · intro i i' u h1 h2
    have h3 := hex.choose.injective (hi ((crossed_eq h1).trans (crossed_eq h2).symm))
    exact (Prod.ext_iff.1 (Sum.inr.inj h3)).1
  · intro i h
    change (runWord s runs)[i] = true at h
    change (Option.map _ (faceBase C.filling.2 E.disk.filling.2 (runWord s runs) i)).isSome
    rw [Option.isSome_map]
    unfold faceBase
    dsimp only
    rw [ite_eq_left h]
    split_ifs
    · rfl
    · obtain ⟨d, hd⟩ := P487.bd_exists E.disk.filling.2 hE
        (((runWord s runs).take i.val).filter (fun b => b == (runWord s runs)[i])).length.pred
      rw [Option.isSome_map]
      exact Option.isSome_iff_exists.2 ⟨d, hd⟩
  · have st : ∀ i i' : Fin (runWord s runs).length, i'.val = i.val + 1 →
        ((runWord s runs).take (i'.val+1)).count true = ((runWord s runs).take (i.val+1)).count true +
          if (runWord s runs)[i'] then 1 else 0 := by
      rintro i ⟨i', h'⟩ h
      dsimp only at h
      subst h
      exact count_step _ h'
    by_cases hs : s = .left
    · left
      intro i i' h
      have := st i i' h
      dsimp only
      rw [ite_eq_left hs, ite_eq_left hs]
      split_ifs at this ⊢ <;> omega
    · right
      intro i i' h
      have := st i i' h
      dsimp only
      rw [ite_eq_right hs, ite_eq_right hs]
      split_ifs at this ⊢ <;> omega

/-- The central ring. -/
theorem central_fine (x : PalmSample) : Fine (centralPanel x) := by
  have key : ∀ r : RingPanel (representative (markedLoop x).map), r = centralPanel x → Fine r := by
    intro r hr
    unfold centralPanel at hr
    dsimp only at hr
    split at hr
    · subst hr; exact empty_fine
    next q hqq =>
    by_cases hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e
    swap
    · replace hr := hr.trans (dite_eq_right hex)
      subst hr; exact empty_fine
    replace hr := hr.trans (dite_eq_left hex)
    subst hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i v hv
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨u, hu, ho⟩ := central_opens hex.choose_spec hb
      exact ⟨u, (congrArg crossedFlag hu).trans rfl, ho⟩
    · intro i i' u h1 h2
      have h3 := hex.choose.symm.injective ((crossed_eq h1).trans (crossed_eq h2).symm)
      exact (Prod.ext_iff.1 (Sum.inr.inj h3)).1
    · intro i h
      change q.1.val i = true at h
      have hk : 0 < palmBlue x := by
        rw [← q.1.property]
        exact Finset.card_pos.2 ⟨i, by simpa using h⟩
      change (Option.map _ (ringBase q.1 q.2.1 q.2.2 i)).isSome
      rw [Option.isSome_map]
      unfold ringBase
      rw [ite_eq_left h, Option.isSome_map]
      exact Option.isSome_iff_exists.2 (P487.bd_exists q.2.1 hk _)
    · left
      rintro i ⟨i', h'⟩ h
      dsimp only at h
      subst h
      have := count_step (List.ofFn q.1.val) (i := i.val) (by simpa using h')
      rw [List.getElem_ofFn] at this
      dsimp only
      split_ifs at this ⊢ <;> omega
  exact key _ rfl

end CriticalFK.P1685
