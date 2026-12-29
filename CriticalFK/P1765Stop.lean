import CriticalFK.P1765Step
import CriticalFK.P1765Good
import CriticalFK.P1765Prof
import CriticalFK.P952Halt

/-! P1765: the end of a route. If the route of x stops at a state which misses D, or in D itself, the route of x' stops there too. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 I01 S08 S48 P490 P656 P1158 P659 P1734 P952 F14

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ} {j : ℕ}

theorem stop_miss (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {z : St x} {z' : St x'}
    (S : SL D D' ρ φ z z') (hm : Miss D z) (hn : nextPeel x.2.1 z = none) : nextPeel x'.2.1 z' = none := by
  cases hn' : nextPeel x'.2.1 z' with
  | none => rfl
  | some a' =>
    refine (nextPeel_none hn ?_).elim
    have ha' := nextPeel_some hn'
    rcases hm with hm | ⟨b, a, hb, ha, hs⟩
    · obtain ⟨F, r, hr⟩ := valid_rooted S.v
      obtain ⟨sh, A, B, hD⟩ := dec_exists (per_two S.v hr)
      refine step_back h ht hφ S hr hD (.inl fun a ha => ?_) ha'
      exact Set.disjoint_left.1 hm ⟨r a, rfl⟩ ha
    · obtain ⟨F, r, hr⟩ := valid_rooted ha.1
      have hr' : Rooted z F r := ⟨hr.1, by rw [← hb]; exact hr.2⟩
      obtain ⟨f, g, hraw, hf, hg⟩ := event_raw hr ha
      have hS := sep_of (D := D) (T := atRoot z.disk F r) hf hg (S.v.1.comp r.injective) (.inr hs)
      rcases raw_dec (per_two S.v hr') hraw with ⟨sh, h3, -⟩ | ⟨sh, h3, -⟩
      · exact step_back h ht hφ S hr' h3 hS ha'
      · exact step_back h ht hφ S hr' h3 hS.symm ha'

/-- The disk of x' which corresponds to D itself is D'. -/
theorem same_disk (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : core E = core D) (iE' : Function.Injective E'.dart)
    (lE' : Located E') (H : DiskLift D D' ρ E E') : DiskRel Eq E' D' := by
  obtain ⟨F, f, t, b⟩ := D
  obtain ⟨F₁, f₁, t₁, b₁⟩ := E
  have e1 := congrArg Prod.fst hE
  cases e1
  obtain ⟨q1, q2, q3⟩ : _ ∧ rg D' ⊆ rg E' ∧ _ := by
    rcases H.cases with ⟨h1, -, -⟩ | h1
    · obtain ⟨y, hy⟩ := nonempty h
      exact (Set.disjoint_left.1 h1 hy hy).elim
    · exact h1
  have per : D'.filling.1 = E'.filling.1 := h.per.trans H.per.symm
  have hr : rg D' = rg E' := by
    refine Set.eq_of_subset_of_ncard_le q2 ?_ (Set.toFinite _)
    rw [rg_card iE', rg_card h.inj']
    dsimp only at q3
    omega
  refine disk_rel per (fun i c c' hc hc' => ?_) (fun a => ?_) (fun a => ?_) (fun a a' b b' h1 h2 => ?_) (fun a a' h1 => ?_)
    (fun a a' h1 => ?_) (fun a a' h1 => ?_)
  · obtain ⟨s, hs⟩ := bd_exists F.2 h.pos i
    exact (h.one _ _ _ _ (H.slots i s c hs hc) (h.slots i s c' hs hc')).1 rfl
  · obtain ⟨b, hb⟩ : E'.dart a ∈ rg D' := hr ▸ ⟨a, rfl⟩
    exact ⟨b, hb.symm⟩
  · obtain ⟨b, hb⟩ : D'.dart a ∈ rg E' := hr ▸ ⟨a, rfl⟩
    exact ⟨b, hb⟩
  · rw [← iE'.eq_iff, ← h.inj'.eq_iff, h1, h2]
  · rw [lE'.flip, h.located'.flip, h1]
  · by_cases ha : Slot E'.filling.2 a
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨s, hs⟩ := bd_exists F.2 h.pos i
      obtain ⟨c, hc⟩ := bd_exists D'.filling.2 (pos_of_dart a') i
      have h2 : E'.dart a = D'.dart c := (h.one _ _ _ _ (H.slots i s a hs hi) (h.slots i s c hs hc)).1 rfl
      obtain rfl := h.inj' (h1.symm.trans h2)
      obtain ⟨s', hs'⟩ := bd_exists F.2 h.pos (i + 1)
      exact (h.one _ _ _ _ (H.slots _ s' _ hs' (bd_next _ hi)) (h.slots _ s' _ hs' (bd_next _ hc))).1 rfl
    · have ha' : ¬ Slot D'.filling.2 a' := by
        rintro ⟨i, hi⟩
        obtain ⟨s, hs⟩ := bd_exists F.2 h.pos i
        obtain ⟨c, hc⟩ := bd_exists E'.filling.2 (pos_of_dart a) i
        have h2 : E'.dart c = D'.dart a' := (h.one _ _ _ _ (H.slots i s c hs hc) (h.slots i s a' hs hi)).1 rfl
        obtain rfl := iE' (h1.trans h2.symm)
        exact ha ⟨i, hc⟩
      rw [lE'.next a ha, h.located'.next a' ha', h1]
  · rw [lE'.cross, h.located'.cross, h1]

theorem slotKey_core {E E₁ : ED x} (h : core E = core E₁) : slotKey E j = slotKey E₁ j ∧ E.filling = E₁.filling ∧ E.boundary = E₁.boundary := by
  obtain ⟨F, f, t, b⟩ := E
  obtain ⟨F₁, f₁, t₁, b₁⟩ := E₁
  have e1 := congrArg Prod.fst h
  cases e1; exact ⟨rfl, rfl, rfl⟩

theorem slotKey_rel {E E₁ : ED x} (h : DiskRel Eq E E₁) : slotKey E j = slotKey E₁ j ∧ E.filling = E₁.filling := by
  obtain ⟨F, f, t, b⟩ := E
  obtain ⟨F₁, f₁, t₁, b₁⟩ := E₁
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1
  subst h1
  obtain rfl : f = f₁ := funext h2
  exact ⟨rfl, rfl⟩

/-- The disk of a state rooted at its active slot. -/
theorem rooted_rr {z : St x} (hz : z.Valid) (hj : z.disk.boundary.idxOf z.frame.active = j) :
    ∃ r, Rooted z (rr j z.disk.filling) r ∧ rootKey (atRoot z.disk _ r) = slotKey z.disk j := by
  obtain ⟨r, hr⟩ : ∃ r, IsReroot (rr j z.disk.filling) z.disk.filling j r := P651.reroot_spec z.disk.filling.2 j
  have hm := valid_active hz
  have hl : j < z.disk.boundary.length := hj ▸ List.idxOf_lt_length_iff.2 hm
  refine ⟨r, ⟨⟨j, hr⟩, ?_⟩, ?_⟩
  · rw [atRoot_boundary _ hr, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hl, ← hj]
    exact List.getElem?_idxOf hm
  · rw [boundary_length] at hl
    have h0 : 0 < (rr j z.disk.filling).1 := by change 0 < z.disk.filling.1; omega
    obtain ⟨a, ha⟩ := bd_exists (rr j z.disk.filling).2 h0 0
    have h1 := hr.2.2.2.2 0 h0
    rw [ha, Nat.zero_add, Nat.mod_eq_of_lt hl] at h1
    unfold rootKey slotKey
    change ((boundaryDart (rr j z.disk.filling).2 0).map _).getD 0 = _
    rw [ha, ← h1]
    change sideLoop _ (z.disk.dart (r (diskNext _ (diskFlip _ a)))) = sideLoop _ (z.disk.dart (diskNext _ (diskFlip _ (r a))))
    rw [hr.2.2.1, hr.2.1]

/-- **The route which stops in D stops in D'.** -/
theorem stop_same (h : Outside x x' D D' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hP : SameProf x x' D D' j) {z : St x} {z' : St x'}
    (S : SL D D' ρ φ z z') (hs : Stop D j z) (hn : nextPeel x.2.1 z = none) : nextPeel x'.2.1 z' = none := by
  cases hn' : nextPeel x'.2.1 z' with
  | none => rfl
  | some a' =>
    exfalso
    have ha' := nextPeel_some hn'
    obtain ⟨hc, hj⟩ := hs
    have hj' : z'.disk.boundary.idxOf z'.frame.active = j := by
      rw [lab_map hφ S.disk.boundary, S.frame]
      exact (idxOf_map_perm φ _ _).trans hj
    obtain ⟨k1, k2, -⟩ := slotKey_core (j := j) hc
    obtain ⟨k1', k2'⟩ := slotKey_rel (j := j) (same_disk h hc S.v'.1 S.l' S.disk)
    obtain ⟨τ, p1, p2, p3⟩ := hP
    rw [← k2] at p1
    rw [← k2'] at p2
    rw [← k1, ← k1'] at p3
    obtain ⟨r, hr, hk⟩ := rooted_rr S.v hj
    obtain ⟨r', hr', hk'⟩ := rooted_rr S.v' hj'
    obtain ⟨f', g', hraw', -, -⟩ := event_raw hr' ha'
    have hfit := P952.event_fits (y := x'.2.1.1) (u := x'.2.1.2) S.l' hr' ha'
    have hlen : z'.frame.lengths = z.frame.lengths := by rw [S.frame, frameMap_lengths]
    have hla := ha'.2.2.2.1
    rw [hlen] at hla
    have hH := halt_dir S.v S.l.toPlaced hr hn
    obtain ⟨a₁, C, R, hraw, hq⟩ := prof_back (F' := rr j z'.disk.filling) (per_two S.v hr) S.disk.per p1 p2 hraw'
    obtain ⟨E, hE⟩ := hraw.attach
    rcases hq with ⟨rfl, s, i, hb⟩ | ⟨rfl, s, q, q', e1, rfl⟩
    · have h5 := hH _ _ _ ⟨C, E, rfl, rfl, hE⟩ (by rw [hb]; trivial)
      rw [hla] at h5; cases h5
    · rw [e1] at hfit hla
      have h6 : s = dirOf x'.2.1.2 (rootKey (atRoot z'.disk _ r')) := hfit
      have h5 := hH _ _ _ ⟨C, E, rfl, rfl, hE⟩ (by
        change s = _
        rw [h6, hk, hk']
        unfold dirOf
        rw [p3 rfl])
      rw [length_one _ s q q', hla] at h5; cases h5

/-- **Two corresponding routes.** -/
theorem routes (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hP : ∀ (z : St x) (z' : St x'), SL D D' ρ φ z z' → Stop D j z → nextPeel x.2.1 z = none → nextPeel x'.2.1 z' = none) (fuel : ℕ) :
    ∀ (fuel' : ℕ) (z : St x) (z' : St x'), SL D D' ρ φ z z' → Good D j (peelTrace x.2.1 fuel z) z →
      Fintype.card (DiskDart z.disk.filling.2) < fuel → Fintype.card (DiskDart z'.disk.filling.2) < fuel' →
      List.Forall₂ (EventLift D D' ρ) (peelTrace x.2.1 fuel z) (peelTrace x'.2.1 fuel' z') := by
  induction fuel with
  | zero => intro _ _ _ _ _ h1; omega
  | succ fuel ih =>
    intro fuel' z z' S hG h1 h2
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      cases hn : nextPeel x.2.1 z with
      | none =>
        rw [trace_none hn] at hG ⊢
        have hn' : nextPeel x'.2.1 z' = none := by
          rcases hG with hG | hG
          · exact stop_miss h ht hφ S hG hn
          · exact hP z z' S hG hn
        rw [trace_none hn']; exact .nil
      | some a =>
        rw [trace_some hn] at hG ⊢
        have ha := nextPeel_some hn
        obtain ⟨h3, h4⟩ := step_forth h ht hφ S ha hG.1
        cases hn' : nextPeel x'.2.1 z' with
        | none => exact (nextPeel_none hn' h3).elim
        | some a' =>
          have ha' := nextPeel_some hn'
          obtain ⟨h5, h6⟩ := h4 a' ha'
          rw [trace_some hn']
          exact .cons h5 (ih fuel' _ _ h6 hG.2 (by have := event_smaller ha; omega) (by have := event_smaller ha'; omega))

end CriticalFK.P1765
