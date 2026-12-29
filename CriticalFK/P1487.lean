import CriticalFK.P1487Step
import CriticalFK.P579Plan

/-! P1487: every represented run of steps can be drawn in the map (`P579.GapDrawing`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1487
open I01 S03 ST1 P490 P506 P579

variable {n : ℕ+} {M : ST1.Decorated n}

/-! ### The drawn states -/

theorem run_facts (l : List (F14.Step × S08.Filling)) : ∀ (T : EmbeddedDisk M) (S : S08.Filling) (tr : SegmentTrace),
    DiskGeometry T → Runs T.filling l S →
    let G : DrawnTrace M := ⟨tr, (embeddedRun l T).1, (embeddedRun l T).2⟩
    G.states.length = l.length ∧ G.state 0 = T ∧ DiskGeometry (G.state l.length) ∧
    ∀ u x, l[u]? = some x → DiskGeometry (G.state u) ∧ (G.child u).filling = x.2 ∧
      EmbeddedStep (G.state u) x.1 (G.child u) (G.state (u+1)) := by
  induction l with
  | nil =>
    intro T S tr hT _
    exact ⟨rfl, rfl, hT, fun u x h => by simp at h⟩
  | cons x l ih =>
    intro T S tr hT hR
    cases hR with
    | cons _ C E _ g _ hs hr =>
      obtain ⟨c, e, hc, he⟩ := step_exists hT hs
      have hex : ∃ q : EmbeddedDisk M × EmbeddedDisk M, q.1.filling = C ∧ EmbeddedStep T g q.1 q.2 := ⟨⟨c, e⟩, hc, he⟩
      obtain ⟨h1, h2⟩ := hex.choose_spec
      have h3 := step_splits hT h2
      rw [h1] at h3
      have h4 := splits_unique hs h3
      have hg := (step_facts hT h2).1.gE
      obtain ⟨i1, i2, i3, i4⟩ := ih hex.choose.2 S tr hg (h4 ▸ hr)
      have hrun : embeddedRun ((g, C) :: l) T = ((T, hex.choose.1) :: (embeddedRun l hex.choose.2).1,
          (embeddedRun l hex.choose.2).2) := by
        simp only [embeddedRun]; rw [dite_eq_left hex]
      rw [hrun]
      refine ⟨congrArg (· + 1) i1, rfl, i3, fun u x hx => ?_⟩
      cases u with
      | zero =>
        obtain rfl : (g, C) = x := by simpa using hx
        refine ⟨hT, h1, ?_⟩
        have h5 : EmbeddedStep T g hex.choose.1 (DrawnTrace.state (M := M) ⟨tr, (embeddedRun l hex.choose.2).1,
          (embeddedRun l hex.choose.2).2⟩ 0) := by rw [i2]; exact h2
        exact h5
      | succ u => exact i4 u x (by simpa using hx)

/-! ### Labels -/

theorem height_succ (S : SegmentTrace) {u : ℕ} {x} (h : S.steps[u]? = some x) :
    S.height (u+1) = S.height u + (if x.1.side = .left then x.1.increment else 0) := by
  simp only [SegmentTrace.height, SegmentTrace.path, Int.toNat_natCast, List.take_add_one, h, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, S08.forgetStep,
    ite_true]

theorem floor_succ (S : SegmentTrace) {u : ℕ} {x} (h : S.steps[u]? = some x) :
    S.floor (u+1) = S.floor u - (if x.1.side = .right then x.1.increment else 0) := by
  simp only [SegmentTrace.floor, SegmentTrace.path, Int.toNat_natCast, List.take_add_one, h, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, S08.forgetStep,
    one_ne_zero, ite_false]
  ring

theorem drawn_of {T : EmbeddedDisk M} {l : List (F14.Step × S08.Filling)} {S : S08.Filling} (hT : DiskGeometry T)
    (hR : Runs T.filling l S) : Drawn (drawTrace ⟨T.filling.1, l, S⟩ T) := by
  obtain ⟨h1, h2, h3, h4⟩ := run_facts l T S ⟨T.filling.1, l, S⟩ hT hR
  change (drawTrace ⟨T.filling.1, l, S⟩ T).states.length = _ at h1
  change (drawTrace ⟨T.filling.1, l, S⟩ T).state 0 = T at h2
  change DiskGeometry ((drawTrace ⟨T.filling.1, l, S⟩ T).state _) at h3
  change ∀ u x, l[u]? = some x → DiskGeometry ((drawTrace ⟨T.filling.1, l, S⟩ T).state u) ∧
    ((drawTrace ⟨T.filling.1, l, S⟩ T).child u).filling = x.2 ∧ EmbeddedStep ((drawTrace ⟨T.filling.1, l, S⟩ T).state u) x.1
      ((drawTrace ⟨T.filling.1, l, S⟩ T).child u) ((drawTrace ⟨T.filling.1, l, S⟩ T).state (u+1)) at h4
  have hl : (drawTrace ⟨T.filling.1, l, S⟩ T).trace.steps = l := rfl
  have h0 : (drawTrace ⟨T.filling.1, l, S⟩ T).trace.height 0 = 0 := by
    simp [SegmentTrace.height, SegmentTrace.path]
  have h0' : (drawTrace ⟨T.filling.1, l, S⟩ T).trace.floor 0 = 1 - T.filling.1 := by
    simp [SegmentTrace.floor, SegmentTrace.path, drawTrace]
  generalize drawTrace ⟨T.filling.1, l, S⟩ T = G at *
  have hx : ∀ u < l.length, ∃ x, l[u]? = some x := fun u hu => ⟨_, List.getElem?_eq_getElem hu⟩
  have hf := fun u x (h : l[u]? = some x) => step_facts (h4 u x h).1 (h4 u x h).2.2
  have hcut : ∀ u < l.length, Cut (G.state u) (G.child u) (G.state (u+1)) := fun u hu =>
    let ⟨x, h⟩ := hx u hu; (hf u x h).1
  have hper : ∀ u ≤ l.length, ((G.state u).filling.1 : ℤ) = G.trace.height u - G.trace.floor u + 1 := by
    intro u
    induction u with
    | zero => intro _; rw [h2, h0, h0']; ring
    | succ u ih =>
      intro hu
      obtain ⟨x, h⟩ := hx u (by omega)
      have := ih (by omega)
      rw [(hf u x h).2.1, height_succ _ (hl ▸ h), floor_succ _ (hl ▸ h), this]
      cases x.1.side <;> simp <;> ring
  have hW : G.trace.steps.length = l.length := by rw [hl]
  unfold Drawn
  simp only [hW]
  refine ⟨h1, fun u hu => ⟨?_, hper u hu⟩, fun u x h => (h4 u x (hl ▸ h)).2, fun u hu => (hcut u hu).cells, ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hu with h | rfl
    · obtain ⟨x, h⟩ := hx u h
      exact (h4 u x h).1
    · exact h3
  · intro u v huv hv L hL
    induction v, huv using Nat.le_induction with
    | base => rfl
    | succ v huv ih =>
      rw [ih (by omega) fun w h1 h2 => hL w h1 (by omega)]
      obtain ⟨x, h⟩ := hx v (by omega)
      have b1 := hL v huv (by omega)
      have b2 := hL (v+1) (by omega) le_rfl
      have p1 := hper v (by omega)
      have p2 := hper (v+1) hv
      have q := height_succ G.trace (hl ▸ h)
      refine (hf v x h).2.2 _ _ (by omega) (by omega) (by omega) (by omega) ?_
      generalize (if x.1.side = .left then x.1.increment else 0) = d at q ⊢
      omega
  · intro u v huv hv
    induction v, huv using Nat.le_induction with
    | base =>
      rintro x ⟨hx | hx, hc⟩
      · exact (hcut u (by omega)).rim_expo ⟨hx, hc⟩
      · exact (hcut u (by omega)).rim_child ⟨hx, hc⟩
    | succ v huv ih =>
      rintro x ⟨hx, hc⟩
      have hk := hcut v (by omega)
      exact hk.rim_next ⟨ih (by omega) ⟨hx, hk.subE hc⟩, hc⟩

/-! ### The balanced traces -/

/-- The chosen disk of a code, as in `balancedTrace`. -/
def dec (d : F14.DiskCode) : S08.Filling := (decodedDisk d).getD pointFilling

theorem dec_eq {d : F14.DiskCode} {T : S08.Filling} (h : Represents d T) : dec d = T := by
  have hex : ∃ D, Represents d D := ⟨T, h⟩
  simp only [dec, decodedDisk, dite_eq_left hex, Option.getD_some]
  exact P503.represents_unique d hex.choose_spec h

theorem reroot_refl {p : ℕ} (D : Disk p) : I01.IsReroot D D 0 := by
  unfold I01.IsReroot
  split_ifs with h
  · rfl
  · obtain ⟨r, hr⟩ := bd_exists D (by omega) 0
    refine ⟨r, hr, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, by rw [hr]; rfl, fun i _ => ?_⟩
    have := P487.bd_iter D hr i
    rw [Nat.zero_add] at this
    rw [this]; rfl

theorem code_splits {c : F14.DiskCode} {T : S08.Filling} (hn : c ≠ .point) (h : Represents c T) :
    ∃ C E, Represents c.detached C ∧ Represents c.retained E ∧ Splits T c.step C E := by
  cases c with
  | point => exact (hn rfl).elim
  | bridge a b =>
    obtain ⟨D, D', E, hr, ha, hb, hp, hT⟩ := h
    simp only [F14.DiskCode.detached, F14.DiskCode.retained, F14.DiskCode.step]
    split_ifs at hr ⊢ with hab
    · cases P503.isReroot_unique (reroot_refl D) hr
      exact ⟨_, _, ha, hb, rfl, hp, hT⟩
    · exact ⟨_, _, hb, ha, rfl, D, hp, hT, hr⟩
  | ring p s runs a b =>
    obtain ⟨D, E, E', hr, ha, hb, hp, hT⟩ := h
    refine ⟨_, _, ha, hb, E, ?_, hr⟩
    rcases T with ⟨t, T⟩
    dsimp only at hp
    subst hp
    exact hT

theorem runs_segment (p t : ℕ) : ∀ (c : F14.DiskCode) (T : S08.Filling), Represents c T →
    Runs T ((F14.runSegment p t c).word.zip ((F14.runSegment p t c).fillings.map dec))
      ((((F14.runSegment p t c).fillings.map dec)[(F14.runSegment p t c).word.length]?).getD pointFilling) := by
  have hnil : ∀ (c : F14.DiskCode) (T : S08.Filling), Represents c T → Runs T [] (dec c) := fun c T h => by
    rw [dec_eq h]; exact .nil T T rfl (reroot_refl _)
  induction t with
  | zero => intro c T h; exact hnil c T h
  | succ t ih =>
    intro c T h
    by_cases hb : F14.InBand p c.perimeter ∧ c ≠ .point
    · obtain ⟨C, E, h1, h2, h3⟩ := code_splits hb.2 h
      simp only [F14.runSegment, ite_eq_left hb, F14.SegmentOutput.prepend, List.map_cons, List.zip_cons_cons,
        List.length_cons, List.getElem?_cons_succ, dec_eq h1]
      exact .cons T C E _ _ _ h3 (ih _ _ h2)
    · simp only [F14.runSegment, ite_eq_right hb]
      exact hnil c T h

theorem GapDrawing_of : CriticalFK.P579.GapDrawing :=
  ⟨fun _ _ _ _ _ hT hR => drawn_of hT hR, fun c T _ h => runs_segment _ _ c T h⟩

#print axioms GapDrawing_of

end CriticalFK.P1487
