import CriticalFK.P2009Step
import CriticalFK.P1491Use
import CriticalFK.P1492Setup

/-! P2009: one exploration drawn in two spheres. If the first disks are the same part of one disk `F`, drawn by `u` and by `v`, then so are
all later polygons and all detached disks (`Rel`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2009
open I01 S03 S08 P490 P506 P579

variable {m n : ℕ+} {M : ST1.Decorated m} {N : ST1.Decorated n} {F : S08.Filling}

/-- `T` is the piece `P` of the disk drawn by `u`. -/
def Fit (u : DiskDart F.2 → TutteSide M) (T : EmbeddedDisk M) (P : S48.Piece F) : Prop :=
  T = ⟨P.filling, fun a => u (P.dart a), T.anchor, T.blue⟩

theorem Fit.of {u : DiskDart F.2 → TutteSide M} {T : EmbeddedDisk M} {κ : DiskDart T.filling.2 → DiskDart F.2}
    (h : ∀ a, T.dart a = u (κ a)) : Fit u T ⟨T.filling, κ⟩ := by
  obtain ⟨f, d, a, b⟩ := T
  exact congrArg (fun d => EmbeddedDisk.mk f d a b) (funext h)

/-- The same part of `F` in two spheres; `c` tells whether the colours are exchanged. -/
structure Rel (u : DiskDart F.2 → TutteSide M) (v : DiskDart F.2 → TutteSide N) (c : Bool) (T : EmbeddedDisk M) (T' : EmbeddedDisk N) : Prop where
  piece : ∃ P : S48.Piece F, Fit u T P ∧ Fit v T' P ∧
    (P.filling.1 = 0 → ∃ a, T.point = sideOrigin M (u a) ∧ T'.point = sideOrigin N (v a))
  blue : T'.blue = (T.blue ^^ c)

variable {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {c : Bool}

theorem step_unique {T : S08.Filling} {b b' : SideLengths} {g : F14.Step} (hb : b.perimeter = T.1) (hc : lengthStep b g = some b')
    {C E C' E' : S48.Piece T} (h : S48.Attach T g C E) (h' : S48.Attach T g C' E') : C = C' ∧ E = E' :=
  P489.attach_unique hb.symm hc h h'

theorem Rel.step {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk N} {g : F14.Step} {b b' : SideLengths} (h : Rel u v c T T')
    (hT : DiskGeometry T) (hT' : DiskGeometry T') (hb : b.perimeter = T.filling.1) (hc : lengthStep b g = some b')
    (hs : EmbeddedStep T g C E) (hs' : EmbeddedStep T' g C' E') : Rel u v c C C' ∧ Rel u v c E E' := by
  obtain ⟨⟨P, h1, h2, h3⟩, h4⟩ := h
  obtain ⟨f, d, a, bl⟩ := T
  obtain ⟨f', d', a', bl'⟩ := T'
  cases h1; cases h2
  dsimp only at h3 h4 hb
  have h2p : 2 ≤ P.filling.1 := by rw [← hb]; unfold SideLengths.perimeter; omega
  obtain ⟨κ, l, D⟩ := step_data hT h2p hs
  obtain ⟨κ', l', D'⟩ := step_data hT' h2p hs'
  obtain ⟨e1, e2⟩ := step_unique (T := P.filling) hb hc D.attach D'.attach
  have hp : 0 < P.filling.1 := by omega
  constructor
  · refine ⟨⟨⟨C.filling, fun a => P.dart (κ a)⟩, Fit.of D.child, ?_, fun hz => ⟨_, D.pointC hz hp, D'.pointC ?_ hp⟩⟩, ?_⟩
    · have h5 : Fit v C' ⟨C'.filling, fun a => P.dart (κ' a)⟩ := Fit.of D'.child
      have h6 : (⟨C'.filling, fun a => P.dart (κ' a)⟩ : S48.Piece F) = ⟨C.filling, fun a => P.dart (κ a)⟩ :=
        congrArg (fun Q : S48.Piece P.filling => (⟨Q.filling, fun a => P.dart (Q.dart a)⟩ : S48.Piece F)) e1.symm
      rwa [h6] at h5
    · rw [← congrArg (fun Q : S48.Piece P.filling => Q.filling.1) e1]; exact hz
    · rw [D.blueC, D'.blueC]
      rcases g with ⟨_, _⟩ | ⟨_, _⟩
      · exact h4
      · dsimp only; rw [h4]; cases bl <;> cases c <;> rfl
  · refine ⟨⟨⟨E.filling, fun a => P.dart (l a)⟩, Fit.of D.next, ?_, fun hz => ⟨_, D.pointE hz hp, D'.pointE ?_ hp⟩⟩, ?_⟩
    · have h5 : Fit v E' ⟨E'.filling, fun a => P.dart (l' a)⟩ := Fit.of D'.next
      have h6 : (⟨E'.filling, fun a => P.dart (l' a)⟩ : S48.Piece F) = ⟨E.filling, fun a => P.dart (l a)⟩ :=
        congrArg (fun Q : S48.Piece P.filling => (⟨Q.filling, fun a => P.dart (Q.dart a)⟩ : S48.Piece F)) e2.symm
      rwa [h6] at h5
    · rw [← congrArg (fun Q : S48.Piece P.filling => Q.filling.1) e2]; exact hz
    · rw [D.blueE, D'.blueE]; exact h4

/-- What a drawn exploration with admissible lengths is made of. -/
structure Good (G : DrawnTrace M) (l : List (F14.Step × S08.Filling)) : Prop where
  len : G.states.length = l.length
  geo : ∀ k ≤ l.length, DiskGeometry (G.state k)
  geoC : ∀ k, DiskGeometry (G.child k)
  step : ∀ k x, l[k]? = some x → EmbeddedStep (G.state k) x.1 (G.child k) (G.state (k+1))
  size : ∀ k x, l[k]? = some x → ∃ b b' : SideLengths, b.perimeter = (G.state k).filling.1 ∧ lengthStep b x.1 = some b'
  last : G.last = G.state l.length
  late : ∀ k, l.length ≤ k → G.child k = G.last
  lateS : ∀ k, l.length ≤ k → G.state k = G.last

/-- The survivor of the drawing is the survivor of the run. -/
theorem run_last (l : List (F14.Step × S08.Filling)) : ∀ (T : EmbeddedDisk M) (S : S08.Filling), DiskGeometry T → Runs T.filling l S →
    (embeddedRun l T).2.filling = S := by
  induction l with
  | nil =>
    intro T S _ hR
    cases hR with
    | nil _ _ h hr =>
      change T.filling = S
      have h1 : IsReroot (h ▸ T.filling.2) (h ▸ T.filling.2) 0 := P1487.reroot_refl _
      have h2 := P503.isReroot_unique h1 hr
      generalize T.filling = A at h h2
      obtain ⟨p, A⟩ := A
      obtain ⟨q, S⟩ := S
      dsimp only at h h2
      subst h
      exact congrArg _ h2
  | cons x l ih =>
    intro T S hT hR
    cases hR with
    | cons _ C E _ g _ hs hr =>
      obtain ⟨c, e, hc, he⟩ := P1487.step_exists hT hs
      have hex : ∃ q : EmbeddedDisk M × EmbeddedDisk M, q.1.filling = C ∧ EmbeddedStep T g q.1 q.2 := ⟨⟨c, e⟩, hc, he⟩
      obtain ⟨h1, h2⟩ := hex.choose_spec
      have h3 := P1487.step_splits hT h2
      rw [h1] at h3
      have h4 := P1487.splits_unique hs h3
      have hg := (P1487.step_facts hT h2).1.gE
      have hrun : (embeddedRun ((g, C) :: l) T).2 = (embeddedRun l hex.choose.2).2 := by
        simp only [embeddedRun]; rw [dite_eq_left hex]
      rw [hrun]
      exact ih hex.choose.2 S hg (h4 ▸ hr)

theorem size_drop {l : List F14.Step} : ∀ {b : SideLengths}, (runLengths b l).isSome → ∀ {k : ℕ} {g : F14.Step}, l[k]? = some g →
    ∃ c c', runLengths b (l.take k) = some c ∧ lengthStep c g = some c' ∧ runLengths b (l.take (k+1)) = some c' := by
  induction l with
  | nil => intro b _ k g h; simp at h
  | cons a l ih =>
    intro b h k g hg
    simp only [runLengths] at h
    cases hs : lengthStep b a with
    | none => simp [hs] at h
    | some b' =>
      rw [hs] at h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
        subst hg
        exact ⟨b, b', by simp [runLengths], hs, by simp [runLengths, hs]⟩
      | succ k =>
        rw [List.getElem?_cons_succ] at hg
        obtain ⟨c, c', h1, h2, h3⟩ := ih (b := b') h hg
        exact ⟨c, c', by simpa [runLengths, hs] using h1, h2, by simpa [runLengths, hs] using h3⟩

theorem good_of {T : EmbeddedDisk M} {tr : SegmentTrace} (hT : DiskGeometry T) (hR : Runs T.filling tr.steps tr.survivor)
    {b : SideLengths} (hb : tr.steps ≠ [] → b.perimeter = T.filling.1) (hl : (runLengths b (tr.steps.map Prod.fst)).isSome) :
    Good (drawTrace tr T) tr.steps ∧ (drawTrace tr T).state 0 = T := by
  obtain ⟨h1, h2, h3, h4⟩ := P1487.run_facts tr.steps T tr.survivor tr hT hR
  change (drawTrace tr T).states.length = _ at h1
  change (drawTrace tr T).state 0 = T at h2
  change DiskGeometry ((drawTrace tr T).state _) at h3
  change ∀ u x, tr.steps[u]? = some x → DiskGeometry ((drawTrace tr T).state u) ∧ ((drawTrace tr T).child u).filling = x.2 ∧
    EmbeddedStep ((drawTrace tr T).state u) x.1 ((drawTrace tr T).child u) ((drawTrace tr T).state (u+1)) at h4
  have hlast : (drawTrace tr T).last = (drawTrace tr T).state tr.steps.length := by
    unfold DrawnTrace.state; rw [List.getElem?_eq_none h1.le]; rfl
  have hlate : ∀ k, tr.steps.length ≤ k → (drawTrace tr T).child k = (drawTrace tr T).last := fun k hk => by
    unfold DrawnTrace.child; rw [List.getElem?_eq_none (h1.trans_le hk)]; rfl
  have hlateS : ∀ k, tr.steps.length ≤ k → (drawTrace tr T).state k = (drawTrace tr T).last := fun k hk => by
    unfold DrawnTrace.state; rw [List.getElem?_eq_none (h1.trans_le hk)]; rfl
  have hper : tr.steps ≠ [] → ∀ k, k ≤ tr.steps.length → ∀ c, runLengths b ((tr.steps.map Prod.fst).take k) = some c →
      c.perimeter = ((drawTrace tr T).state k).filling.1 := by
    intro hne k
    induction k with
    | zero => intro _ c hc; simp [runLengths] at hc; rw [h2, ← hc, hb hne]
    | succ k ih =>
      intro hk c hc
      have hx : tr.steps[k]? = some tr.steps[k] := List.getElem?_eq_getElem hk
      obtain ⟨c1, c2, e1, e2, e3⟩ := size_drop hl (k := k) (g := tr.steps[k].1) (by rw [List.getElem?_map, hx]; rfl)
      rw [e3] at hc; cases hc
      have h5 := ih (by omega) c1 e1
      obtain ⟨g1, -, g3⟩ := h4 k _ hx
      have h6 := (P1487.step_facts g1 g3).2.1
      have h7 := P1491.step_next e2
      have h8 : c1.perimeter = c1.left + c1.right + 2 := rfl
      zify
      rw [h6, ← h5, h7]
      revert e2
      generalize tr.steps[k].1 = g
      intro e2
      rcases g with ⟨_ | _, j⟩ | ⟨_ | _, runs⟩ <;> simp only [lengthStep] at e2 <;> split_ifs at e2 with h9 <;>
        simp [P1491.next, P1498.inc, F14.Step.increment, F14.Step.side, SideLengths.get] at h9 ⊢ <;> omega
  refine ⟨⟨h1, fun k hk => ?_, fun k => ?_, fun k x hx => (h4 k x hx).2.2, fun k x hx => ?_, hlast, hlate, hlateS⟩, h2⟩
  · rcases hk.lt_or_eq with h | rfl
    · exact (h4 k _ (List.getElem?_eq_getElem h)).1
    · exact h3
  · rcases Nat.lt_or_ge k tr.steps.length with h | h
    · obtain ⟨g1, -, g3⟩ := h4 k _ (List.getElem?_eq_getElem h)
      exact (P1487.step_facts g1 g3).1.gC
    · rw [hlate k h, hlast]; exact h3
  · obtain ⟨c1, c2, e1, e2, e3⟩ := size_drop hl (k := k) (g := x.1) (by rw [List.getElem?_map, hx]; rfl)
    exact ⟨c1, c2, hper (fun h => by rw [h] at hx; simp at hx) k (List.getElem?_eq_some_iff.1 hx).1.le c1 e1, e2⟩

variable {G : DrawnTrace M} {G' : DrawnTrace N} {l : List (F14.Step × S08.Filling)}

theorem Good.faith (h : Good G l) (h0 : Faith (G.state 0)) : (∀ k ≤ l.length, Faith (G.state k)) ∧ ∀ k, Faith (G.child k) := by
  have key : ∀ k x, l[k]? = some x → Faith (G.state k) → Faith (G.child k) ∧ Faith (G.state (k+1)) := fun k x hx hF => by
    have hk := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨b, b', e1, -⟩ := h.size k x hx
    obtain ⟨κ, l, D⟩ := step_data (h.geo k hk.le) (by rw [← e1]; unfold SideLengths.perimeter; omega) (h.step k x hx)
    exact ⟨D.faithC hF, D.faithE hF⟩
  have h1 : ∀ k ≤ l.length, Faith (G.state k) := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih => exact fun hk => (key k _ (List.getElem?_eq_getElem hk) (ih (by omega))).2
  refine ⟨h1, fun k => ?_⟩
  rcases Nat.lt_or_ge k l.length with hk | hk
  · exact (key k _ (List.getElem?_eq_getElem hk) (h1 k hk.le)).1
  · rw [h.late k hk, h.last]; exact h1 _ le_rfl

/-- **The same exploration in two spheres.** -/
theorem Good.rel (h : Good G l) (h' : Good G' l) (h0 : Rel u v c (G.state 0) (G'.state 0)) :
    (∀ k ≤ l.length, Rel u v c (G.state k) (G'.state k)) ∧ (∀ k, Rel u v c (G.child k) (G'.child k)) ∧ Rel u v c G.last G'.last := by
  have key : ∀ k x, l[k]? = some x → Rel u v c (G.state k) (G'.state k) →
      Rel u v c (G.child k) (G'.child k) ∧ Rel u v c (G.state (k+1)) (G'.state (k+1)) := fun k x hx hF => by
    have hk := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨b, b', e1, e2⟩ := h.size k x hx
    exact hF.step (h.geo k hk.le) (h'.geo k hk.le) e1 e2 (h.step k x hx) (h'.step k x hx)
  have h1 : ∀ k ≤ l.length, Rel u v c (G.state k) (G'.state k) := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih => exact fun hk => (key k _ (List.getElem?_eq_getElem hk) (ih (by omega))).2
  refine ⟨h1, fun k => ?_, ?_⟩
  · rcases Nat.lt_or_ge k l.length with hk | hk
    · exact (key k _ (List.getElem?_eq_getElem hk) (h1 k hk.le)).1
    · rw [h.late k hk, h'.late k hk, h.last, h'.last]; exact h1 _ le_rfl
  · rw [h.last, h'.last]; exact h1 _ le_rfl

end CriticalFK.P2009
#print axioms CriticalFK.P2009.Good.rel
