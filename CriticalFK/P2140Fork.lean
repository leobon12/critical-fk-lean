import CriticalFK.P2139At
import CriticalFK.P2141Tree
import CriticalFK.P1291Frame

/-! P2140: two explorations of related disks towards different targets. As long as the side of the first route on which the second target
stands is long, the same steps are made, with the same disks and rings. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2140
open I01 S03 S08 S48 P656 P659 P2046 P1291

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

/-- The event a, with another frame after it. -/
def swap (a : PeelEvent (ST1.representative x.1.1)) (g : SlotFrame) : PeelEvent (ST1.representative x.1.1) :=
  ⟨a.step, a.instruction, a.child, ⟨a.after.disk, g⟩⟩

/-- The steps a (from z) and a' (from z') are the same step, seen from routes with perhaps different targets. -/
def Same (S : Across x y) (tw : Bool) (z : PeelState (ST1.representative x.1.1)) (a : PeelEvent (ST1.representative x.1.1))
    (z' : PeelState (ST1.representative y.1.1)) (a' : PeelEvent (ST1.representative y.1.1)) : Prop :=
  ∃ g g', g.active = z.frame.active ∧ IsPeelEvent x ⟨z.disk, g⟩ (swap a g') ∧ StateRel S ⟨z.disk, g⟩ z' ∧ IsPeelEvent y z' a' ∧
    EventRel S tw (swap a g') a'

variable {S : Across x y} {tw : Bool} {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
  {z' : PeelState (ST1.representative y.1.1)} {a' : PeelEvent (ST1.representative y.1.1)}

/-- The panel reads disk and active slot only. -/
theorem panel_swap {D : EmbeddedDisk (ST1.representative x.1.1)} {f g f' : SlotFrame} (h : g.active = f.active) :
    facePanel x ⟨D, f⟩ a = facePanel x ⟨D, g⟩ (swap a f') := by
  obtain ⟨t, u, r, s⟩ := f
  obtain ⟨t', u', r', s'⟩ := g
  cases h
  rfl

theorem Same.child (h : Same S tw z a z' a') : DiskRel S.rel a.child a'.child := by
  obtain ⟨g, g', -, -, -, -, h⟩ := h; exact h.2.1
theorem Same.disk (h : Same S tw z a z' a') : DiskRel S.rel z.disk z'.disk := by
  obtain ⟨g, g', -, -, h, -, -⟩ := h; exact h.1
theorem Same.after (h : Same S tw z a z' a') : DiskRel S.rel a.after.disk a'.after.disk := by
  obtain ⟨g, g', -, -, -, -, h⟩ := h; exact h.2.2.1.1
theorem Same.step (h : Same S tw z a z' a') : a.step = a'.step := by
  obtain ⟨g, g', -, -, -, -, h⟩ := h; exact h.1
theorem Same.blue (h : Same S tw z a z' a') : a'.child.blue = (tw ^^ a.child.blue) := by
  obtain ⟨g, g', -, -, -, -, h⟩ := h; exact h.2.2.2.1

theorem Same.mate (F : P2139.Fair S) (h : Same S tw z a z' a') {s s' r r'} (hs : S.rel s s') (hr : S.rel r r') :
    Mate x z a s r ↔ Mate y z' a' s' r' := by
  obtain ⟨g, g', h1, h2, h3, h4, h5⟩ := h
  have e : Mate x z a s r ↔ P2139.MateOf (facePanel x ⟨z.disk, g⟩ (swap a g')) a.child s r := by
    rw [← panel_swap (f := z.frame) h1]; exact Iff.rfl
  exact e.trans (P2139.mateOf_iff F (P2139.panel_rel F h3 h2 h4 h5) h5.2.1 hs hr)

theorem Same.glued (F : P2139.Fair S) (h : Same S tw z a z' a') {s s'} (hs : S.rel s s') : Glued x z a s ↔ Glued y z' a' s' := by
  obtain ⟨g, g', h1, h2, h3, h4, h5⟩ := h
  exact P2139.glued_iff (z := ⟨z.disk, g⟩) (a := swap a g') F h3 h5 hs

/-- **The two routes agree** as long as the side s stays longer than the height, with states and rings. -/
theorem trace_same (S : Across x y) {s : Side} {h : ℕ} (fuel : ℕ) :
    ∀ (fuel' : ℕ) (z : PeelState (ST1.representative x.1.1)) (g : SlotFrame)
      (z' : PeelState (ST1.representative y.1.1)), z.Valid → z'.Valid →
      Located z.disk → Located z'.disk → Fork s h z.frame g → StateRel S ⟨z.disk, g⟩ z' → z'.disk.blue = (tw ^^ z.disk.blue) →
      Fintype.card (DiskDart z'.disk.filling.2) < fuel' → ∀ n : ℕ,
      (∀ i < n, ∀ a : PeelEvent (ST1.representative x.1.1), (peelTrace x fuel z)[i]? = some a → h < (a.after.frame.sideList s).length) →
      ∀ i < n, ∀ a : PeelEvent (ST1.representative x.1.1), (peelTrace x fuel z)[i]? = some a →
        ∃ a' y₁ y₂, (peelTrace y fuel' z')[i]? = some a' ∧ P872.before z (peelTrace x fuel z) i = some y₁ ∧
          P872.before z' (peelTrace y fuel' z') i = some y₂ ∧ Same S tw y₁ a y₂ a' := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ n _ i _ a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro fuel' z g z' hv hv' hz hz' H hS hb₀ hf n hn i hi a ha
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      cases hp : nextPeel x z with
      | none => simp [peelTrace, hp] at ha
      | some b =>
        have hb := nextPeel_some hp
        have h0 := hn 0 (by omega) b (by simp [peelTrace, hp])
        obtain ⟨g', hb', H'⟩ := fork_event H hb h0
        obtain ⟨c, hc⟩ := event_exists_transfer S (z := ⟨z.disk, g⟩) hz hz'.toPlaced hv' hS hb'
        cases hq : nextPeel y z' with
        | none => exact (nextPeel_none hq ⟨c, hc⟩).elim
        | some b' =>
          have hc := nextPeel_some hq
          have he := events_color_related S (z := ⟨z.disk, g⟩) hz hz' hS hb₀ hb' hc
          simp only [peelTrace, hp, hq] at ha hn ⊢
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
            subst ha
            exact ⟨b', z, z', by simp, by simp [P872.before], by simp [P872.before], g, g', H.active, hb', hS, hc, he⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at ha ⊢
            obtain ⟨a', y₁, y₂, q1, q2, q3, q4⟩ := ih fuel' b.after g' b'.after hb.2.1 hc.2.1 (event_located hz hb).2
              (event_located hz' hc).2 H' he.2.2.1 he.2.2.2.2 (by have := event_smaller hc; omega) (n - 1)
              (fun i hi a ha => hn (i + 1) (by omega) a (by simpa using ha)) i (by omega) a ha
            refine ⟨a', y₁, y₂, q1, ?_, ?_, q4⟩
            · cases i with
              | zero => simpa [P872.before] using q2
              | succ i => simpa [P872.before] using q2
            · cases i with
              | zero => simpa [P872.before] using q3
              | succ i => simpa [P872.before] using q3

end CriticalFK.P2140
