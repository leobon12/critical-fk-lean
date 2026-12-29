import CriticalFK.P2113Cuts

/-! P2113: what is known of the two runs (`Duo`), and the order of their cuts. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}

/-- A cut has the name of a tick, the same in both stages. -/
theorem tick_of {h h' n n' t t'} (T : TwinCut h h' n n' t t') : ∃ τ : Tick, (∀ S : Stage, S.h = h → Adms S → S.IsTick n τ ∧ S.tick τ = Stp S n t) ∧ ∀ S : Stage, S.h = h' → Adms S → S.IsTick n' τ ∧ S.tick τ = Stp S n' t' := by
  cases T with
  | start => exact ⟨.start, fun S _ _ => ⟨trivial, rfl⟩, fun S _ _ => ⟨trivial, rfl⟩⟩
  | @first i r r' a b c d e f =>
    refine ⟨.first i, fun S hS hA => ?_, fun S hS hA => ?_⟩ <;> subst hS
    · subst c; exact ⟨⟨r, a, rfl, e⟩, (first_eq hA a).1⟩
    · subst d; exact ⟨⟨r', b, rfl, f⟩, (first_eq hA b).1⟩
  | @last i r r' a b c d e f =>
    refine ⟨.last i, fun S hS hA => ?_, fun S hS hA => ?_⟩ <;> subst hS
    · subst c; exact ⟨⟨r, a, rfl, e⟩, (first_eq hA a).2⟩
    · subst d; exact ⟨⟨r', b, rfl, f⟩, (first_eq hA b).2⟩

theorem tick_order {S S' : Stage} (H : SameClock S S') {n τ σ} (h1 : S.IsTick n τ) (h2 : S.IsTick n σ) : (S.tick τ ≤ S.tick σ ↔ S'.tick τ ≤ S'.tick σ) := by
  cases τ with
  | start => exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
  | first i =>
    obtain ⟨r, a, b, c⟩ := h1
    cases σ with
    | start => exact Nat.le_zero.trans ((H.zero i r a c).1.trans Nat.le_zero.symm)
    | first i' => obtain ⟨r', a', b', c'⟩ := h2; exact (H.order i i' r r' a a' c c' (b.trans b'.symm)).1
    | last i' => obtain ⟨r', a', b', c'⟩ := h2; exact (H.order i i' r r' a a' c c' (b.trans b'.symm)).2.1
  | last i =>
    obtain ⟨r, a, b, c⟩ := h1
    cases σ with
    | start => exact Nat.le_zero.trans ((H.zero i r a c).2.trans Nat.le_zero.symm)
    | first i' => obtain ⟨r', a', b', c'⟩ := h2; exact (H.order i i' r r' a a' c c' (b.trans b'.symm)).2.2.1
    | last i' => obtain ⟨r', a', b', c'⟩ := h2; exact (H.order i i' r r' a a' c c' (b.trans b'.symm)).2.2.2

/-- What is known of the two runs. -/
structure Duo (p : PrimaryData Ω) (z : Ω × MosaicMarks) (h : ℕ) (p' : PrimaryData Ω') (z' : Ω' × MosaicMarks) (h' : ℕ) : Prop where
  one : Pt p z h
  two : Pt p' z' h'
  form : SameForm (mosaicRequests h) (mosaicRequests h')
  clock : ∀ᶠ j in atTop, SameClock ((run p z h).stage j) ((run p' z' h').stage j)
  walk : ∀ᶠ j in atTop, TwinWalk ((run p z h).stage j).code (p.finite j z.1) (p.scale j) z.2 ((run p' z' h').stage j).code (p'.finite j z'.1) (p'.scale j) z'.2
  far : FarOrder (run p z h).stage (run p' z' h').stage

section duo
variable (D : Duo p z h p' z' h')
include D

theorem Duo.adms : (∀ᶠ j in atTop, Adms ((run p z h).stage j)) ∧ ∀ᶠ j in atTop, Adms ((run p' z' h').stage j) := ⟨D.one.site.adm, D.two.site.adm⟩

theorem Duo.partner {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) : ∃ r', (mosaicRequests h')[i]? = some r' ∧ SameRequest r r' ∧ r'.address.length = r.address.length := by
  have hl : i < (mosaicRequests h').length := by rw [D.form.length]; exact (List.getElem?_eq_some_iff.1 hr).1
  exact ⟨_, List.getElem?_eq_getElem hl, (D.form.form _ _ _ hr (List.getElem?_eq_getElem hl)).1, (D.form.form _ _ _ hr (List.getElem?_eq_getElem hl)).2.2⟩

theorem Duo.caller {n n'} (hn : Name h h' n n') : (∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j z.1) n = some c) ∧ ∀ᶠ j in atTop, ∃ c, mosaicCaller (p'.finite j z'.1) n' = some c := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨i, k, r, r', h1, h2, h3, h4, rfl, rfl⟩
  · exact ⟨(here_root D.one.site.ready).1, (here_root D.two.site.ready).1⟩
  · have key : ∀ᶠ j in atTop, (mosaicCaller (p.finite j z.1) (r.address.take k)).isSome = true ∧ (mosaicCaller (p'.finite j z'.1) (r'.address.take k)).isSome = true := D.clock.mono fun j hj => by
      have := hj.callers i r k h1 h3
      have e1 : ((run p z h).stage j).addr i k = r.address.take k := by unfold Stage.addr; rw [show ((run p z h).stage j).req i = some r from h1]; rfl
      have e2 : ((run p' z' h').stage j).addr i k = r'.address.take k := by unfold Stage.addr; rw [show ((run p' z' h').stage j).req i = some r' from h2]; rfl
      rw [e1, e2] at this; exact this
    exact ⟨key.mono fun j hj => Option.isSome_iff_exists.1 hj.1, key.mono fun j hj => Option.isSome_iff_exists.1 hj.2⟩

theorem Duo.order {n n' t t' u u'} (a : TwinCut h h' n n' t t') (b : TwinCut h h' n n' u u') :
    ∀ᶠ j in atTop, (Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u ↔ Stp ((run p' z' h').stage j) n' t' ≤ Stp ((run p' z' h').stage j) n' u') := by
  obtain ⟨τ, a1, a2⟩ := tick_of a
  obtain ⟨σ, b1, b2⟩ := tick_of b
  filter_upwards [D.clock, D.adms.1, D.adms.2] with j h1 h2 h3
  rw [← (a1 _ rfl h2).2, ← (b1 _ rfl h2).2, ← (a2 _ rfl h3).2, ← (b2 _ rfl h3).2]
  exact tick_order h1 (a1 _ rfl h2).1 (b1 _ rfl h2).1

end duo

end CriticalFK.P2113
