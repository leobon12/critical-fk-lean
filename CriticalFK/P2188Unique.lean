import CriticalFK.P2114Plan
import CriticalFK.P2135Cuts
import CriticalFK.P2113Good

/-! P2188, part 1: at one caller and one place `P2114.LReads` has one number (`reads_unique`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2188
open I01 P2069 P1995 P598 P2067 P1645 P2114

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {q : MosaicRequests} {u : MosaicMarks} {C : ℕ → Bool → ℝ}

theorem ix_inj {s s' : F14.Side} (h : ix s = ix s') : s = s' := by
  cases s <;> cases s' <;> first | rfl | (simp [ix] at h)

/-- A designated jump of a caller is one child, born at one time. -/
theorem jump_one {v : SurfaceInput} (F : TreeFine v) {i : ℕ} {A A' b : S12.Address} {n n' : ℕ} {k k' : Fin 2} {τ τ' : ℝ≥0} (h : JumpIs v q u i A b n k τ) (h' : JumpIs v q u i A' b n' k' τ') : n = n' ∧ τ = τ' := by
  obtain ⟨r, f, ε, a1, -, a2, a3, a4, a5⟩ := h
  obtain ⟨r', f', ε', b1, -, b2, b3, b4, b5⟩ := h'
  cases a1.symm.trans b1
  cases a2.symm.trans b2
  obtain rfl := picks_unique F (by exact_mod_cast a3) a4 b4
  exact ⟨rfl, F.once _ _ _ _ _ _ a5 b5⟩

theorem time_one {v : SurfaceInput} (F : TreeFine v) {X : ℝ} {A b : S12.Address} {t : MosaicTime} {c c' : Cut} (h : TimeOf v q u X A b t c) (h' : TimeOf v q u X A b t c') : c = c' := by
  cases t with
  | start => exact Eq.trans h (Eq.symm h')
  | stop => exact h.elim
  | mark lo hi k => exact Prod.ext (NNReal.coe_injective (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
  | beforeJump i =>
    obtain ⟨h1, n, k, h2⟩ := h
    obtain ⟨h1', n', k', h2'⟩ := h'
    exact Prod.ext (jump_one F h2 h2').2 (h1.trans h1'.symm)
  | afterJump i =>
    obtain ⟨h1, n, k, h2⟩ := h
    obtain ⟨h1', n', k', h2'⟩ := h'
    exact Prod.ext (jump_one F h2 h2').2 (h1.trans h1'.symm)

theorem tick_one {v : SurfaceInput} (F : TreeFine v) {b : S12.Address} {t : Tick} {c c' : Cut} (h : TickIs v q u C b t c) (h' : TickIs v q u C b t c') : c = c' := by
  obtain ⟨-, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  cases t with
  | start => exact Eq.trans h (Eq.symm h')
  | first i =>
    obtain ⟨r, a1, -, a2⟩ := h
    obtain ⟨r', b1, -, b2⟩ := h'
    cases a1.symm.trans b1
    exact time_one F a2 b2
  | last i =>
    obtain ⟨r, a1, -, a2⟩ := h
    obtain ⟨r', b1, -, b2⟩ := h'
    cases a1.symm.trans b1
    exact time_one F a2 b2

theorem frac_one {X : ℝ} {t : MosaicTime} {c c' : ℝ} (h : FracOf X t c) (h' : FracOf X t c') : c = c' := by
  cases t with
  | start => exact Eq.trans h (Eq.symm h')
  | stop => exact Eq.trans h (Eq.symm h')
  | mark lo hi k => exact h.1.trans h'.1.symm
  | beforeJump i => exact h.elim
  | afterJump i => exact h.elim

/-- The designated child of a request: caller, number, side, time. -/
theorem picked_one (S : P1860.Fit x ω) {i : ℕ} {r r' : MosaicRequest} {b b' : S12.Address} {n n' : ℕ} {s s' : F14.Side} {τ τ' : ℝ≥0} (h : Picked (surfaceInput x ω) q u i r b n s τ)
    (h' : Picked (surfaceInput x ω) q u i r' b' n' s' τ') : r = r' ∧ b = b' ∧ n = n' ∧ s = s' ∧ τ = τ' := by
  have F := P2135.tree_fine S
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  cases a1.symm.trans b1
  obtain rfl := name_unique F _ a2 b2
  obtain ⟨rfl, rfl⟩ := jump_one F a3 b3
  obtain ⟨-, -, -, -, -, -, -, -, a4⟩ := a3
  obtain ⟨-, -, -, -, -, -, -, -, b4⟩ := b3
  exact ⟨rfl, rfl, rfl, ix_inj (born_side S a4 b4), rfl⟩

theorem kid_one {v : SurfaceInput} {b : S12.Address} {n : ℕ} {s s' : F14.Side} {τ τ' : ℝ≥0} {f f' : Bool} {L L' : ℝ} (h : Kid v b n s τ f L) (h' : Kid v b n s' τ' f' L') : L = L' := by
  obtain ⟨-, c, a1, -, a2⟩ := h
  obtain ⟨-, c', b1, -, b2⟩ := h'
  cases a1.symm.trans b1
  exact a2.symm.trans b2

/-- The cut at which a height is read is part of the name of the place. -/
theorem tick_name {v : SurfaceInput} {f : Spot} {b : S12.Address} {s : F14.Side} {t : Tick} {y : ℝ} (H : LReads v q u C f b (.side s t) y) : t = P2113.tickOf f := by cases H <;> rfl

/-- **One place has one number.** -/
theorem reads_unique (S : P1860.Fit x ω) (f : Spot) : ∀ (b b' : S12.Address) (l : Loc) (V V' : ℝ), b = b' → LReads (surfaceInput x ω) q u C f b l V → LReads (surfaceInput x ω) q u C f b' l V' → V = V' := by
  have F := P2135.tree_fine S
  have one : ∀ {b : S12.Address} {p p' : S12.PrimaryNode}, nodeAt (surfaceInput x ω) b = some p → nodeAt (surfaceInput x ω) b = some p' → p = p' := fun h h' => Option.some.inj (h.symm.trans h')
  induction f with
  | root => rintro b _ l V V' rfl H H'; cases H; cases H'; rfl
  | full => rintro b _ l V V' rfl H H'; cases H with | full h => cases H' with | full h' => rw [one h h']
  | source => rintro b _ l V V' rfl H H'; cases H with | source h => cases H' with | source h' => rw [one h h']
  | target => rintro b _ l V V' rfl H H'; cases H with | target h => cases H' with | target h' => rw [one h h']
  | loose => rintro b _ l V V' rfl H H'; cases H with | loose h => cases H' with | loose h' => rw [one h h']
  | low s t₁ t₂ t₃ =>
    rintro b _ l V V' rfl H H'
    cases H with | low h a1 a2 a3 _ _ =>
    cases H' with | low h' b1 b2 b3 _ _ =>
    rw [one h h', tick_one F a1 b1, tick_one F a2 b2]
  | slice i e =>
    rintro b _ l V V' rfl H H'
    cases H with | slice _ h a1 a2 a3 =>
    cases H' with | slice _ h' b1 b2 b3 =>
    obtain ⟨rfl, -, rfl, -, rfl⟩ := picked_one S a1 b1
    rw [one h h', kid_one a2 b2, frac_one a3 b3]
  | blue i e =>
    rintro b _ l V V' - H H'
    cases H with | blue a h a1 =>
    cases H' with | blue a' h' b1 =>
    cases a.symm.trans a'
    rw [one h h', frac_one a1 b1]
  | red i e =>
    rintro b _ l V V' - H H'
    cases H with | red a h a1 =>
    cases H' with | red a' h' b1 =>
    cases a.symm.trans a'
    rw [one h h', frac_one a1 b1]
  | inside i e =>
    rintro b b' l V V' - H H'
    cases H with | inside _ a1 a2 a3 =>
    cases H' with | inside _ b1 b2 b3 =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := picked_one S a1 b1
    rw [kid_one a2 b2, frac_one a3 b3]
  | fall s f ih =>
    rintro b _ l V V' rfl H H'
    cases H with
    | fall h a1 a2 =>
      cases H' with
      | fall h' b1 b2 => rw [one h h', ih _ _ _ _ _ rfl a1 b1]
      | aim h' => cases a1 with | target a1 => exact absurd (by rw [one h a1]) a2
    | aim h =>
      cases H' with
      | fall h' b1 b2 => cases b1 with | target b1 => exact absurd (by rw [one h' b1]) b2
      | aim h' => rw [one h h']
  | stay t f ih =>
    rintro b _ l V V' rfl H H'
    cases H with | stay _ _ _ a1 _ =>
    cases H' with | stay _ _ _ b1 _ =>
    cases tick_name a1
    cases tick_name b1
    exact ih _ _ _ _ _ rfl a1 b1
  | born i f ih =>
    rintro b b' l V V' - H H'
    cases H with | born h a1 a2 a3 _ _ =>
    cases H' with | born h' b1 b2 b3 _ _ =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := picked_one S a1 b1
    rw [one h h', ih _ _ _ _ _ rfl a3 b3]

end CriticalFK.P2188
#print axioms CriticalFK.P2188.reads_unique
