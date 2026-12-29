import CriticalFK.P1345Point
import CriticalFK.P1648Outer
import CriticalFK.P1648Reach
import CriticalFK.P1647Jump
import CriticalFK.P964Pool

/-! P1345: readings of a stable chart with their values at the formal point (y,δ): lengths of the two sides at the listed cuts,
length of a rim, source and target of a caller. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 P881 P965 P1645 P1647 P1514
open P865 (isRing)
open P872 (step_data)
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The sequence f is read by an affine expression with the value v at the point (y,δ). -/
def VOn (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (f : ℕ → ℤ) (v : ℤ) : Prop :=
  ∃ e : Expr c, (∀ᶠ j in atTop, f j = e.eval (coordY p c z j) (coordE p c z j)) ∧ e.eval y δ = v

variable {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks} {δ : IntVec c.key.schema.chunks}
  {y : IntVec c.key.schema.first.length}

section calculus
variable {f g : ℕ → ℤ} {v w : ℤ}

theorem VOn.congr (h : VOn p c z δ y f v) (e : ∀ᶠ j in atTop, f j = g j) : VOn p c z δ y g v := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, (h1.and e).mono fun j hj => hj.2.symm.trans hj.1, h2⟩

theorem VOn.const (v : ℤ) : VOn p c z δ y (fun _ => v) v := ⟨.unit v, .of_forall fun _ => rfl, rfl⟩

theorem VOn.add (h : VOn p c z δ y f v) (h' : VOn p c z δ y g w) : VOn p c z δ y (fun j => f j + g j) (v + w) := by
  obtain ⟨a, h1, h2⟩ := h
  obtain ⟨b, h3, h4⟩ := h'
  exact ⟨.add a b, (h1.and h3).mono fun j hj => congrArg₂ (· + ·) hj.1 hj.2, congrArg₂ (· + ·) h2 h4⟩

theorem VOn.neg (h : VOn p c z δ y f v) : VOn p c z δ y (fun j => - f j) (-v) := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨.neg a, h1.mono fun j hj => congrArg (- ·) hj, congrArg (- ·) h2⟩

theorem VOn.sub (h : VOn p c z δ y f v) (h' : VOn p c z δ y g w) : VOn p c z δ y (fun j => f j - g j) (v - w) :=
  (h.add h'.neg).congr (.of_forall fun _ => (sub_eq_add_neg _ _).symm)

theorem VOn.aff {F} (hF : Aff c F) (h : ∀ᶠ j in atTop, f j = F (coordY p c z j) (coordE p c z j)) : VOn p c z δ y f (F y δ) := by
  obtain ⟨e, he⟩ := hF
  exact ⟨e, h.mono fun j hj => hj.trans (he _ _).symm, he _ _⟩

theorem VOn.sgn {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (h : VOn p c z δ y f v) : VOn p c z δ y (fun j => τ * f j) (τ * v) := by
  rcases hτ with rfl | rfl
  · simpa using h
  · simpa using h.neg
end calculus

/-- What is used of one typical sample of a stable chart. -/
structure Ctx (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) : Prop where
  env : Env p z.1 c.key.requests z.2
  real : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2
  walk : Walks p c z
  birth : Births p c z
  point : NormalOn p c z δ y

/-- A reading at the caller n, with a value of size at most B. -/
def Gd (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (n : S12.Address) (B : ℤ) (f : ℕ → ℤ) : Prop :=
  KK p z.1 c.key.requests z.2 n f ∧ ∃ v, |v| ≤ B ∧ VOn p c z δ y f v

theorem lens_side (x : PalmSample) (n : S12.Address) (l : ℕ) :
    lens (mosaicState x n l) = ((sideLen x n l .left : ℤ), (sideLen x n l .right : ℤ)) := by
  unfold lens sideLen
  cases mosaicState x n l <;> rfl

/-- The entry for a side. -/
def sd (s : F14.Side) (v : ℤ × ℤ) : ℤ := match s with
  | .left => v.1
  | .right => v.2

theorem sd_lens (x : PalmSample) (n : S12.Address) (l : ℕ) (s : F14.Side) : sd s (lens (mosaicState x n l)) = sideLen x n l s := by
  rw [lens_side]; cases s <;> rfl

section values
variable (H : Ctx p c z δ y) {n : S12.Address} {i : ℕ} {r : MosaicRequest}
include H

theorem before_at (hi : (reqs c)[i]? = some r) (hj : r.isJump = true) (s : F14.Side) : ∀ᶠ j in atTop,
    (sideLen (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.beforeJump i) j) s : ℤ) =
      sd s (before c i (p.finite j z.1) (p.scale j) z.2) := by
  filter_upwards [jump_facts H.env hi rfl hj] with j ⟨d, w, e, h1, h2, h3, h4, h5, h6, h7⟩
  have : before c i (p.finite j z.1) (p.scale j) z.2 = lens (some w) := by
    unfold before
    rw [P1179.pieces_get hi]
    exact congrArg lens h5
  rw [this, ← h4.1, sd_lens]

theorem after_at (hi : (reqs c)[i]? = some r) (hj : r.isJump = true) (s : F14.Side) : ∀ᶠ j in atTop,
    (sideLen (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.afterJump i) j) s : ℤ) =
      sd s (after c i (p.finite j z.1) (p.scale j) z.2) := by
  filter_upwards [jump_facts H.env hi rfl hj, H.env.set.legal.at hi] with j ⟨d, w, e, h1, h2, h3, h4, h5, h6, h7⟩ hv
  obtain ⟨-, -, -, -, -, h8⟩ := step_data h1 h4.2
  have h9 : (readMosaicPiece (p.finite j z.1) (p.scale j) (reqs c) z.2 i r).after = some e.after := by
    revert hv h6
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
    all_goals
      unfold pc
      simp only [readMosaicPiece]
      split
      · intro h6; cases h6
      · intro h6 _
        simp only [List.cons.injEq, and_true] at h6
        rw [h6]
  have : after c i (p.finite j z.1) (p.scale j) z.2 = lens (some e.after) := by
    unfold after
    rw [P1179.pieces_get hi]
    exact congrArg lens h9
  rw [this, stp, after_eq h3, ← h8, sd_lens]

theorem before_val (hi : (reqs c)[i]? = some r) (hj : r.isJump = true) (s : F14.Side) :
    VOn p c z δ y (fun j => sideLen (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.beforeJump i) j) s)
      (if s = .left then 1 else 0) := by
  obtain ⟨h1, h2⟩ := H.point.jump i r hi hj
  cases s with
  | left => exact VOn.congr h1 ((before_at H hi hj .left).mono fun j hj => hj.symm)
  | right => exact VOn.congr h2 ((before_at H hi hj .right).mono fun j hj => hj.symm)

omit H [MeasurableSpace Ω] in
theorem jump_explores (hj : r.isJump = true) : explores r = true := by cases r <;> first | rfl | cases hj

theorem after_val (hi : (reqs c)[i]? = some r) (hj : r.isJump = true) (s : F14.Side) : ∃ v : ℤ, |v| ≤ 10 ∧
    VOn p c z δ y (fun j => sideLen (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.afterJump i) j) s) v := by
  obtain ⟨l, l', u, u', ⟨-, -, b1, b2⟩, -, -, h1, h2⟩ := H.point.state i r hi (jump_explores hj)
  cases s with
  | left => exact ⟨u, b1, VOn.congr h1 ((after_at H hi hj .left).mono fun j hj => hj.symm)⟩
  | right => exact ⟨u', b2, VOn.congr h2 ((after_at H hi hj .right).mono fun j hj => hj.symm)⟩

/-- The lengths at both ends of a sweep. -/
theorem sweep_val {t u : MosaicTime} (hi : (reqs c)[i]? = some (.sweep n t u)) (s : F14.Side) :
    (∃ v : ℤ, |v| ≤ 10 ∧ VOn p c z δ y (fun j => sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) s) v) ∧
    ∃ v : ℤ, |v| ≤ 10 ∧ VOn p c z δ y (fun j => sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n u j) s) v := by
  obtain ⟨l, l', u1, u', ⟨a1, a2, b1, b2⟩, h3, h4, h1, h2⟩ := H.point.state i _ hi rfl
  have e1 : ∀ j, before c i (p.finite j z.1) (p.scale j) z.2 = lens (mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j)) := by
    intro j; unfold before; rw [P1179.pieces_get hi]; rfl
  have e2 : ∀ j, after c i (p.finite j z.1) (p.scale j) z.2 = lens (mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n u j)) := by
    intro j; unfold after; rw [P1179.pieces_get hi]; rfl
  cases s with
  | left => exact ⟨⟨l, a1, VOn.congr h3 (.of_forall fun j => by simp only [obsAt]; rw [e1, lens_side])⟩,
      ⟨u1, b1, VOn.congr h1 (.of_forall fun j => by simp only [obsAt]; rw [e2, lens_side])⟩⟩
  | right => exact ⟨⟨l', a2, VOn.congr h4 (.of_forall fun j => by simp only [obsAt]; rw [e1, lens_side])⟩,
      ⟨u', b2, VOn.congr h2 (.of_forall fun j => by simp only [obsAt]; rw [e2, lens_side])⟩⟩

/-- The lengths at a terminal. -/
theorem terminal_val {t : MosaicTime} (hi : (reqs c)[i]? = some (.terminal n t)) (ht : t ≠ .start) (s : F14.Side) :
    ∃ v : ℤ, |v| ≤ 10 ∧ VOn p c z δ y (fun j => sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) s) v := by
  obtain ⟨l, l', u1, u', ⟨a1, a2, b1, b2⟩, h3, h4, h1, h2⟩ := H.point.state i _ hi (by cases t <;> first | rfl | exact (ht rfl).elim)
  have e1 : ∀ j, before c i (p.finite j z.1) (p.scale j) z.2 = lens (mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j)) := by
    intro j; unfold before; rw [P1179.pieces_get hi]; rfl
  cases s with
  | left => exact ⟨l, a1, VOn.congr h3 (.of_forall fun j => by simp only [obsAt]; rw [e1, lens_side])⟩
  | right => exact ⟨l', a2, VOn.congr h4 (.of_forall fun j => by simp only [obsAt]; rw [e1, lens_side])⟩

/-- The lengths at the start of a caller on which a piece works. -/
theorem birth_val (hn : Active c n) : VOn p c z δ y (fun j => sideLen (p.finite j z.1) n 0 .left) 0 ∧
    ∃ v : ℤ, (v = 0 ∨ v = 1) ∧ VOn p c z δ y (fun j => sideLen (p.finite j z.1) n 0 .right) v := by
  obtain ⟨h1, v, hv, h2⟩ := H.point.birth n hn
  exact ⟨VOn.congr h1 (.of_forall fun j => by simp only [obsAt, P881.birth]; rw [lens_side]),
    v, hv, VOn.congr h2 (.of_forall fun j => by simp only [obsAt, P881.birth]; rw [lens_side])⟩

theorem rim_val (hn : Active c n) (hh : Here p z.1 n) : ∃ v : ℤ, (v = 2 ∨ v = 3) ∧ VOn p c z δ y (fun j => rimLen (p.finite j z.1) n) v := by
  obtain ⟨h1, v, hv, h2⟩ := birth_val H hn
  refine ⟨0 + v + 2, by omega, ((h1.add h2).add (.const 2)).congr ?_⟩
  exact (rim_ev H.env.set.ready hh).mono fun j hj => hj.1.symm

/-- A designated bridge cuts off two slots. -/
theorem bridge_val (hi : (reqs c)[i]? = some r) (hj : r.isJump = true) {k : ℕ → ℕ}
    (hk : ∀ᶠ j in atTop, ∃ w e s, jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address i w e ∧ e.step = .bridge s (k j)) :
    VOn p c z δ y (fun j => k j) 2 := by
  obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
    by_cases hr : isRing r = true
    · exfalso
      obtain ⟨j, ⟨w, e, s, h1, h2⟩, hv⟩ := (hk.and (H.env.set.legal.at hi)).exists
      obtain ⟨w', e', s', runs, h3, -, h4, -⟩ := P1648.face_read hi hr hv
      cases h1.2.symm.trans h3.2
      rw [h2] at h4; cases h4
    · cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
  have hm : S12.CoordinateKey.bridge i ∈ c.key.schema.first := key_mem hi (List.mem_singleton_self _) (by simp)
  have hl := List.idxOf_lt_length_iff.mpr hm
  have he : c.key.schema.first[(⟨_, hl⟩ : Fin c.key.schema.first.length)] = .bridge i := List.getElem_idxOf hl
  refine ⟨.first ⟨_, hl⟩, ?_, H.point.bridge _ _ he⟩
  filter_upwards [hk, jump_facts H.env hi rfl hj] with j ⟨w, e, s, h1, h2⟩ ⟨d, w', e', h3, h4, h5, h6, h7, h8, h9⟩
  cases h1.2.symm.trans h6.2
  change _ = coordY p c z j ⟨_, hl⟩
  simp only [coordY, chartCoordinates, he, mosaicFirstValue]
  rw [P1179.pieces_get hi]
  simp only [pc] at h8
  simp only [Option.bind_some, h8, List.head?_cons, Option.map_some, h2]
end values

end CriticalFK.P1345
