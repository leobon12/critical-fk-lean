import CriticalFK.P1402Main
import CriticalFK.P1302Cells
import CriticalFK.P1302Rings

/-! P1752: the places which the neutral marks of one chart prescribe. A use of a mark is a request
together with one of its two ends; its spot is the rounded position on its axis and the length of the
axis (`none` for a clock, whose length is `peelingTime P`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01

abbrev Spot := ℕ × Option ℕ

def spotLen (P : ℝ) (s : Spot) : ℝ := match s.2 with
  | none => F05.peelingTime P
  | some l => l

/-- One end of a request; `true` is the later one. -/
def timeAt : MosaicRequest → Bool → Option MosaicTime
  | .sweep _ t u, b | .chunk _ _ t u, b | .central t u, b => some (if b then u else t)
  | .terminal _ t, false => some t
  | _, _ => none

def spotAt {x : PalmSample} (p : MosaicPiece x) (b : Bool) : Spot :=
  match p.request with
  | .sweep _ _ _ => (if b then p.last else p.first, none)
  | .terminal _ _ => (p.first, none)
  | .chunk _ _ _ _ | .central _ _ => (if b then p.outerStop else p.outerStart, some (P1302.place p).2)
  | _ => (0, none)

theorem timeAt_mem {a : MosaicRequest} {b : Bool} {t : MosaicTime} (h : timeAt a b = some t) :
    t ∈ a.times := by
  cases a <;> cases b <;> simp_all [timeAt, MosaicRequest.times]

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m m' : MosaicMarks}

abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

/-- The piece of request number i. -/
abbrev pieceOf (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (a : MosaicRequest) :=
  readMosaicPiece x P (reqs c) m i a

theorem piece_valid (hx : c.Realized x P m) {i : ℕ} {a : MosaicRequest} (ha : (reqs c)[i]? = some a) :
    (pieceOf c x P m i a).Valid P (reqs c) m ∧ pieceOf c x P m i a ∈ finiteMosaicPieces x P c.key.requests m := by
  have h := List.mem_of_getElem? (P1302.piece_at (x := x) (P := P) (m := m) ha)
  exact ⟨hx.1.2.1 _ h, h⟩

theorem spotAt_chunk (i : ℕ) (a : S12.Address) (ε : ℚ) (t u : MosaicTime) (b : Bool) :
    spotAt (pieceOf c x P m i (.chunk a ε t u)) b =
      (if b then (pieceOf c x P m i (.chunk a ε t u)).outerStop else (pieceOf c x P m i (.chunk a ε t u)).outerStart,
        some (P1302.place (pieceOf c x P m i (.chunk a ε t u))).2) := by
  unfold spotAt
  rw [P562.readMosaicPiece_request]

/-- A valid slice of a ring has a jump, whose ring gives the length. -/
theorem chunk_jump (hx : c.Realized x P m) {i : ℕ} {a : S12.Address} {ε : ℚ} {t u : MosaicTime}
    (ha : (reqs c)[i]? = some (.chunk a ε t u)) :
    ∃ n e side runs, mosaicJump x a P ε true (m.2[i]?.getD 0) = some (n, e) ∧ e.step = .face side runs ∧
      (P1302.place (pieceOf c x P m i (.chunk a ε t u))).2 = runs.length ∧
      (pieceOf c x P m i (.chunk a ε t u)).first = n ∧
      (pieceOf c x P m i (.chunk a ε t u)).outerStart = ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ ∧
      (pieceOf c x P m i (.chunk a ε t u)).outerStop = ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ ∧
      (pieceOf c x P m i (.chunk a ε t u)).outerStop ≤ runs.length := by
  obtain ⟨hv, -⟩ := piece_valid hx ha
  rcases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨n, e⟩
  · have := hv.2.1
    simp [readMosaicPiece, MosaicRequest.address, hj] at this
  · have hv' := hv.2.2.2
    rw [P562.readMosaicPiece_request] at hv'
    obtain ⟨-, -, -, -, -, -, -, -, -, e', he', side, runs, hs, hle⟩ := hv'
    have hev : (pieceOf c x P m i (.chunk a ε t u)).events = [e] := by
      simp [readMosaicPiece, MosaicRequest.address, hj]
    rw [hev, List.mem_singleton] at he'
    subst he'
    refine ⟨n, e', side, runs, rfl, hs, ?_, ?_, ?_, ?_, hle⟩ <;>
      simp [P1302.place, readMosaicPiece, MosaicRequest.address, hj, hs]

/-- ONE USE of a mark: its spot is the rounded position. -/
theorem spot_floor (hx : c.Realized x P m) {i : ℕ} {a : MosaicRequest} (ha : (reqs c)[i]? = some a)
    {b : Bool} {lo hi : ℚ} {k : ℕ} (hb : timeAt a b = some (.mark lo hi k)) :
    (MosaicTime.mark lo hi k).Interior m ∧
    (spotAt (pieceOf c x P m i a) b).1 =
      ⌊spotLen P (spotAt (pieceOf c x P m i a) b) * mosaicTime m (.mark lo hi k)⌋₊ ∧
    ∀ l, (spotAt (pieceOf c x P m i a) b).2 = some l → 0 < l ∧
      (spotAt (pieceOf c x P m i a) b).1 ≤ l ∧ mosaicTime m (.mark lo hi k) ≤ 1 := by
  obtain ⟨hv, -⟩ := piece_valid hx ha
  have hv' := hv.2.2.2
  rw [P562.readMosaicPiece_request] at hv'
  cases a with
  | fresh | bridge | face => cases b <;> simp [timeAt] at hb
  | sweep a t u =>
    obtain ⟨h1, h2, -, -⟩ := hv'
    cases b
    · simp only [timeAt, Bool.false_eq_true, ite_false, Option.some.injEq] at hb; subst hb
      exact ⟨h1.1, rfl, fun l hl => by cases hl⟩
    · simp only [timeAt, ite_true, Option.some.injEq] at hb; subst hb
      exact ⟨h2.1, rfl, fun l hl => by cases hl⟩
  | terminal a t =>
    cases b
    · simp only [timeAt, Option.some.injEq] at hb; subst hb
      exact ⟨hv'.1.1, rfl, fun l hl => by cases hl⟩
    · simp [timeAt] at hb
  | central t u =>
    obtain ⟨h1, h2, -, -, -, h5, h6, h7⟩ := hv'
    have h8 : (pieceOf c x P m i (.central t u)).outerStop ≤ palmBlue x := h7
    have h9 : 0 < palmBlue x := by omega
    have hI : ∀ lo hi k, (MosaicTime.mark lo hi k).Interior m → mosaicTime m (.mark lo hi k) ≤
        max (mosaicTime m t) (mosaicTime m u) → True := fun _ _ _ _ _ => trivial
    cases b
    · simp only [timeAt, Bool.false_eq_true, ite_false, Option.some.injEq] at hb; subst hb
      refine ⟨h1, rfl, fun l hl => ?_⟩
      cases hl
      refine ⟨h9, (h6.trans_le h8).le, ?_⟩
      have h10 : (pieceOf c x P m i (.central (.mark lo hi k) u)).outerStart < palmBlue x := h6.trans_le h8
      have h11 := (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (h1.1.trans h1.2.2.1.le))).1 h10
      have h12 : (0:ℝ) < palmBlue x := by exact_mod_cast h9
      nlinarith
    · simp only [timeAt, ite_true, Option.some.injEq] at hb; subst hb
      refine ⟨h2, rfl, fun l hl => ?_⟩
      cases hl
      exact ⟨h9, h8, h5⟩
  | chunk a ε t u =>
    obtain ⟨n, e, side, runs, hj, hs, hl2, -, hst, hsp, hle⟩ := chunk_jump hx ha
    obtain ⟨-, h1, h2, -, -, -, h5, h6, -⟩ := hv'
    have h9 : 0 < runs.length := by omega
    cases b
    · simp only [timeAt, Bool.false_eq_true, ite_false, Option.some.injEq] at hb; subst hb
      have e : spotAt (pieceOf c x P m i (.chunk a ε (.mark lo hi k) u)) false =
          (⌊(runs.length : ℝ) * mosaicTime m (.mark lo hi k)⌋₊, some runs.length) := by
        rw [← hst, ← hl2, spotAt_chunk]; rfl
      rw [e]
      refine ⟨h1, rfl, fun l hl => ?_⟩
      cases hl
      rw [hst] at h6
      have h10 := h6.trans_le hle
      have h11 := (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (h1.1.trans h1.2.2.1.le))).1 h10
      have h12 : (0:ℝ) < runs.length := by exact_mod_cast h9
      exact ⟨h9, h10.le, by nlinarith⟩
    · simp only [timeAt, ite_true, Option.some.injEq] at hb; subst hb
      have e : spotAt (pieceOf c x P m i (.chunk a ε t (.mark lo hi k))) true =
          (⌊(runs.length : ℝ) * mosaicTime m (.mark lo hi k)⌋₊, some runs.length) := by
        rw [← hsp, ← hl2, spotAt_chunk]; rfl
      rw [e]
      refine ⟨h2, rfl, fun l hl => ?_⟩
      cases hl
      rw [hsp] at hle
      exact ⟨h9, hle, h5⟩

/-- Two uses of one mark have the same band and the same spot. -/
theorem spot_same (hx : c.Realized x P m) {i j : ℕ} {a a' : MosaicRequest} (ha : (reqs c)[i]? = some a)
    (ha' : (reqs c)[j]? = some a') {b b' : Bool} {lo hi lo' hi' : ℚ} {k : ℕ}
    (hb : timeAt a b = some (.mark lo hi k)) (hb' : timeAt a' b' = some (.mark lo' hi' k)) :
    lo = lo' ∧ hi = hi' ∧ spotAt (pieceOf c x P m i a) b = spotAt (pieceOf c x P m j a') b' := by
  obtain ⟨rfl, rfl, hax⟩ := hx.1.1.2.2 i j a a' ha ha' _ _ _ _ k (timeAt_mem hb) (timeAt_mem hb')
  refine ⟨rfl, rfl, ?_⟩
  have h1 := (spot_floor hx ha hb).2.1
  have h2 := (spot_floor hx ha' hb').2.1
  have key : (spotAt (pieceOf c x P m i a) b).2 = (spotAt (pieceOf c x P m j a') b').2 := by
    cases a with
    | fresh | bridge | face => cases b <;> simp [timeAt] at hb
    | sweep | terminal =>
      cases a' with
      | fresh | bridge | face => cases b' <;> simp [timeAt] at hb'
      | sweep | terminal => rfl
      | chunk | central => simp [markAxis] at hax
    | central =>
      cases a' with
      | fresh | bridge | face => cases b' <;> simp [timeAt] at hb'
      | sweep | terminal | chunk => simp [markAxis] at hax
      | central => rfl
    | chunk a₁ ε t u =>
      cases a' with
      | fresh | bridge | face => cases b' <;> simp [timeAt] at hb'
      | sweep | terminal | central => simp [markAxis] at hax
      | chunk a₂ ε' t' u' =>
        simp only [markAxis, Prod.mk.injEq, true_and] at hax
        obtain ⟨rfl, rfl, hr⟩ := hax
        obtain ⟨n, e, side, runs, hj, hs, hl, -⟩ := chunk_jump hx ha
        obtain ⟨n', e', side', runs', hj', hs', hl', -⟩ := chunk_jump hx ha'
        rw [hr, hj'] at hj
        cases hj
        rw [hs] at hs'
        cases hs'
        rw [spotAt_chunk, spotAt_chunk]
        exact congrArg some (hl.trans hl'.symm)
  refine Prod.ext ?_ key
  rw [h1, h2]
  unfold spotLen
  rw [key]

end CriticalFK.P1752
