import CriticalFK.P1893Parts
import CriticalFK.P1921Shape
import CriticalFK.P873Admissible

/-! P1983: what a piece reads. Its two ends are cuts of the clock of its caller (`beg`, `en`); a designated jump which exists gives
all fields of its piece. The statement `Order` with the repaired `Parallel`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1983
open I01 P873 P865
open P1302 (callers childStep readsTarget entered)
open P1751 (requests)
open P1752 (isCut)
open P965 (IsCut)
open P1893 (Draft Parallel)

/-- The missing clause of `P1893.Parallel`: a window may reach beyond 1; no ring mark of y lies there, and a mark at the end of its
ring stays there. -/
def Unit (c : FiniteChartCode) (m m' : MosaicMarks) : Prop :=
  ∀ r ∈ requests c, isCut r = true → ∀ t ∈ r.times, mosaicTime m' t ≤ 1 ∧ (mosaicTime m t = 1 → mosaicTime m' t = 1)

/-- `P1893.Order` with the missing clause. -/
def Order' : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P P' : ℝ, 1 < P → 1 < P' → ∀ m x m' y, Draft c P m x → Parallel c P m x P' m' y →
  Unit c m m' → P1300.SidesBalanced c P' y m' → y.2.2.2 = false → 0 < palmBlue y → S03.centralWindow (palmBlue y) (palmRed y) →
    P1920.Aimed c y → (∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) → Draft c P' m' y

/-- The cut at which a piece begins, and the cut at which it ends. -/
def beg (i : ℕ) : MosaicRequest → MosaicTime
  | .sweep _ t _ | .terminal _ t => t
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ => .beforeJump i
  | _ => .start
def en (i : ℕ) : MosaicRequest → MosaicTime
  | .sweep _ _ u => u
  | .terminal _ t => t
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ => .afterJump i
  | _ => .start

section
variable {w : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}

theorem index_kind {a ε f} {k l : ℕ} (h : (mosaicJumpIndices w a P ε f)[k]? = some l) :
    ∃ e, (mosaicTrace w a)[l]? = some e ∧ mosaicJump w a P ε f k = some (l, e) ∧
      (match e.step with | .bridge _ _ => f = false | .face _ _ => f = true) := by
  have h1 := List.mem_filter.1 (List.mem_of_getElem? h)
  have hl := List.mem_range.1 h1.1
  have he := List.getElem?_eq_getElem hl
  refine ⟨_, he, by simp only [mosaicJump, h, bind, Option.bind_some, he], ?_⟩
  have h4 := h1.2
  rw [he] at h4
  cases hs : ((mosaicTrace w a)[l]).step with
  | bridge s j => simp [hs] at h4; exact h4.1
  | face s j => simp [hs] at h4; exact h4.1

/-- The fields of the piece of a jump which exists. -/
theorem jump_of (hi : q[i]? = some r) (hr : r.isJump = true) {l : ℕ} (hd : designatedStep w P q m r.address i = some l) :
    ∃ e, (mosaicTrace w r.address)[l]? = some e ∧ (readMosaicPiece w P q m i r).first = l ∧ (readMosaicPiece w P q m i r).last = l + 1 ∧
      (readMosaicPiece w P q m i r).events = [e] ∧ (readMosaicPiece w P q m i r).before = mosaicState w r.address l ∧
      (readMosaicPiece w P q m i r).after = some e.after ∧
      ((∃ s j, e.step = .bridge s j) ∧ isRing r = false ∨ ∃ s runs, e.step = .face s runs ∧ isRing r = true ∧
        (∀ a ε, r = .face a ε → (readMosaicPiece w P q m i r).outerStart = 0 ∧ (readMosaicPiece w P q m i r).outerStop = runs.length) ∧
        ∀ a ε t u, r = .chunk a ε t u → (readMosaicPiece w P q m i r).outerStart = ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ ∧
          (readMosaicPiece w P q m i r).outerStop = ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ ∧
          (P1302.place (readMosaicPiece w P q m i r)).2 = runs.length) := by
  cases r with
  | bridge a ε =>
    simp only [designatedStep, hi, MosaicRequest.address, ite_true] at hd
    obtain ⟨e, h1, h2, h3⟩ := index_kind hd
    refine ⟨e, h1, ?_⟩
    simp only [readMosaicPiece, MosaicRequest.address, h2, true_and]
    left
    cases hs : e.step with
    | bridge s j => exact ⟨⟨s, j, rfl⟩, rfl⟩
    | face => rw [hs] at h3; cases h3
  | face a ε =>
    simp only [designatedStep, hi, MosaicRequest.address, ite_true] at hd
    obtain ⟨e, h1, h2, h3⟩ := index_kind hd
    refine ⟨e, h1, ?_⟩
    simp only [readMosaicPiece, MosaicRequest.address, h2, true_and]
    right
    cases hs : e.step with
    | face s j => exact ⟨s, j, rfl, rfl, fun _ _ _ => by simp, by simp⟩
    | bridge => rw [hs] at h3; cases h3
  | chunk a ε t u =>
    simp only [designatedStep, hi, MosaicRequest.address, ite_true] at hd
    obtain ⟨e, h1, h2, h3⟩ := index_kind hd
    refine ⟨e, h1, ?_⟩
    simp only [readMosaicPiece, MosaicRequest.address, h2, true_and]
    right
    cases hs : e.step with
    | face s j =>
      refine ⟨s, j, rfl, rfl, by simp, fun a' ε' t' u' h => ?_⟩
      cases h
      exact ⟨rfl, rfl, by simp [P1302.place, hs]⟩
    | bridge => rw [hs] at h3; cases h3
  | _ => cases hr

/-- The two ends of a piece. -/
theorem ends (hi : q[i]? = some r) (hd : r.isJump = true → (designatedStep w P q m r.address i).isSome) :
    (readMosaicPiece w P q m i r).first = requestStep w P q m r.address (beg i r) ∧
      (readMosaicPiece w P q m i r).last = requestStep w P q m r.address (en i r) := by
  by_cases hr : r.isJump = true
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hd hr)
    obtain ⟨e, -, h1, h2, -⟩ := jump_of hi hr hl
    rw [h1, h2]
    cases r <;> simp only [MosaicRequest.isJump, reduceCtorEq] at hr <;> simp [beg, en, requestStep, hl]
  · cases r <;> simp only [MosaicRequest.isJump, not_true, reduceCtorEq] at hr <;> exact ⟨rfl, rfl⟩

theorem cuts {h : ℕ} (hi : (mosaicRequests h)[i]? = some r) : IsCut h r.address (beg i r) ∧ IsCut h r.address (en i r) := by
  have hm := List.mem_of_getElem? hi
  cases r with
  | sweep a t u => exact ⟨.sweep_first hm, .sweep_last hm⟩
  | terminal a t => exact ⟨.stop hm, .stop hm⟩
  | fresh | central => exact ⟨.start, .start⟩
  | _ => exact ⟨.before hi rfl rfl, .after hi rfl rfl⟩

end
end CriticalFK.P1983
