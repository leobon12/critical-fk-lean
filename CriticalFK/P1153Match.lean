import CriticalFK.P1153Jump
import CriticalFK.P661Caller
import CriticalFK.P873Leaf
import CriticalFK.I01DefsRetention

/-! P1153: steps of one caller against the jumps of the limit path. `Matched` is all that is
used of J1 convergence later. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01

/-- The step is an exposed face. -/
def isFace : F14.Step → Bool
  | .bridge _ _ => false
  | .face _ _ => true

/-- `R i τ`: the step number `i` is the image of the time `τ` of the limit path. -/
structure Matched (x : PalmSample) (a : S12.Address) (P : ℝ) (g : ℝ≥0 → ℝ) (K : ℝ≥0) (ε : ℝ)
    (R : ℕ → ℝ≥0 → Prop) : Prop where
  mono : ∀ {i τ i' τ'}, R i τ → R i' τ' → (i < i' ↔ τ < τ')
  dom : ∀ {i τ}, R i τ → i < (requestTrace x a).length ∧ τ ≤ K
  near : ∀ {i τ}, R i τ → |(i : ℝ) / F05.peelingTime P - τ| ≤ ε
  size : ∀ {i τ e}, R i τ → (requestTrace x a)[i]? = some e →
    abs ((stepSize e.step : ℝ) / P - |g τ|) ≤ ε
  kind : ∀ {i τ e}, R i τ → (requestTrace x a)[i]? = some e → ε < |g τ| →
    isFace e.step = decide (0 < g τ)
  all : ∀ i < (requestTrace x a).length, ∃ τ, R i τ
  find : ∀ τ ≤ K, ε < |g τ| → ∃ i, R i τ

theorem Matched.right {x a P g K ε R} (M : Matched x a P g K ε R) {i i' τ} (h : R i τ)
    (h' : R i' τ) : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact lt_irrefl _ ((M.mono h h').mp h1)
  · exact lt_irrefl _ ((M.mono h' h).mp h1)

theorem Matched.left {x a P g K ε R} (M : Matched x a P g K ε R) {i τ τ'} (h : R i τ)
    (h' : R i τ') : τ = τ' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact lt_irrefl _ ((M.mono h h').mpr h1)
  · exact lt_irrefl _ ((M.mono h' h).mpr h1)

theorem run_succ : ∀ (w : List F14.Step) (b : SideLengths) (i : ℕ) (e : F14.Step),
    w[i]? = some e → runLengths b (w.take (i + 1)) =
      (runLengths b (w.take i)).bind fun c => lengthStep c e
  | [], b, i, e, h => by simp at h
  | s :: w, b, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [zero_add, List.take_succ_cons, List.take_zero, runLengths, Option.bind_some]
    cases lengthStep b s <;> rfl
  | s :: w, b, i + 1, e, h => by
    rw [List.take_succ_cons, List.take_succ_cons, runLengths, runLengths, Option.bind_assoc]
    exact Option.bind_congr fun c _ => run_succ w c i e (by simpa using h)

/-- Change of the total length. -/
def change : F14.Step → ℝ
  | .bridge _ j => -(j + 2)
  | .face _ runs => runs.length - 2

/-- A step changes the total length by its size, up to 2. -/
theorem step_total {b c : SideLengths} {e : F14.Step} (h : lengthStep b e = some c) :
    ((c.left : ℝ) + c.right) - (b.left + b.right) = change e := by
  cases e with
  | bridge s j =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> simp only [SideLengths.get, SideLengths.set, change] at h1 ⊢
    · have : b.left - j - 2 + j + 2 = b.left := by omega
      have : ((b.left - j - 2 : ℕ) : ℝ) + j + 2 = b.left := by exact_mod_cast this
      linarith
    · have : b.right - j - 2 + j + 2 = b.right := by omega
      have : ((b.right - j - 2 : ℕ) : ℝ) + j + 2 = b.right := by exact_mod_cast this
      linarith
  | face s runs =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> simp only [SideLengths.get, SideLengths.set, change] at h1 ⊢
    · have : b.left + runs.length - 2 + 2 = b.left + runs.length := by omega
      have : ((b.left + runs.length - 2 : ℕ) : ℝ) + 2 = b.left + runs.length := by exact_mod_cast this
      linarith
    · have : b.right + runs.length - 2 + 2 = b.right + runs.length := by omega
      have : ((b.right + runs.length - 2 : ℕ) : ℝ) + 2 = b.right + runs.length := by
        exact_mod_cast this
      linarith

variable {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))

theorem sides_step {i : ℕ} {e} (he : (callerTrace x c)[i]? = some e) :
    lengthStep (P661.callerSides x c i) e.step = some (P661.callerSides x c (i + 1)) := by
  have h := run_succ (S48.callerSteps x c) (S48.callerSplit x c) i e.step
    (by simp [S48.callerSteps, he])
  rw [P661.callerSides_run, P661.callerSides_run] at h
  exact h.symm

theorem sides_end {i : ℕ} (hi : (callerTrace x c).length ≤ i) :
    P661.callerSides x c (i + 1) = P661.callerSides x c i := by
  simp only [P661.callerSides, List.length_cons, List.length_map, Nat.add_sub_cancel]
  rw [min_eq_right hi, min_eq_right (by omega)]

/-- Size and kind of a step from the jump `d` of the total length. -/
theorem step_size {P δ d : ℝ} (hP : 0 < P) {i : ℕ} {e} (he : (callerTrace x c)[i]? = some e)
    (hr : ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < δ * P)
    (hδ : 0 < δ) (hd : d = sum P (P661.callerSides x c) (i + 1) - sum P (P661.callerSides x c) i) :
    abs ((stepSize e.step : ℝ) / P - |d|) ≤ δ + 4 / P ∧ (isFace e.step = true → -(2 / P) ≤ d) ∧
      (isFace e.step = false → d ≤ 0) := by
  have h := step_total (sides_step x c he)
  have hd' : d * P = (((P661.callerSides x c (i + 1)).left : ℝ) + (P661.callerSides x c (i + 1)).right) -
      ((P661.callerSides x c i).left + (P661.callerSides x c i).right) := by
    rw [hd]; unfold sum; field_simp
  have hc : ∀ B : ℝ, abs ((stepSize e.step : ℝ) - |d * P|) ≤ B →
      abs ((stepSize e.step : ℝ) / P - |d|) ≤ B / P := fun B hB => by
    have : (stepSize e.step : ℝ) / P - |d| = ((stepSize e.step : ℝ) - |d * P|) / P := by
      rw [abs_mul, abs_of_pos hP]; field_simp
    rw [this, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right hB hP.le
  have hsum : δ + 4 / P = (δ * P + 4) / P := by field_simp
  rw [hsum]
  cases hs : e.step with
  | bridge s j =>
    rw [hs] at h hc
    rw [← hd', change] at h
    refine ⟨hc _ ?_, by simp [isFace], fun _ => ?_⟩
    · have h0 : (0 : ℝ) ≤ (j : ℝ) + 2 := by positivity
      have h1 := mul_pos hδ hP
      rw [h, abs_neg, abs_of_nonneg h0]
      simp only [stepSize]
      rw [show (j : ℝ) - ((j : ℝ) + 2) = -2 by ring, abs_neg, abs_two]
      linarith
    · by_contra hn
      have := mul_pos (not_le.mp hn) hP
      have h0 : (0 : ℝ) ≤ j := by positivity
      linarith
  | face s runs =>
    have hr' := hr s runs hs
    rw [hs] at h hc
    rw [← hd', change] at h
    refine ⟨hc _ ?_, fun _ => ?_, by simp [isFace]⟩
    · rw [h]
      simp only [stepSize, Nat.cast_max]
      have h0 : (0 : ℝ) ≤ runs.length := by positivity
      have h1 := abs_lt.mp hr'
      have h2 : |max (runs.length : ℝ) runs.sum - runs.length| ≤ δ * P := by
        rw [abs_le]
        constructor
        · linarith [le_max_left (runs.length : ℝ) runs.sum]
        · linarith [max_le (show (runs.length : ℝ) ≤ runs.length + δ * P by linarith)
            (show (runs.sum : ℝ) ≤ runs.length + δ * P by linarith)]
      have h3 : abs ((runs.length : ℝ) - |(runs.length : ℝ) - 2|) ≤ 4 := by
        rw [abs_le]
        constructor <;> cases abs_cases ((runs.length : ℝ) - 2) <;> linarith
      calc _ = |(max (runs.length : ℝ) runs.sum - runs.length) +
          ((runs.length : ℝ) - |(runs.length : ℝ) - 2|)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    · rw [show d = ((runs.length : ℝ) - 2) / P by rw [← h]; field_simp, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [show (0:ℝ) ≤ runs.length by positivity]) hP.le

/-- One size: J1 closeness gives a matching. -/
theorem matched_one {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c)
    {P : ℝ} (hP : 1 < P) {w : S12.SidePath} {l : ℝ≥0 ≃o ℝ≥0} {K : ℝ≥0} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 5 * δ + 4 / P < ε)
    (h1 : ∀ t, |(l t : ℝ) - t| ≤ δ) (hlen : 1 / F05.peelingTime P ≤ δ)
    (h2 : ∀ t ≤ K, dist (callerPath x.2.1 c P (l t)) (w t) ≤ δ)
    (hK : ((requestTrace x a).length : ℝ) / F05.peelingTime P + δ ≤ K)
    (hr : ∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs →
      |(runs.length : ℝ) - runs.sum| < δ * P) :
    ∃ R, Matched x a P (G w) K ε R := by
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  have htr : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  have h4P : 0 < 4 / P := by positivity
  have hgap : ∀ {τ}, τ ≤ K → |G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ) - G w τ| ≤ 4 * δ :=
    fun hτ => jump_near hδ.le h2 hτ
  have hpos : ∀ {τ : ℝ≥0} {i : ℕ}, (l τ : ℝ) = (i + 1) / F05.peelingTime P → 0 < l τ := by
    intro τ i h
    have : (0 : ℝ) < l τ := by rw [h]; positivity
    exact_mod_cast this
  -- the jump of the finite path at a matched time
  have hjump : ∀ {τ : ℝ≥0} {i : ℕ}, (l τ : ℝ) = (i + 1) / F05.peelingTime P →
      G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ) =
        sum P (P661.callerSides x.2.1 c) (i + 1) - sum P (P661.callerSides x.2.1 c) i := by
    intro τ i h
    rcases sides_jump hP (P661.callerSides x.2.1 c) (hpos h) with ⟨i', h', hG⟩ | ⟨hno, -⟩
    · rw [h, div_left_inj' hT.ne', add_left_inj] at h'
      have : i = i' := by exact_mod_cast h'
      rw [hG, this]
    · exact absurd h (hno i)
  have hstep := fun {τ : ℝ≥0} {i : ℕ} {e} (h : (l τ : ℝ) = (i + 1) / F05.peelingTime P)
      (he : (requestTrace x a)[i]? = some e) =>
    step_size x.2.1 c hP0 (htr ▸ he) (hr e (List.mem_of_getElem? he)) hδ (hjump h)
  refine ⟨fun i τ => i < (requestTrace x a).length ∧ τ ≤ K ∧
    (l τ : ℝ) = (i + 1) / F05.peelingTime P, ?_⟩
  constructor
  · rintro i τ i' τ' ⟨-, -, h⟩ ⟨-, -, h'⟩
    rw [← l.lt_iff_lt, ← NNReal.coe_lt_coe, h, h', div_lt_div_iff_of_pos_right hT,
      add_lt_add_iff_right, Nat.cast_lt]
  · rintro i τ ⟨h, h', -⟩
    exact ⟨h, h'⟩
  · rintro i τ ⟨-, -, h⟩
    have e1 : (i : ℝ) / F05.peelingTime P - τ = (l τ - τ) - 1 / F05.peelingTime P := by rw [h]; ring
    have e2 : (0:ℝ) < 1 / F05.peelingTime P := by positivity
    have := abs_le.mp (h1 τ)
    rw [e1, abs_le]
    constructor <;> linarith
  · rintro i τ e ⟨-, hτ, h⟩ he
    have h3 := (hstep h he).1
    have h4 := (abs_abs_sub_abs_le _ _).trans (hgap hτ)
    calc _ ≤ _ := abs_sub_le _ |G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ)| _
      _ ≤ ε := by linarith
  · rintro i τ e ⟨-, hτ, h⟩ he hbig
    obtain ⟨-, h3, h4⟩ := hstep h he
    have h5 := abs_le.mp (hgap hτ)
    have h6 : 2 / P ≤ 4 / P := div_le_div_of_nonneg_right (by norm_num) hP0.le
    cases hf : isFace e.step with
    | true =>
      have := h3 hf
      symm; rw [decide_eq_true_eq]
      by_contra hn
      rw [abs_of_nonpos (not_lt.mp hn)] at hbig
      linarith
    | false =>
      have := h4 hf
      symm; rw [decide_eq_false_iff_not]
      intro hn
      rw [abs_of_pos hn] at hbig
      linarith
  · intro i hi
    let θ : ℝ≥0 := ⟨(i + 1) / F05.peelingTime P, by positivity⟩
    refine ⟨l.symm θ, hi, ?_, by rw [l.apply_symm_apply]; rfl⟩
    have h3 := abs_le.mp (h1 (l.symm θ))
    rw [l.apply_symm_apply] at h3
    have h4 : (θ : ℝ) ≤ (requestTrace x a).length / F05.peelingTime P :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi) hT.le
    have : ((l.symm θ : ℝ≥0) : ℝ) ≤ K := by linarith
    exact_mod_cast this
  · intro τ hτ hbig
    have hne : τ ≠ 0 := by
      rintro rfl
      rw [G_zero, abs_zero] at hbig
      linarith
    have hl : 0 < l τ := by
      have : l 0 < l τ := l.strictMono (pos_iff_ne_zero.mpr hne)
      exact zero_le.trans_lt this
    have h5 := abs_le.mp (hgap hτ)
    have hne' : G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ) ≠ 0 := by
      intro h0
      have := hgap hτ
      rw [h0, zero_sub, abs_neg] at this
      linarith
    rcases sides_jump hP (P661.callerSides x.2.1 c) hl with ⟨i, h, hG⟩ | ⟨-, hG⟩
    · refine ⟨i, ?_, hτ, h⟩
      by_contra hn
      refine hne' ?_
      rw [hG, sum, sum, sides_end x.2.1 c (htr ▸ not_lt.mp hn), sub_self]
    · exact absurd hG hne'

end CriticalFK.P1153
