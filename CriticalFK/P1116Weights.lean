import CriticalFK.P562Plan

/-! P1116: positivity of the weights of one step, one word and one ring slice. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1116
open I01

theorem disk_facts (p : ℕ) :
    0 < S03.diskPartition p S03.X ∧ S03.diskPartition p S03.X ≠ ⊤ ∧ 0 < S03.f p :=
  P75.critical_finite_positive_of_recursion P73.E3_3_of p

theorem count_pos (scale : ℝ) {n : ℕ} (hn : 0 < n) : 0 < S13.positiveCountMass scale n := by
  simp [S13.positiveCountMass, hn.ne', Real.exp_pos]

/-- Every tagged disk has positive mass at its own degree. -/
theorem terminal_pos (D : S13.TaggedDisk) : 0 < S13.terminalAtomMass (some D.1) D := by
  have hX : 0 < S03.X := by unfold S03.X; positivity
  simp only [S13.terminalAtomMass, ite_true]
  apply ENNReal.div_pos _ (disk_facts D.1).2.1
  unfold S03.diskWeight
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hX).ne')

theorem chunk_pos (n : ℕ) (runs : List ℕ) (h : runs.length = n) :
    0 < S13.chunkMass n runs := by
  rw [S13.chunkMass, ite_eq_left h, pos_iff_ne_zero]
  apply List.prod_ne_zero
  intro h0
  obtain ⟨k, _, hk⟩ := List.mem_map.mp h0
  simp [S13.geometricRunMass, S03.geometricMass] at hk

/-- What the weights need to know of a step and its disk. -/
def Good (z : StepDecoration) : Prop :=
  z.1.child = z.2.1 ∧ ∀ s runs, z.1 = .face s runs → 0 < runs.length

theorem marked_pos {s : F14.Step} (h : ∀ t runs, s = .face t runs → 0 < runs.length) :
    0 < S08.markedWeight s := by
  have hc : 0 < S03.cStar := P75.cStar_pos
  cases s with
  | bridge t j =>
    have := (disk_facts j).2.2
    simp only [S08.markedWeight]; positivity
  | face t runs =>
    have := (disk_facts runs.sum).2.2
    simp only [S08.markedWeight, ite_eq_left (h t runs rfl)]; positivity

theorem move_pos {s : F14.Step} (h : ∀ t runs, s = .face t runs → 0 < runs.length) :
    0 < ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (S08.forgetStep s)) := by
  rw [← P529.marked_fiber_mass]
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (marked_pos h)) ?_
  refine le_trans ?_ (ENNReal.le_tsum s)
  simp

theorem decoration_pos {z : StepDecoration} (h : Good z) :
    0 < stepDecorationMass (S08.forgetStep z.1) z := by
  rw [stepDecorationMass, ite_eq_left rfl, h.1]
  exact ENNReal.mul_pos (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (marked_pos h.2)).ne'
    ENNReal.ofReal_ne_top).ne' (terminal_pos z.2).ne'

/-- Every event of the finite exploration is good. -/
theorem event_good {k : ℕ} {x : FiniteSample k} {z a} (h : IsPeelEvent x z a) :
    Good (a.step, a.child.filling) := by
  obtain ⟨_, _, _, _, h⟩ := h
  rcases hs : a.step with ⟨s, j⟩ | ⟨s, runs⟩ <;>
    rcases hi : a.instruction with ⟨s', j', q⟩ | ⟨s', d, r, c⟩ <;>
    simp only [hs, hi] at h
  · exact ⟨h.2.2.1, by simp⟩
  · obtain ⟨_, _, hf, _⟩ := h
    refine ⟨hf.2.1, fun t runs' e => ?_⟩
    cases e
    exact hf.1

theorem peelTrace_good {k : ℕ} (x : FiniteSample k) (fuel : ℕ) :
    ∀ z, ∀ a ∈ peelTrace x fuel z, Good (a.step, a.child.filling) := by
  induction fuel with
  | zero => simp [peelTrace]
  | succ n ih =>
    intro z a ha
    rw [peelTrace] at ha
    split at ha
    · simp at ha
    next b hb =>
      rcases List.mem_cons.mp ha with rfl | ha
      · unfold nextPeel at hb
        split at hb
        next h => cases hb; exact event_good h.choose_spec
        next => simp at hb
      · exact ih _ _ ha

theorem mosaicTrace_good (x : PalmSample) (a : S12.Address) :
    ∀ e ∈ mosaicTrace x a, Good (e.step, e.child.filling) := by
  intro e he
  unfold mosaicTrace at he
  cases hc : mosaicCaller x a with
  | none => simp [hc] at he
  | some c =>
    simp only [hc, Option.map_some, Option.getD_some, callerTrace] at he
    split at he
    · simp at he
    · exact peelTrace_good _ _ _ _ he

end CriticalFK.P1116
