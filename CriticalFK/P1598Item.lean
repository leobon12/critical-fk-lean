import CriticalFK.P1598Slice

/-! P1598: total weight of the possible items at one place of the code: a designated jump costs 1/(T P) and its
slices; an entered step costs a constant. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

def pt (D : S08.Filling) : ℝ≥0∞ := if D = ⟨0,S03.pointDisk⟩ then 1 else 0

/-- Weight of the disk of a step; for an entered step it is not repeated. -/
def deco (E : Prop) (z : Item) : ℝ≥0∞ := if E then pt z.2 else atom z

theorem deco_sum (E : Prop) (st : F14.Step) : ∑' D : S08.Filling, deco E (st, D) = 1 := by
  by_cases h : E
  · simp only [deco, h, ite_true, pt]; rw [tsum_ite_eq]
  · simp only [deco, h, ite_false]
    change ∑' D : S08.Filling, S13.terminalAtomMass (some st.child) D = 1
    exact P529.terminal_mass_sum st.child

/-- Sum over the fillings first. -/
theorem item_sum (F : F14.Step → ℝ≥0∞) (E : Prop) : ∑' z : Item, F z.1 * deco E z = ∑' st, F st := by
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun st => ?_
  change ∑' D : S08.Filling, F st * deco E (st, D) = F st
  rw [ENNReal.tsum_mul_left, deco_sum, mul_one]

theorem mark_face (sd : F14.Side) (r : List ℕ) :
    ENNReal.ofReal (S08.markedWeight (.face sd r)) ≤ ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f r.sum) * geo r := by
  have hc := P75.cStar_pos
  have hf := (f_pos r.sum).le
  unfold S08.markedWeight
  dsimp only
  split_ifs with h
  · rw [geo, geom_prod, show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · rw [ENNReal.ofReal_zero]; exact zero_le

theorem jump_child (G : Good c K P m x) {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) {e}
    (he : (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e) : P / K ≤ (e.step.child : ℝ) ∧ (e.step.child : ℝ) ≤ K * P := by
  obtain ⟨e', h1, h2, -⟩ := G.jump_data hi hj
  rw [he] at h2
  cases h2
  have h3 : e.step.child = e.child.filling.1 := (trace_step he ⟨0, S03.pointDisk⟩).2.2
  refine G.tube.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, pc_mem hi, ?_⟩)))
  unfold pieceSizes
  rw [pc_request, ite_eq_left hj, h1]
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨e, by simp, ?_⟩)
  rw [h3]
  exact List.mem_cons_self

end CriticalFK.P1598
