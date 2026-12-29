import CriticalFK.P659Intensity
import CriticalFK.P659ReadCode

/-! Replacing the loop-start average by counting the original marked flags. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open I01 S03 ST1

def startWeight (P : ℝ) (n k l : ℕ) : ℝ≥0∞ :=
  if 0 < k ∧ centralWindow k l then
    ENNReal.ofReal (perimeterDensity P k * normalizedZ n / (4*n*f k*f l)) else 0

theorem cutBias_eq (P : ℝ) (n : ℕ) (c : P191.CutCode) :
    cutBias P n c = startWeight P n c.1.1 c.1.2 * (c.1.1+c.1.2 : ℕ) := by
  simp only [cutBias,startWeight]
  split_ifs <;> simp

theorem palmWeight_eq (P : ℝ) (x : PalmSample) :
    palmWeight P x = if x.2.2.2 = false then
      startWeight P (x.1+1) (palmBlue x) (palmRed x) else 0 := by
  simp only [palmWeight,startWeight]
  split_ifs <;> simp_all

theorem cutDirac_bias_atom {n : ℕ+} (P : ℝ) (j : ℕ) (M : ST1.F n)
    (L : Interface (representative M).1.val (representative M).2) (t : Flag n)
    (c : P191.CutCode) :
    cutBias P j c * P191.cutDirac M L t {c} =
      (startWeight P j (bluePerimeter (representative M) L)
        (redPerimeter (representative M) L) *
        (bluePerimeter (representative M) L + redPerimeter (representative M) L : ℕ)) *
          P191.cutDirac M L t {c} := by
  unfold P191.cutDirac
  split_ifs with ht
  · unfold P191.cutPoint
    split
    · rename_i q hq
      by_cases hc : c = ⟨(bluePerimeter (representative M) L,
          redPerimeter (representative M) L),q⟩
      · subst c
        rw [cutBias_eq]
      · have he : (⟨(bluePerimeter (representative M) L,
            redPerimeter (representative M) L),q⟩ : P191.CutCode) ∉ ({c} : Set P191.CutCode) := by
          simpa [eq_comm] using hc
        simp [Measure.dirac_apply,he]
    · simp
  · simp

theorem cutLaw_bias_atom {n : ℕ+} (P : ℝ) (j : ℕ) (M : ST1.F n)
    (L : Interface (representative M).1.val (representative M).2)
    (c : P191.CutCode) :
    cutBias P j c * P191.cutLaw M L {c} =
      startWeight P j (bluePerimeter (representative M) L)
        (redPerimeter (representative M) L) * ∑ t : Flag n, P191.cutDirac M L t {c} := by
  let p := bluePerimeter (representative M) L + redPerimeter (representative M) L
  have hp : 0 < p := P70.interface_perimeter_positive (representative M) L
  rw [P191.cutLaw,Measure.smul_apply,smul_eq_mul,mul_left_comm,
    Measure.finsetSum_apply,Finset.mul_sum]
  simp_rw [cutDirac_bias_atom]
  rw [← Finset.mul_sum,← mul_assoc]
  have hc : ENNReal.ofReal (1 / (p : ℝ)) * (p : ℝ≥0∞) = 1 := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hp),ENNReal.ofReal_one,
      ENNReal.ofReal_natCast,one_div]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') (by simp)
  calc
    _ = (ENNReal.ofReal (1 / (p : ℝ)) * (p : ℝ≥0∞)) *
        startWeight P j (bluePerimeter (representative M) L)
          (redPerimeter (representative M) L) * ∑ t : Flag n, P191.cutDirac M L t {c} := by
      dsimp [p]
      ac_rfl
    _ = _ := by rw [hc,one_mul]

theorem weighted_start_dirac (hr : S03.U3_ring) (P : ℝ) (x : PalmSample)
    (c : P191.CutCode) :
    palmWeight P x * Measure.dirac (readCode x) {c} =
      startWeight P (x.1+1) (palmBlue x) (palmRed x) *
        P191.cutDirac x.2.1.1.1 (markedLoop x).loop x.2.2 {c} := by
  by_cases hb : x.2.2.2 = false
  · rw [palmWeight_eq,if_pos hb,cutDirac_readCode hr x hb]
  · rw [palmWeight_eq,if_neg hb]
    simp [P191.cutDirac,hb]

/-- This is the exact factor `k+l` supplied by counting starts. -/
theorem sum_weighted_starts (hr : S03.U3_ring) (P : ℝ) (k : ℕ)
    (y : ST1.Sample (ST4.size k)) (u : Seeds) (c : P191.CutCode) :
    (∑ t : Flag (ST4.size k), palmWeight P ⟨k,(y,u),t⟩ *
      Measure.dirac (readCode ⟨k,(y,u),t⟩) {c}) =
        cutBias P (k+1) c * ∑ L : Interface (representative y.1).1.val
          (representative y.1).2, P191.cutLaw y.1 L {c} := by
  simp_rw [weighted_start_dirac hr]
  rw [Finset.mul_sum]
  simp_rw [cutLaw_bias_atom,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  symm
  apply Finset.sum_eq_single
      ((interfaceGraph (representative y.1).1.val (representative y.1).2).connectedComponentMk t)
  · intro L _ hL
    simp [P191.cutDirac,show (interfaceGraph (representative y.1).1.val
      (representative y.1).2).connectedComponentMk t ≠ L from Ne.symm hL]
  · simp

end CriticalFK.P659

#print axioms CriticalFK.P659.sum_weighted_starts
