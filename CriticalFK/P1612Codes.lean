import CriticalFK.P1612Twin
import CriticalFK.P659Chosen
import CriticalFK.P659Intensity
import CriticalFK.P84Fiber
import CriticalFK.P84Ring
import CriticalFK.P70

/-! P1612: every cut code is the code of a sample, and the weights of the codes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1612
open I01 S03

theorem hring : S03.U3_ring := P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of

theorem code_per {x : PalmSample} (hx : x.2.2.2 = false) : (P659.readCode x).1 = (palmBlue x,palmRed x) := by
  obtain ⟨q, hq⟩ := P85.selected_exists hring (m := markedLoop x) hx rfl rfl
  rw [P659.readCode_of_selected hq]

theorem code_exists (c : P191.CutCode) (hc : 0 < c.1.1 + c.1.2) :
    ∃ x : PalmSample, x.2.2.2 = false ∧ P659.readCode x = c := by
  obtain ⟨⟨k, l⟩, w, D, E⟩ := c
  obtain ⟨n, hn, -⟩ := P659.unique_volume hc D E
  have hv : diskVolume D + diskVolume E + (k + l) = 2 * ((ST4.size n : ℕ+) : ℕ) := by
    have h1 : (diskVolume D : ℤ) + diskVolume E = 2 * ((n + 1 : ℕ) : ℤ) - k - l := hn
    have h2 : ((ST4.size n : ℕ+) : ℕ) = n + 1 := rfl
    rw [h2]; omega
  have hcard := P84.fiber_card P70.U3_tutte_of (ST4.size n) hc w D E hv
  have hpos : 0 < Nat.card {x : ST1.F (ST4.size n) × ST1.Flag (ST4.size n) // x.2.2 = false ∧ P84.CutAt x.1 x.2 w D E} := by
    rw [hcard]; exact Nat.mul_pos two_pos (ST4.size n).pos
  obtain ⟨⟨⟨M, t⟩, ht, hcut⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  let x : PalmSample := ⟨n, (⟨M,ST1.cornerMarks _⟩,fun _ => 0), t⟩
  have hx : IsRingCut (markedLoop x) w D E := (P84.ringCut_iff' P70.U3_tutte_of M t ht w D E).2 hcut
  refine ⟨x, ht, ?_⟩
  have hk : k = palmBlue x := hx.1
  have hl : l = palmRed x := hx.2.1
  subst hk hl
  obtain ⟨q, hq⟩ := P85.selected_exists hring (m := markedLoop x) ht rfl rfl
  rw [P659.readCode_of_selected hq]
  have h1 := (hring.1 _ (markedLoop x) ht).unique (y₁ := q) (y₂ := (w, D, E)) (P85.selected_spec hq) hx
  exact congrArg (Sigma.mk (palmBlue x,palmRed x)) h1

theorem weight_ne {P : ℝ} (hP : 0 < P) {x : PalmSample} (hx : x.2.2.2 = false) (hb : 0 < palmBlue x)
    (hc : centralWindow (palmBlue x) (palmRed x)) : palmWeight P x ≠ 0 := by
  unfold palmWeight
  rw [ite_eq_left ⟨hx, hb, hc⟩]
  have h1 : 0 < perimeterDensity P (palmBlue x) := by
    unfold perimeterDensity
    rw [ite_eq_left ⟨hP, hb⟩]; exact div_pos (Real.exp_pos _) hP
  have h2 := P659.normalizedZ_pos (Nat.succ_pos x.1)
  have h3 := P659.f_pos (palmBlue x)
  have h4 := P659.f_pos (palmRed x)
  refine (ENNReal.ofReal_pos.2 ?_).ne'
  positivity

theorem code_atom (P : ℝ) (k l : ℕ) (w : RingWord k l) (A : Disk k) (B : Disk l) :
    S48.mixedCode P {(⟨(k,l),w,A,B⟩ : P191.CutCode)} =
      ((P659.codeIntensity P univ)⁻¹ * (if 0 < k ∧ centralWindow k l then
        ENNReal.ofReal (perimeterDensity P k * ringKernel k l) else 0) * ringWordLaw k l {w} *
        (diskPartition k X)⁻¹ * (diskPartition l X)⁻¹) * (P480.fWeight ⟨k,A⟩ * P480.fWeight ⟨l,B⟩) := by
  have h : S48.mixedCode P = (P659.codeIntensity P univ)⁻¹ • P659.codeIntensity P := rfl
  have h2 : ringFillings k l {(w,A,B)} = ringWordLaw k l {w} * (criticalDisk k {A} * criticalDisk l {B}) := by
    rw [ringFillings, independentDisks, ← singleton_prod_singleton, Measure.prod_prod, ← singleton_prod_singleton,
      Measure.prod_prod]
  rw [h, Measure.smul_apply, smul_eq_mul, P659.codeIntensity_atom, h2, criticalDisk, criticalDisk,
    P71.boltzmann_atom, P71.boltzmann_atom, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  unfold P480.fWeight
  split_ifs
  · ring
  · simp

end CriticalFK.P1612
