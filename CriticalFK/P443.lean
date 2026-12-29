import CriticalFK.P443Slots
import CriticalFK.P443Limit
import CriticalFK.P443Assembly
import CriticalFK.P162
import CriticalFK.P393

/-! P443: L7.8 bridge part (p. 113) and the two prefix parts of U7.6a (p. 112). -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P443
open CriticalFK.P33

/-- `CriticalFK.S12.L7_8_bridges`; the disk recursion (3.3) is the only input. -/
theorem L7_8_bridges_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S12.L7_8_bridges := by
  have h : LogTail rawWeight := P393.logTail_of h1
  have h5 : S08.L5_10e := P162.L5_10e_of h1
  intro P t z T Z hP1 hP hT ht hz
  let S : ℝ≥0 := ⟨T / 2, by positivity⟩
  have hS : 0 < S := by rw [← NNReal.coe_pos]; exact half_pos hT
  have hST : ((S + S : ℝ≥0) : ℝ) = T := by rw [NNReal.coe_add]; exact add_halves T
  have hB := P442.bridgeLaw_isBridge hS Z
  have e : S12.pairBridge T Z = P442.bridgeLaw S Z := by
    rw [hST] at hB
    exact (P442.bridge_unique hB (P442.L7_8_kernel_of T hT Z).1).symm
  have := hB.1
  have ht' : Tendsto t atTop (𝓝 (S + S : ℝ≥0)) := by rwa [hST]
  rw [e]
  refine weak_of_lipschitz (bridge_probability h hP1 hP hT ht hz) fun F K M hK hM => ?_
  exact lipschitz_limit h hP1 hP hS ht' hz (duration_tendsto hP1 hP (by rwa [hST]) ht') hK hM
    fun δ h0 hδ => blend_limit h h5 (fun n => h5.2.1 n) hP1 hP hS ht' hz h0 hδ hK.continuous hM

end CriticalFK.P443
