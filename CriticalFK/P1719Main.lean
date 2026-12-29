import CriticalFK.P1719Chart
import CriticalFK.P462Audit
import CriticalFK.P461Driver
import CriticalFK.P461Ae
import CriticalFK.P460LoopsMain
import CriticalFK.P460Meet
import CriticalFK.P460Trunk
import CriticalFK.P201Loops

/-! P1719: **`P650.Gap3`**: fields and charts of the pieces are measurable up to null sets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1719
open P650
open S44 (levelLaw cutConst critLaw)

theorem critMap : S44.CritMap_exists := by
  have t := P460.Q13_trunk_of
  have l := P460.Q13_loops_of P201.U6_1a_new
  have m := P460.Q13_meet_of P201.U6_1a_new
  exact P462.CritMap_exists_of t l m (P461.Q13_slow_of t l m) (P461.Q13_driver_of t l m)

def data (m : ℕ) : P475.Data m ((P475.mkd (S05.K 2 1)).prod critLaw) := (P475.exists_data critMap marks_ae m).some

theorem fld_meas (h : Roots) (n : ℕ) : AEMeasurable (fun w => fld w n) law := by
  have aY := dsk_meas h n
  refine split critMap n fun o => ?_
  cases o with
  | none =>
    refine ⟨fun w => (w.2 n).2.2, ((measurable_pi_apply n).comp measurable_snd).snd.snd.aemeasurable, ae_of_all _ fun w hw => ?_⟩
    show fld w n = _
    unfold fld; rw [pc_none hw]
  | some m =>
    refine ⟨T data (aY.mk _) m, (T_meas data aY.measurable_mk m).aemeasurable, ?_⟩
    filter_upwards [eq_ae data n aY.ae_eq_mk] with w hw hm
    obtain ⟨c, hc, e1, e2⟩ := hw m hm
    show fld w n = _
    unfold fld T; rw [hc]
    show pullAdd dWin (cht w n) (fun _ => -cutConst 0 c) w.1.2.2 = _
    rw [e1, e2]

/-- The chart at a point of the open disk. -/
theorem cht_meas (h : Roots) (n : ℕ) {z : ℂ} (hz : z ∈ points dWin) : AEMeasurable (fun w => cht w n z) law := by
  have aY := dsk_meas h n
  refine split critMap n fun o => ?_
  cases o with
  | none =>
    refine ⟨fun _ => z, aemeasurable_const, ae_of_all _ fun w hw => ?_⟩
    show cht w n z = z
    unfold cht; rw [pc_none hw]; rfl
  | some m =>
    refine ⟨fun w => F data (aY.mk _) m w z, (F_meas data aY.measurable_mk m hz).aemeasurable, ?_⟩
    filter_upwards [eq_ae data n aY.ae_eq_mk] with w hw hm
    obtain ⟨c, -, e1, -⟩ := hw m hm
    show cht w n z = _
    rw [e1]

theorem cht_cont {w : Smp} (hw : ∀ n c, pc w n = some c → Fits w n c) (n : ℕ) : ContinuousOn (cht w n) (Metric.closedBall 0 1) := by
  cases hc : pc w n with
  | none => unfold cht; rw [hc]; exact continuousOn_id
  | some c => exact (hw n c hc).cont

/-- Radii which increase to 1. -/
def rad (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 1)

theorem rad_lim : Tendsto rad atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [sub_zero] at h

theorem rad_mem (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(rad k : ℂ) * z‖ < 1 := by
  have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h0 : 0 ≤ rad k := by unfold rad; linarith
  have h3 : rad k < 1 := by unfold rad; linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_right h0 hz).trans_lt h3

theorem shut_meas (h : Roots) (hF : FitsAE) (n : ℕ) (z : S07.ClosedDisk) : AEMeasurable (fun w => (step w).shut n z) law := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun k w => cht w n ((rad k : ℂ) * z))
    (fun k => cht_meas h n (P88.mem_disk.2 (rad_mem k hz))) ?_
  filter_upwards [hF] with w hw
  have hc := cht_cont hw n
  have e : (step w).shut n z = cht w n z := by
    show shutOf (cht w n) z = _
    unfold shutOf; rw [dite_eq_left hc]; rfl
  rw [e]
  refine (hc z z.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => mem_closedBall_zero_iff.2 (rad_mem k hz).le⟩)
  have h1 : Tendsto (fun k => (rad k : ℂ) * z) atTop (𝓝 (((1 : ℝ) : ℂ) * z)) :=
    ((Complex.continuous_ofReal.tendsto 1).comp rad_lim).mul_const _
  rwa [Complex.ofReal_one, one_mul] at h1

theorem Gap3_of : CriticalFK.P650.Gap3 := fun h hF => ⟨fld_meas h, shut_meas h hF⟩

end CriticalFK.P1719

#print axioms CriticalFK.P1719.Gap3_of
