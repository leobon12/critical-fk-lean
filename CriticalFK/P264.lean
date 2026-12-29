import CriticalFK.P264Raw
import CriticalFK.P264Density
import CriticalFK.P33LLT
import CriticalFK.P162

/-! Page 77, `S09.U5_14b`: the total duration of completed switches is negligible, uniformly in
the starting time and the side. A first moment bound: a completed switch has duration `d` with
probability `O(1/(d² log d))`, a string of them stops with a fixed probability at every switch,
and there are `O(m)` starting times, so that the raw probability is `O(1/log m)`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P264

lemma final_limit (H C D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℝ => C * ((H + 2) * D / (ε * Real.log (1 + ε * m)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℝ => 1 + ε * m) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hε)
  have h2 := ((Real.tendsto_log_atTop.comp h1).const_mul_atTop hε).const_div_atTop ((H + 2) * D)
  simpa using h2.const_mul C

/-- **`S09.U5_14b`**, page 77, from the disk equation alone. -/
theorem U5_14b_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S09.U5_14b := by
  have h10 := P162.L5_10e_of h1
  have hd := P75.U3_criticalDisk_of h1
  have hlt : P33.LogTail P33.rawWeight :=
    P33.raw_logTail hd (P82.U3_smooth_of (P77.U3_endpoint_of
      (P76.U3_hilbertSetup_of (P76.U3_resolvent_of hd h1)) hd) hd) (P161.E5_1_of h1)
  obtain ⟨D, hD, hraw⟩ := raw_long h1 hlt (P34.U5_14a_of h1 h10)
  intro P b z hs H a M ε hH ha _ hε
  obtain ⟨C, hC, hev⟩ := compact_le h10 hs hH ha M
  have hm : Tendsto (fun n => F05.peelingTime (P n)) atTop atTop :=
    P33.tendsto_peelingTime.comp hs.2.1
  have hH' : (0 : ℝ) < H := hH
  have hlim := ENNReal.tendsto_ofReal ((final_limit H C D hε).comp hm)
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev, hm.eventually_ge_atTop 1] with n hn hm1
  set m := F05.peelingTime (P n) with hmdef
  have hm0 : 0 < m := by linarith
  have hL : 0 < ε * m := by positivity
  have hl : 0 < Real.log (1 + ε * m) := Real.log_pos (by linarith)
  refine (hn {w | S09.longSwitchString w (ε * m)}).trans
    ((mul_le_mul' le_rfl (hraw _ _ hL)).trans ?_)
  rw [← ENNReal.ofReal_mul hC.le]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le)
  have h3 : ((⌈(H : ℝ) * m⌉₊ : ℕ) : ℝ) + 1 ≤ (H + 2) * m := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (H : ℝ) * m)).le
    linarith
  calc _ ≤ ((H : ℝ) + 2) * m * (D / (ε * m * Real.log (1 + ε * m))) := by gcongr
    _ = ((H : ℝ) + 2) * D / (ε * Real.log (1 + ε * m)) := by
        generalize Real.log (1 + ε * m) = l at hl
        field_simp

end CriticalFK.P264
