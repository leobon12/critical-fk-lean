import CriticalFK.S13StatementsUnits
import CriticalFK.P82Window

noncomputable section
open Real Filter Set
open scoped Topology
namespace CriticalFK.P314

/-- A finite positive ratio at infinity gives asymptotically equal logarithms. -/
lemma log_ratio_tendsto {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun j => b j / a j) atTop (𝓝 c)) :
    Tendsto (fun j => log (b j) / log (a j)) atTop (𝓝 1) := by
  have hq := (continuousAt_log hc.ne').tendsto.comp hr
  have hz := hq.div_atTop (tendsto_log_atTop.comp ha)
  have h := hz.add (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 1),
    hb.eventually (eventually_gt_atTop 1)] with j haj hbj
  have ha0 : a j ≠ 0 := ne_of_gt (lt_trans zero_lt_one haj)
  have hb0 : b j ≠ 0 := ne_of_gt (lt_trans zero_lt_one hbj)
  have hla : log (a j) ≠ 0 := (log_pos haj).ne'
  dsimp only [Function.comp_def]
  rw [log_div hb0 ha0]
  field_simp
  ring

lemma peelingTime_ratio {P P' : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hP : Tendsto P atTop atTop) (hP' : Tendsto P' atTop atTop)
    (hr : Tendsto (fun j => P' j / P j) atTop (𝓝 lam)) :
    Tendsto (fun j => F05.peelingTime (P' j) / F05.peelingTime (P j))
      atTop (𝓝 lam) := by
  have h := hr.div (log_ratio_tendsto hlam hP hP' hr) one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [hP.eventually (eventually_gt_atTop 1),
    hP'.eventually (eventually_gt_atTop 1)] with j hj hj'
  have hp : P j ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
  have hl : log (P j) ≠ 0 := (log_pos hj).ne'
  have hl' : log (P' j) ≠ 0 := (log_pos hj').ne'
  dsimp [F05.peelingTime]
  field_simp

/-- Recover the size ratio from the explicit perimeter sequence, without any
monotonicity or rounding convention for a candidate inverse. -/
lemma size_ratio_of_B_ratio {n m : ℕ → ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hB : Tendsto (fun j => S03.B (m j) / S03.B (n j)) atTop (𝓝 lam)) :
    Tendsto (fun j => (m j : ℝ) / (n j : ℝ)) atTop (𝓝 (lam ^ 2)) := by
  have hlogB := log_ratio_tendsto hlam (P70.B_tendsto.comp hn)
    (P70.B_tendsto.comp hm) hB
  have hlog : Tendsto (fun k => log (S03.B k) / log (k : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [one_mul] using (P82.log_scale (s := 1) zero_lt_one)
  have hlogs : Tendsto (fun j => log (m j : ℝ) / log (n j : ℝ))
      atTop (𝓝 1) := by
    have h := (hlogB.mul (hlog.comp hn)).div (hlog.comp hm) (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 2),
      hm.eventually (eventually_ge_atTop 2),
      (P70.B_tendsto.comp hn).eventually (eventually_gt_atTop 1),
      (P70.B_tendsto.comp hm).eventually (eventually_gt_atTop 1)]
      with j hnj hmj hBnj hBmj
    have hn1 : (1 : ℝ) < n j := by exact_mod_cast (show 1 < n j by omega)
    have hm1 : (1 : ℝ) < m j := by exact_mod_cast (show 1 < m j by omega)
    have hln := (log_pos hn1).ne'
    have hlm := (log_pos hm1).ne'
    have hlBn := (log_pos hBnj).ne'
    have hlBm := (log_pos hBmj).ne'
    dsimp only [Function.comp_def] at hlBn hlBm
    dsimp only [Function.comp_def, Pi.div_apply]
    field_simp
  have h := (hB.pow 2).div (hlogs.pow 2) (by norm_num)
  simp only [one_pow, div_one] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 2),
    hm.eventually (eventually_ge_atTop 2)] with j hnj hmj
  have hn1 : (1 : ℝ) < n j := by exact_mod_cast (show 1 < n j by omega)
  have hm1 : (1 : ℝ) < m j := by exact_mod_cast (show 1 < m j by omega)
  have hn0 : (n j : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hn1)
  have hln := (log_pos hn1).ne'
  have hlm := (log_pos hm1).ne'
  dsimp only [Pi.div_apply]
  rw [div_pow, div_pow, P82.B_sq, P82.B_sq]
  field_simp

/-- L7.21-scales for every asymptotic inverse specified in the skeleton. -/
theorem L7_21_scales_of : CriticalFK.S13.L7_21_scales := by
  intro P P' lam hlam hP hP' hr
  refine ⟨peelingTime_ratio hlam hP hP' hr, ?_⟩
  intro N hN hNB
  apply size_ratio_of_B_ratio hlam (hN.comp hP) (hN.comp hP')
  have h := ((hNB.comp hP').mul hr).div (hNB.comp hP) one_ne_zero
  simp only [one_mul, div_one] at h
  apply h.congr'
  filter_upwards [hP.eventually (eventually_gt_atTop 0),
    hP'.eventually (eventually_gt_atTop 0)] with j hj hj'
  dsimp only [Function.comp_def, Pi.div_apply]
  have hp := hj.ne'
  have hp' := hj'.ne'
  field_simp

end CriticalFK.P314
