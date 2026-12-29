import CriticalFK.P155Transfer
import CriticalFK.P155Local

/-! P155, part 16: from the comparison near all points to the exact rule for the lengths of all paths; the versions which
are measurable at every point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S06 CriticalFK.P126

/-- The chart from the unit disk to the strip. -/
def toS (z : ℂ) : ℂ := Complex.log (uncayley z)

theorem conf_toS : Conf toS dWin quantumStrip := P104.conf_strip

theorem goal_disk {u : Fld dWin} {H : Fld quantumStrip} {F : ℂ → ℂ} (hF : Conf F dWin dWin)
    (a : Goal 2 dWin quantumStrip (chg 2 dWin F u) H (toS ∘ F)) (b : Goal 2 dWin quantumStrip u H toS) :
    Goal 2 dWin dWin (chg 2 dWin F u) u F := by
  intro z hz
  have h1 := a z hz
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 dWin.isOpen z hz
  have h2 := ((b (F z) (hF.maps hz)).comp hr (hF.diff.continuousOn.mono hrs)).symm
  have h3 := h1.trans h2
  have e : chargeWeight 2 * Real.log ‖deriv (toS ∘ F) z‖ + -(chargeWeight 2 * Real.log ‖deriv toS (F z)‖) = chargeWeight 2 * Real.log ‖deriv F z‖ := by
    rw [deriv_comp z (conf_toS.diff.differentiableAt (dWin.isOpen.mem_nhds (hF.maps hz))) (hF.diff.differentiableAt (dWin.isOpen.mem_nhds hz)),
      norm_mul, Real.log_mul (norm_ne_zero_iff.2 (conf_toS.deriv_ne (hF.maps hz))) (norm_ne_zero_iff.2 (hF.deriv_ne hz))]
    ring
  rw [e] at h3
  exact h3

/-- **The exact rule for the lengths of all paths.** -/
theorem change_of_goal {p c : DiskState} {F : ℂ → ℂ} (hF : Conf F dWin dWin) (hc : unitField 2 c = chg 2 dWin F (unitField 2 p))
    (h1 : InteriorMetric (points dWin) (localProxy dWin (chg 2 dWin F (unitField 2 p))))
    (h2 : InteriorMetric (points dWin) (localProxy dWin (unitField 2 p)))
    (h : Goal 2 dWin dWin (chg 2 dWin F (unitField 2 p)) (unitField 2 p) F) : S07.ProxyChange p c F := by
  intro q
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, q.1 t ∈ points dWin := fun t ht => by rw [P104.ptsD, ← P104.ball_eq]; exact q.2 t ht
  show length (localProxy dWin (unitField 2 p)) (F ∘ q.1) 0 1 = weightedLength (localProxy dWin (unitField 2 c)) _ q.1
  rw [hc, weightedLength_eq]
  rw [weighted_of_near (isTri_of_interior h1) (isTri_of_interior h2) (p := q.1) (q := F ∘ q.1) (φ := fun z => chargeWeight 2 * Real.log ‖deriv F z‖)
    q.1.continuous.continuousOn hq (fun t ht => hF.maps (hq t ht)) (cont_logderiv hF _) fun t₀ ht₀ ε hε => ?_]
  · refine darb_congr (fun _ _ _ _ _ => rfl) fun t ht => ?_
    have hd : 0 < ‖deriv F (q.1 t)‖ := norm_pos_iff.2 (hF.deriv_ne (hq t ht))
    show ENNReal.ofReal (Real.exp _) = ENNReal.ofReal (Real.rpow _ _)
    congr 1
    have e : chargeWeight 2 = xi0 * (Q0 - 2) := by
      unfold chargeWeight; congr 2; unfold LQGMetric.Q; norm_num
    rw [e]
    exact (by rw [Real.rpow_def_of_pos hd, mul_comm] : Real.exp (xi0 * (Q0 - 2) * Real.log ‖deriv F (q.1 t)‖) = ‖deriv F (q.1 t)‖ ^ (xi0 * (Q0 - 2)))
  · obtain ⟨ρ, hρ, H⟩ := h _ (hq t₀ ht₀) ε hε
    exact ⟨ρ, hρ, fun a b _ hab _ hp => H q.1 a b hab q.1.continuous.continuousOn hp⟩

/-- Along a constant map there is nothing to compare. -/
theorem change_const {p c : DiskState} {F : ℂ → ℂ} {a : ℂ} (hF : EqOn F (fun _ => a) (points dWin)) (ha : a ∈ points dWin)
    (h2 : InteriorMetric (points dWin) (localProxy dWin (unitField 2 p))) (hx : xi0 * (Q0 - 2) ≠ 0) : S07.ProxyChange p c F := by
  intro q
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, q.1 t ∈ points dWin := fun t ht => by rw [P104.ptsD, ← P104.ball_eq]; exact q.2 t ht
  have e1 : length (unitProxy 2 p.1) (F ∘ q.1) 0 1 = 0 := length_diag (c := a) (h2.1 a ha) fun t ht => hF (hq t ht)
  rw [e1, weightedLength_eq]
  symm
  refine le_antisymm (iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_) bot_le
  refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
  have hm : t i ∈ Icc (0 : ℝ) 1 := ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht (Finset.mem_range.1 hi).le⟩
  have hz : deriv F (q.1 (t i)) = 0 := by rw [hF.deriv dWin.isOpen (hq _ hm)]; simp
  have h3 : (⨅ u ∈ Icc (t i) (t (i + 1)), ENNReal.ofReal (Real.rpow ‖deriv F (q.1 u)‖ (xi0 * (Q0 - 2)))) ≤ 0 := by
    refine (iInf₂_le (t i) ⟨le_rfl, ht (Nat.le_succ i)⟩).trans (le_of_eq ?_)
    rw [hz, norm_zero, show Real.rpow 0 (xi0 * (Q0 - 2)) = 0 from Real.zero_rpow hx, ENNReal.ofReal_zero]
  rw [le_antisymm h3 bot_le, zero_mul]

/-- A Borel version, on a Borel event, of a map read at all points. -/
theorem borel_version {W : Type} [MeasurableSpace W] {Q : Measure W} {D S : Window} {F : W → ℂ → ℂ} {N : Set W} (mN : NullMeasurableSet N Q)
    (mF : ∀ z ∈ points D, AEMeasurable (fun w => F w z) (Q.restrict N)) (hF : ∀ w ∈ N, Conf (F w) D S) :
    ∃ M, MeasurableSet M ∧ M ⊆ N ∧ (∀ᵐ w ∂Q, w ∈ N → w ∈ M) ∧ ∀ (g : ℂ → ℂ), ∀ z ∈ points D, Measurable fun w => M.indicator (fun w => F w z) w + Mᶜ.indicator (fun _ => g z) w := by
  classical
  obtain ⟨N₁, h1, mN₁, h2⟩ := mN.exists_measurable_subset_ae_eq
  choose! g mg hg using fun z (hz : z ∈ points D) => mF z hz
  have h3 : ∀ᵐ w ∂Q, ∀ n, den n ∈ points D → w ∈ N → F w (den n) = g (den n) w := ae_all_iff.2 fun n => by
    by_cases hn : den n ∈ points D
    · have := (ae_restrict_iff'₀ mN).1 (hg _ hn)
      filter_upwards [this] with w hw _ hN using hw hN
    · exact ae_of_all _ fun _ h => absurd h hn
  set B := toMeasurable Q {w | ¬ ∀ n, den n ∈ points D → w ∈ N → F w (den n) = g (den n) w} with hB
  have B0 : Q B = 0 := by rw [hB, measure_toMeasurable]; exact h3
  refine ⟨N₁ \ B, mN₁.diff (measurableSet_toMeasurable _ _), sdiff_subset.trans h1, ?_, fun k z hz => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 B0, h2.mem_iff] with w a b c using ⟨b.2 c, a⟩
  · have hM : ∀ w ∈ N₁ \ B, w ∈ N ∧ ∀ n, den n ∈ points D → F w (den n) = g (den n) w := fun w hw => by
      have h4 : w ∈ N := h1 hw.1
      have h5 : ¬ w ∈ {w | ¬ ∀ n, den n ∈ points D → w ∈ N → F w (den n) = g (den n) w} := fun h => hw.2 (subset_toMeasurable _ _ h)
      rw [mem_ofPred_eq, not_not] at h5
      exact ⟨h4, fun n hn => h5 n hn h4⟩
    have hc : ∀ j : ℕ, ∃ n, den n ∈ points D ∧ dist (den n) z < 1 / ((j : ℝ) + 1) := fun j => by
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (D.isOpen.inter Metric.isOpen_ball)
        ⟨z, hz, Metric.mem_ball_self (show 0 < 1 / ((j : ℝ) + 1) by positivity)⟩
      exact ⟨n, hn.1, hn.2⟩
    choose n hn hd using hc
    have ht : Tendsto (fun j => den (n j)) atTop (𝓝 z) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hd j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have mM := mN₁.diff (measurableSet_toMeasurable Q {w | ¬ ∀ n, den n ∈ points D → w ∈ N → F w (den n) = g (den n) w})
    refine (Measurable.add ?_ (measurable_const.indicator mM.compl))
    refine measurable_of_tendsto_metrizable (f := fun j w => (N₁ \ B).indicator (g (den (n j))) w) (fun j => (mg _ (hn j)).indicator mM) (tendsto_pi_nhds.2 fun w => ?_)
    by_cases hw : w ∈ N₁ \ B
    · simp only [indicator_of_mem hw]
      have h6 := hM w hw
      have h7 := ((hF w h6.1).diff.continuousOn.continuousAt (D.isOpen.mem_nhds hz)).tendsto.comp ht
      exact h7.congr fun j => h6.2 _ (hn j)
    · simp only [indicator_of_notMem hw]; exact tendsto_const_nhds

end CriticalFK.P155
