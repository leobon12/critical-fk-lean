import CriticalFK.P1752Main
import CriticalFK.P33

/-! P1752: the mark cells from the three statements on the reference and on the realized pairs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01 P1299 P1402

variable {c : FiniteChartCode}

theorem density_continuous : ContinuousOn (density c) {s | ∀ i : Form c, form i s ≠ 0} := by
  refine continuousOn_finsetProd _ fun κ _ => ?_
  have e : (fun s => 1 / (axisLen κ s * ((high κ:ℝ) - low κ))) =
      fun s => (axisLen κ s)⁻¹ * ((high κ:ℝ) - low κ)⁻¹ := by funext s; rw [one_div, mul_inv]
  rw [e]
  refine ContinuousOn.mul ?_ continuousOn_const
  unfold axisLen
  by_cases hc : isCut (endA κ) = true
  · simp only [ite_eq_left hc]
    by_cases hn : (ring κ).Nonempty
    · refine ContinuousOn.inv₀ (continuous_finsetSum _ fun j _ => oS_continuous j).continuousOn fun s hs => ?_
      have := hs (κ, ⟨∅, by simp⟩, .whole)
      simpa only [form, ite_eq_left hn] using this
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      simp only [hn, Finset.sum_empty]
      exact continuousOn_const
  · simp only [ite_eq_right hc]
    exact continuousOn_const

theorem Full.inter {P : ℕ → ℝ} {U U' : Set ChartScales} (h : Full c P U) (h' : Full c P U') :
    Full c P (U ∩ U') :=
  ⟨h.1.inter h'.1, fun R hR => by rw [compl_inter]; exact measure_union_null (h.2 R hR) (h'.2 R hR)⟩

/-- THE MARK CELLS, from the count and from the two statements on the limit law of the scales. -/
theorem markCells_of (h1 : SpreadOuter) (h2 : SpreadDurations) (h3 : CountStable) : MarkCells := by
  intro c hc bound P hP hlim
  obtain ⟨ok, N, U, hok, hU, hN, hcount⟩ := h3 c hc bound P hP hlim
  have hE := forms_full h1 h2 c hc bound P hP hlim
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := P33.tendsto_peelingTime.comp hlim
  refine ⟨ok, fun s => |(N s:ℝ) * density c s|, U ∩ {s | ∀ i : Form c, form i s ≠ 0}, hok, Full.inter hU hE,
    ?_, fun s _ => abs_nonneg _, ?_⟩
  · refine ContinuousOn.abs (ContinuousOn.mul ?_ (density_continuous.mono inter_subset_right))
    exact (continuous_of_discreteTopology (f := fun n : ℕ => (n:ℝ))).comp_continuousOn (hN.mono inter_subset_left)
  · rintro s ⟨hs, hs'⟩ K hK δ hδ
    obtain ⟨V, hV, hsV, hev⟩ := hcount s hs K hK
    have hN' : {s' | N s' = N s} ∈ 𝓝 s := by
      have := (hN s hs).continuousAt (hU.1.mem_nhds hs)
      exact this.eventually (IsOpen.mem_nhds (isOpen_discrete {N s}) rfl)
    obtain ⟨W, hW, hWo, hsW⟩ := mem_nhds_iff.1 hN'
    refine ⟨V ∩ (W ∩ ⋂ i : Form c, {s' | |form i s| / 2 < |form i s'|}), hV.inter (hWo.inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (form_continuous i).abs)),
      ⟨hsV, hsW, mem_iInter.2 fun i => half_lt_self (abs_pos.2 (hs' i))⟩, ?_⟩
    have hbig : ∀ᶠ j in atTop, ∀ i : Form c, 1 ≤ |form i s| / 2 * P j ∧
        1 + ((reqs c).length:ℝ) ≤ |form i s| / 2 * F05.peelingTime (P j) :=
      eventually_all.2 fun i => by
        have h0 : 0 < |form i s| / 2 := half_pos (abs_pos.2 (hs' i))
        exact ((hlim.const_mul_atTop h0).eventually_ge_atTop _).and ((hT.const_mul_atTop h0).eventually_ge_atTop _)
    filter_upwards [hev, hbig] with j hj hb k hk hkV hkt
    have hf : ∀ i : Form c, form i (keyScales c (P j) k) ≠ 0 ∧ 1 ≤ |form i (keyScales c (P j) k)| * P j ∧
        1 + ((reqs c).length:ℝ) ≤ |form i (keyScales c (P j) k)| * F05.peelingTime (P j) := by
      intro i
      have h4 : |form i s| / 2 < |form i (keyScales c (P j) k)| := mem_iInter.1 hkV.2.2 i
      have h5 : 0 < |form i s| / 2 := half_pos (abs_pos.2 (hs' i))
      exact ⟨abs_pos.1 (h5.trans h4),
        (hb i).1.trans (mul_le_mul_of_nonneg_right h4.le (by linarith [hP j])),
        (hb i).2.trans (mul_le_mul_of_nonneg_right h4.le (P1302.peelingTime_pos (hP j)).le)⟩
    have h6 := hj k hk hkV.1 hkt
    have h7 : N (keyPair c (P j) k).1 = N s := hW hkV.2.1
    have h8 := key_value (bound := bound) (hP j) hf
    rw [h6] at h8
    change |mosaicMarkLaw.real (P1300.markCell P1300.At.now c bound (P j) k) * P1300.markUnit c (P j) -
      |(N (keyPair c (P j) k).1:ℝ) * density c (keyPair c (P j) k).1| * 1| ≤ δ * 1
    rw [h7, h8, mul_one, mul_one]
    have h9 : |(N s:ℝ) * density c (keyPair c (P j) k).1| = |(N s:ℝ) * density c (keyScales c (P j) k)| := rfl
    rw [h9, sub_self, abs_zero]; exact hδ.le

#print axioms markCells_of

end CriticalFK.P1752
