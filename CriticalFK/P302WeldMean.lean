import CriticalFK.P302WeldGrid
import CriticalFK.P302WeldDisk
import QuantumZipper.Proofs.Complex.JSArea

/-!
# P302, welding without H1: `S45.MeanSmall` from `Fit`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology CriticalFK.S45
open scoped ENNReal

namespace CriticalFK.P302

/-- The derivative is integrable up to `c` on compacts (area of the image). -/
theorem lintegral_deriv_ne_top {Ω c : Set ℂ} {S : ℂ → ℂ} (h : Fit Ω c S) {K : Set ℂ} (hK : K ⊆ Ω) (hKc : IsCompact K) :
    ∫⁻ w in K, (Ω \ c).indicator (fun w => ‖deriv S w‖ₑ) w ≠ ⊤ := by
  obtain ⟨r, hr, hrΩ⟩ := hKc.exists_cthickening_subset_open h.isOpen hK
  set V := thickening r K ∩ (Ω \ c) with hV
  have hVo : IsOpen V := isOpen_thickening.inter h.arcs.closed
  have hVs : V ⊆ cthickening r K := inter_subset_left.trans (thickening_subset_cthickening r K)
  have hA : ∫⁻ w in V, ‖deriv S w‖ₑ ^ 2 ≠ ⊤ := by
    rw [← QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv hVo (h.hol.mono inter_subset_right)
      (h.inj.mono (hVs.trans hrΩ))]
    have h2 : volume (S '' cthickening r K) < ⊤ :=
      IsCompact.measure_lt_top (μ := (volume : Measure ℂ)) ((hKc.cthickening (r := r)).image_of_continuousOn (h.cont.mono hrΩ))
    exact ((measure_mono (image_mono hVs)).trans_lt h2).ne
  have h1 : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ 2 := fun x => by
    rcases le_total x 1 with hx | hx
    · exact hx.trans le_self_add
    · refine le_trans ?_ le_add_self
      rw [pow_two]; exact le_mul_of_one_le_left zero_le hx
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(IsCompact.measure_lt_top (μ := (volume : Measure ℂ)) hKc).ne, hA⟩) ?_
  calc ∫⁻ w in K, (Ω \ c).indicator (fun w => ‖deriv S w‖ₑ) w
      ≤ ∫⁻ w in K, (1 + V.indicator (fun w => ‖deriv S w‖ₑ ^ 2) w) := by
        refine setLIntegral_mono' hKc.measurableSet fun w hw => ?_
        by_cases hwc : w ∈ Ω \ c
        · rw [indicator_of_mem hwc, indicator_of_mem (show w ∈ V from ⟨self_subset_thickening hr K hw, hwc⟩)]
          exact h1 _
        · rw [indicator_of_notMem hwc]; exact zero_le
    _ = volume K + ∫⁻ w in K, V.indicator (fun w => ‖deriv S w‖ₑ ^ 2) w := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ volume K + ∫⁻ w, V.indicator (fun w => ‖deriv S w‖ₑ ^ 2) w :=
        add_le_add le_rfl (setLIntegral_le_lintegral _ _)
    _ = _ := by rw [lintegral_indicator hVo.measurableSet]

/-- Tonelli for the integrals over the disks about the points of `G`. -/
theorem tonelli_le {f : ℂ → ℝ≥0∞} (hf : Measurable f) {G N : Set ℂ} (hG : MeasurableSet G) (hN : MeasurableSet N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hGN : ∀ z ∈ G, ball z ρ ⊆ N) :
    ∫⁻ z in G, ∫⁻ w in ball z ρ, f w ≤ ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ w in N, f w := by
  set F : ℂ → ℂ → ℝ≥0∞ := fun z w => (ball w ρ).indicator (fun _ => N.indicator f w) z with hF
  have hFm : Measurable (Function.uncurry F) := by
    have e : Function.uncurry F = {p : ℂ × ℂ | dist p.1 p.2 < ρ}.indicator fun p => N.indicator f p.2 := by
      ext ⟨z, w⟩
      by_cases h : dist z w < ρ
      · simp [hF, Function.uncurry, Set.indicator, mem_ball, h]
      · simp [hF, Function.uncurry, Set.indicator, mem_ball, h]
    rw [e]
    exact ((hf.indicator hN).comp measurable_snd).indicator (measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const)
  calc ∫⁻ z in G, ∫⁻ w in ball z ρ, f w ≤ ∫⁻ z in G, ∫⁻ w, F z w := by
        refine setLIntegral_mono' hG fun z hz => ?_
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ ball z ρ
        · have h1 : z ∈ ball w ρ := mem_ball_comm.1 hw
          simp only [hF]
          rw [indicator_of_mem hw, indicator_of_mem h1, indicator_of_mem (hGN z hz hw)]
        · rw [indicator_of_notMem hw]; exact zero_le
    _ ≤ ∫⁻ z, ∫⁻ w, F z w := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, ∫⁻ z, F z w := lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ w, ENNReal.ofReal (Real.pi * ρ ^ 2) * N.indicator f w := by
        refine lintegral_congr fun w => ?_
        rw [hF, lintegral_indicator_const measurableSet_ball, P294.volume_ball_eq w hρ, mul_comm]
    _ = _ := by rw [lintegral_const_mul _ (hf.indicator hN), lintegral_indicator hN]

/-- **The mean is small.** -/
theorem meanSmall {Ω c : Set ℂ} {S : ℂ → ℂ} (h : Fit Ω c S) {K : Set ℂ} (hK : K ⊆ Ω) (hKc : IsCompact K) :
    MeanSmall c S K := by
  classical
  obtain ⟨p, ⟨-, hp2⟩, C, hC, hgrid⟩ := grid_sum h hK hKc
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := hKc.exists_cthickening_subset_open h.isOpen hK
  set K' := cthickening r₀ K with hK'
  have hK'c : IsCompact K' := hKc.cthickening
  have hcK : IsCompact (c ∩ K') := P292.compact_part h.arcs.closed hK'c hr₀Ω
  have hcK0 : volume (c ∩ K') = 0 := measure_mono_null (inter_subset_inter_right _ hr₀Ω) h.area
  set f : ℂ → ℝ≥0∞ := (Ω \ c).indicator (fun w => ‖deriv S w‖ₑ) with hf
  have hfm : Measurable f := (measurable_deriv S).enorm.indicator h.arcs.closed.measurableSet
  set N : ℝ → Set ℂ := fun ε => K' ∩ cthickening (3 * ε) (c ∩ K') with hN
  have hNm : ∀ ε, MeasurableSet (N ε) := fun ε => hK'c.measurableSet.inter isClosed_cthickening.measurableSet
  -- the first terms
  have hA : Tendsto (fun ε : ℝ => ∫⁻ w in N ε, f w) (𝓝[>] 0) (𝓝 0) := by
    have e1 : Tendsto (fun ε : ℝ => volume (cthickening (3 * ε) (c ∩ K'))) (𝓝[>] 0) (𝓝 0) := by
      have h1 := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure ℂ)) hcK
      rw [hcK0] at h1
      have h2 : Tendsto (fun ε : ℝ => 3 * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => 3 * ε) (𝓝 0) (𝓝 (3 * 0)) := tendsto_id.const_mul 3
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h1.comp h2
    have e2 : Tendsto (fun ε : ℝ => (volume.restrict K') (cthickening (3 * ε) (c ∩ K'))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e1 (fun _ => zero_le)
        fun ε => Measure.restrict_le_self _
    have e3 := tendsto_setLIntegral_zero (μ := volume.restrict K') (lintegral_deriv_ne_top h hr₀Ω hK'c) e2
    refine e3.congr fun ε => ?_
    rw [Measure.restrict_restrict isClosed_cthickening.measurableSet, inter_comm]
  have hB : Tendsto (fun ε : ℝ => ε * (C * ε ^ (1 - p))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_rpow_zero (s := 2 - p) (by linarith)).const_mul C
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [show 2 - p = 1 + (1 - p) by ring, Real.rpow_add hε, Real.rpow_one]; ring
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (4 * Real.pi) * (∫⁻ w in N ε, f w) +
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (ε * (C * ε ^ (1 - p)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hA (Or.inr (ENNReal.ofReal_ne_top (r := 4 * Real.pi)))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hB) (Or.inr (ENNReal.ofReal_ne_top (r := 4 * Real.pi)))
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hgrid, Ioo_mem_nhdsGT (show 0 < r₀ / 2 by positivity)] with ε hg hε'
  obtain ⟨𝓔, hcov, hsum⟩ := hg
  have hε : 0 < ε := hε'.1
  have hbK : ∀ z ∈ K, ball z (2 * ε) ⊆ K' := fun z hz =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hε'.2]))).trans
      (closedBall_subset_cthickening hz r₀)
  set G := {z ∈ K | (c ∩ ball z ε).Nonempty} with hGdef
  have hGm : MeasurableSet G := by
    have : G = K ∩ thickening ε c := by
      ext z
      simp only [hGdef, mem_ofPred_eq, mem_inter_iff, mem_thickening_iff, Set.Nonempty, mem_ball, dist_comm]
    rw [this]
    exact hKc.measurableSet.inter isOpen_thickening.measurableSet
  have hGN : ∀ z ∈ G, ball z (2 * ε) ⊆ N ε := by
    rintro z ⟨hz, x, hxc, hxz⟩ w hw
    refine ⟨hbK z hz hw, mem_cthickening_of_dist_le w x _ _ ⟨hxc, hbK z hz (ball_subset_ball (by linarith) hxz)⟩ ?_⟩
    linarith [dist_triangle_right w x z, mem_ball.1 hw, mem_ball.1 hxz]
  set T : ℤ × ℤ → ℝ≥0∞ := fun k => ∑ e ∈ 𝓔 k, ediam (S '' e) with hT
  have hcm := measurable_cell ε
  have hTm : Measurable fun z => T (cell ε z) := (measurable_of_countable T).comp hcm
  -- the cells
  have hfin : (cell ε '' K).Finite := by
    obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
    refine (Set.finite_Icc ((⌊-M / ε⌋, ⌊-M / ε⌋) : ℤ × ℤ) (⌊M / ε⌋, ⌊M / ε⌋)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans (hM z hz))
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans (hM z hz))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hε.le) <;>
      first | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2
  set I := hfin.toFinset with hI
  have hIK : ∀ k ∈ I, ∃ z ∈ K, cell ε z = k := fun k hk => hfin.mem_toFinset.1 hk
  have hcells : ∫⁻ z in G, T (cell ε z) ≤ ENNReal.ofReal (4 * Real.pi * ε ^ 2) * ENNReal.ofReal (C * ε ^ (1 - p)) := by
    calc ∫⁻ z in G, T (cell ε z) ≤ ∫⁻ z in ⋃ k ∈ I, cell ε ⁻¹' {k}, T (cell ε z) :=
          lintegral_mono_set fun z hz => mem_iUnion₂.2 ⟨_, hfin.mem_toFinset.2 ⟨z, hz.1, rfl⟩, rfl⟩
      _ ≤ ∑ k ∈ I, ∫⁻ z in cell ε ⁻¹' {k}, T (cell ε z) := by
          rw [← lintegral_finsetSum_measure]
          refine lintegral_mono' ?_ le_rfl
          rw [← Measure.sum_coe_finset]
          exact (Measure.restrict_biUnion_le (I.countable_toSet))
      _ ≤ ∑ k ∈ I, ENNReal.ofReal (4 * Real.pi * ε ^ 2) * T k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : ∫⁻ z in cell ε ⁻¹' {k}, T (cell ε z) = ∫⁻ _ in cell ε ⁻¹' {k}, T k :=
            setLIntegral_congr_fun (hcm (measurableSet_singleton k)) fun z hz => by
              rw [show cell ε z = k from hz]
          rw [h1, setLIntegral_const, mul_comm]
          gcongr
          have h2 : cell ε ⁻¹' {k} ⊆ ball (pt ε k) (2 * ε) := by
            intro z hz
            have h3 := dist_cell hε z
            rw [show cell ε z = k from hz] at h3
            exact h3
          refine (measure_mono h2).trans (le_of_eq ?_)
          rw [P294.volume_ball_eq _ (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          gcongr
          exact hsum I hIK
  have hpt : ∀ z ∈ G, ENNReal.ofReal ε * ediam (S '' ball z ε) ≤
      (∫⁻ w in ball z (2 * ε), f w) + ENNReal.ofReal ε * T (cell ε z) := fun z hz =>
    disk_le h.cont h.inj h.arcs.closed h.hol hε ((hbK z hz.1).trans hr₀Ω) (𝓔 (cell ε z)) (fun e => e) (hcov z hz.1)
  have hint : ENNReal.ofReal ε * ∫⁻ z in G, ediam (S '' ball z ε) ≤
      ENNReal.ofReal (4 * Real.pi * ε ^ 2) * (∫⁻ w in N ε, f w) +
        ENNReal.ofReal ε * (ENNReal.ofReal (4 * Real.pi * ε ^ 2) * ENNReal.ofReal (C * ε ^ (1 - p))) := by
    calc _ = ∫⁻ z in G, ENNReal.ofReal ε * ediam (S '' ball z ε) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ z in G, ((∫⁻ w in ball z (2 * ε), f w) + ENNReal.ofReal ε * T (cell ε z)) := setLIntegral_mono' hGm hpt
      _ = (∫⁻ z in G, ∫⁻ w in ball z (2 * ε), f w) + ENNReal.ofReal ε * ∫⁻ z in G, T (cell ε z) := by
          rw [lintegral_add_right _ (hTm.const_mul _), lintegral_const_mul _ hTm]
      _ ≤ _ := by
          refine add_le_add ((tonelli_le hfm hGm (hNm ε) (by positivity) hGN).trans (le_of_eq ?_)) (by gcongr)
          congr 2; ring
  -- division by the square of `ε`
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hsq : ENNReal.ofReal (4 * Real.pi * ε ^ 2) = ENNReal.ofReal ε * (ENNReal.ofReal ε * ENNReal.ofReal (4 * Real.pi)) := by
    rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul hε.le]; congr 1; ring
  have hinv : (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal ε = 1 := ENNReal.inv_mul_cancel hε0 ENNReal.ofReal_ne_top
  set J := ∫⁻ z in G, ediam (S '' ball z ε) with hJ
  set A := ∫⁻ w in N ε, f w with hAdef
  have h5 : ENNReal.ofReal ε * J ≤ ENNReal.ofReal ε * (ENNReal.ofReal ε * (ENNReal.ofReal (4 * Real.pi) * A +
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (ε * (C * ε ^ (1 - p))))) := by
    refine hint.trans (le_of_eq ?_)
    rw [hsq, ENNReal.ofReal_mul hε.le]; ring
  have h6 : J ≤ ENNReal.ofReal ε * (ENNReal.ofReal (4 * Real.pi) * A +
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (ε * (C * ε ^ (1 - p)))) :=
    (ENNReal.mul_le_mul_iff_right hε0 ENNReal.ofReal_ne_top).1 h5
  calc (ENNReal.ofReal ε)⁻¹ * J ≤ (ENNReal.ofReal ε)⁻¹ * (ENNReal.ofReal ε * (ENNReal.ofReal (4 * Real.pi) * A +
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (ε * (C * ε ^ (1 - p))))) := by gcongr
    _ = _ := by rw [← mul_assoc, hinv, one_mul]

end CriticalFK.P302
