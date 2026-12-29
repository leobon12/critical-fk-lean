import CriticalFK.S19DefsAnalysis
import LQGMetric.LFPP.PathAnalytic
import Mathlib.MeasureTheory.Function.Jacobian

/-! P386: a crossing of the unit square has length at least one half outside
the vertical strips above the cold boxes, however often it visits them. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P386
open S19 SupercriticalLQGUniqueness

/-- The real projection of the part of a path over a measurable set of times
is at most as long as that part. -/
theorem image_re_le {P : ℝ → ℂ} {z w : ℂ} (hP : LQGMetric.IsPiecewiseC1Path P z w)
    {T : Set ℝ} (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) :
    volume ((fun s => (P s).re) '' T) ≤ ∫⁻ s in T, ENNReal.ofReal ‖deriv P s‖ := by
  obtain ⟨k, t, _, ht0, htk, hC⟩ := hP.piecewise
  have hN : (insert (0 : ℝ) (insert 1 (range t))).Countable :=
    (((finite_range t).insert 1).insert 0).countable
  set N := insert (0 : ℝ) (insert 1 (range t))
  have hd : ∀ s ∈ T \ N, HasDerivAt (fun s => (P s).re) (deriv P s).re s := by
    intro s hs
    have h0 : s ≠ 0 := fun h => hs.2 (by simp [N, h])
    have h1 : s ≠ 1 := fun h => hs.2 (by simp [N, h])
    have h2 : s ∉ range t := fun h => hs.2 (mem_insert_of_mem _ (mem_insert_of_mem _ h))
    have hI := hT1 hs.1
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (LQGDimension.TreeIneqJ42.hasDerivAt_of_piece ht0 htk hC
        ⟨lt_of_le_of_ne hI.1 h0.symm, lt_of_le_of_ne hI.2 h1⟩ h2)
  have hm : MeasurableSet (T \ N) := hT.diff hN.measurableSet
  have h1 := addHaar_image_le_lintegral_abs_det_fderiv volume hm
    (fun s hs => (hd s hs).hasFDerivAt.hasFDerivWithinAt)
  calc volume ((fun s => (P s).re) '' T)
      ≤ volume ((fun s => (P s).re) '' (T \ N) ∪ (fun s => (P s).re) '' N) := by
        refine measure_mono ?_
        rw [← image_union]
        exact image_mono fun s hs => by by_cases h : s ∈ N <;> simp [hs, h]
    _ ≤ volume ((fun s => (P s).re) '' (T \ N)) + 0 := by
        refine (measure_union_le _ _).trans_eq ?_
        rw [(hN.image _).measure_zero]
    _ ≤ ∫⁻ s in T \ N, ENNReal.ofReal ‖deriv P s‖ := by
        rw [add_zero]
        refine h1.trans (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_)
        simpa using Complex.abs_re_le_norm (deriv P s)
    _ ≤ _ := lintegral_mono_set sdiff_subset

/-- The cold indices used by `coldCount`. -/
def coldSet (ε t : ℝ) (φ : C(ℂ, ℝ)) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1) ×ˢ Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1)).filter
    fun ij => ∃ z ∈ heatBox ε ij.1 ij.2, φ z < -t * Real.log ε⁻¹

theorem coldSet_card (ε t : ℝ) (φ : C(ℂ, ℝ)) : (coldSet ε t φ).card = coldCount ε t φ := rfl

theorem index_mem {ε x : ℝ} (hε : 0 < ε) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ⌊x / ε⌋ ∈ Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1) ∧
      ε * ⌊x / ε⌋ ≤ x ∧ x ≤ ε * (⌊x / ε⌋ + 1) := by
  refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · have : (0 : ℤ) ≤ ⌊x / ε⌋ := Int.floor_nonneg.2 (by positivity)
    omega
  · have h2 : (⌊x / ε⌋ : ℝ) ≤ (⌈ε⁻¹⌉ : ℝ) := by
      refine (Int.floor_le _).trans (le_trans ?_ (Int.le_ceil _))
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) h1
    have : ⌊x / ε⌋ ≤ ⌈ε⁻¹⌉ := by exact_mod_cast h2
    omega
  · have := Int.floor_le (x / ε)
    rw [le_div_iff₀ hε] at this
    linarith
  · have := (Int.lt_floor_add_one (x / ε)).le
    rw [div_le_iff₀ hε] at this
    linarith

/-- If the cold boxes have total width at most one half, every crossing costs at
least `ε ^ (t ξ) / 2`. -/
theorem crossing_lower {ε t ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) (φ : C(ℂ, ℝ))
    (hc : ε * coldCount ε t φ ≤ 1 / 2) :
    ENNReal.ofReal (ε ^ (t * ξ) / 2) ≤ lfppCrossingLength ξ φ := by
  unfold lfppCrossingLength
  refine le_iInf fun P => le_iInf fun hP => ?_
  obtain ⟨hC, hl, hr, hsq⟩ := hP
  set c := -t * Real.log ε⁻¹
  let T : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | c ≤ φ (P s)}
  let B : Set ℝ := ⋃ ij ∈ coldSet ε t φ, Icc (ε * ij.1) (ε * (ij.1 + 1))
  have hcont : ContinuousOn (fun s => φ (P s)) (Icc 0 1) :=
    φ.continuous.comp_continuousOn hC.continuousOn
  have hT : MeasurableSet T :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
  have hB : volume B ≤ ENNReal.ofReal (1 / 2) := by
    calc volume B ≤ ∑ ij ∈ coldSet ε t φ, volume (Icc (ε * ij.1) (ε * (ij.1 + 1))) :=
          measure_biUnion_finset_le _ _
      _ = ∑ ij ∈ coldSet ε t φ, ENNReal.ofReal ε := by
          refine Finset.sum_congr rfl fun ij _ => ?_
          rw [Real.volume_Icc]
          congr 1
          ring
      _ = ENNReal.ofReal (ε * coldCount ε t φ) := by
          rw [Finset.sum_const, coldSet_card, nsmul_eq_mul, mul_comm ε,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hc
  have hcover : Icc (0 : ℝ) 1 ⊆ (fun s => (P s).re) '' T ∪ B := by
    intro x hx
    have hre : ContinuousOn (fun s => (P s).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn hC.continuousOn
    obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc zero_le_one hre
      (show x ∈ Icc (P 0).re (P 1).re by rw [hl.1, hr.1]; exact hx)
    by_cases h : c ≤ φ (P s)
    · exact Or.inl ⟨s, ⟨hs, h⟩, hsx⟩
    · right
      have hU : 0 ≤ (P s).re ∧ (P s).re ≤ 1 ∧ 0 ≤ (P s).im ∧ (P s).im ≤ 1 := by
        simpa [unitSquare, and_assoc] using hsq s hs
      have h1 := index_mem hε hU.1 hU.2.1
      have h2 := index_mem hε hU.2.2.1 hU.2.2.2
      refine mem_iUnion₂.2 ⟨(⌊(P s).re / ε⌋, ⌊(P s).im / ε⌋), ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, h2.1⟩, P s,
          ⟨h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩, not_le.1 h⟩
      · rw [← hsx]
        exact ⟨h1.2.1, h1.2.2⟩
  have hhalf : ENNReal.ofReal (1 / 2) ≤ ∫⁻ s in T, ENNReal.ofReal ‖deriv P s‖ := by
    refine le_trans ?_ (image_re_le hC hT fun s hs => hs.1)
    have h1 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        volume ((fun s => (P s).re) '' T) + ENNReal.ofReal (1 / 2) := by
      calc _ = volume (Icc (0 : ℝ) 1) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), Real.volume_Icc]; norm_num
        _ ≤ _ := (measure_mono hcover).trans (measure_union_le _ _)
        _ ≤ _ := add_le_add le_rfl hB
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hexp : ε ^ (t * ξ) = Real.exp (ξ * c) := by
    rw [Real.rpow_def_of_pos hε]
    simp only [c, Real.log_inv]
    ring_nf
  calc ENNReal.ofReal (ε ^ (t * ξ) / 2)
      = ENNReal.ofReal (Real.exp (ξ * c)) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp]; ring_nf
    _ ≤ ENNReal.ofReal (Real.exp (ξ * c)) * ∫⁻ s in T, ENNReal.ofReal ‖deriv P s‖ :=
        mul_le_mul_right hhalf _
    _ = ∫⁻ s in T, ENNReal.ofReal (Real.exp (ξ * c)) * ENNReal.ofReal ‖deriv P s‖ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in T, ENNReal.ofReal (Real.exp (ξ * φ (P s)) * ‖deriv P s‖) := by
        refine setLIntegral_mono' hT fun s hs => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hξ.le)) (norm_nonneg _))
    _ ≤ _ := lintegral_mono_set fun s hs => hs.1

end CriticalFK.P386
