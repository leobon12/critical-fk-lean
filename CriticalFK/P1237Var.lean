import CriticalFK.P201Limit
import CriticalFK.P201Good

/-! P1237: the Green variance is bounded by the mean square on the window, and tests are cut
off inside a window by countably many cut-offs with small loss of variance. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint QuantumZipper LQGMetric
namespace CriticalFK.P1237
open P201

variable {U : Window}

theorem int_sq (φ : Test U) : Integrable fun z => φ z ^ 2 :=
  sq_int φ.continuous φ.hasCompactSupport

/-- The cut-offs, inside each finite union of the basis. -/
def chi (σ : Finset ℕ) : ℕ → ℂ → ℝ := (exists_cut (fu σ)).choose

theorem chi_cut (σ : Finset ℕ) : Cut (fu σ) (chi σ) := (exists_cut (fu σ)).choose_spec

/-- The test cut off inside `fu σ`. -/
def cutT (p : Finset ℕ × ℕ) (φ : Test U) : Test U := mulT (chi p.1 p.2) ((chi_cut p.1).smooth p.2) φ

theorem cutT_supp (p : Finset ℕ × ℕ) (φ : Test U) : tsupport (cutT p φ) ⊆ (fu p.1 : Set ℂ) :=
  (tsupport_mul_subset_left).trans ((chi_cut p.1).supp p.2)

theorem cutT_sub (p : Finset ℕ × ℕ) (φ : Test U) : tsupport (cutT p φ) ⊆ tsupport φ :=
  tsupport_mul_subset_right

/-- Small loss of variance. -/
theorem exists_cutT (hU : Bornology.IsBounded (points U)) {W : Window} (hW : W ≤ U)
    (φ : Test U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Finset ℕ × ℕ, (fu p.1 : Set ℂ) ⊆ points W ∧
      gv (points W) (φ - cutT p φ) ≤ δ := by
  obtain ⟨C, hC, hg⟩ := gv_le_l2 hU
  obtain ⟨s, hs, hsW, hsu⟩ := exists_fu W
  have hWm := W.isOpen.measurableSet
  have hsm : ∀ k, MeasurableSet ((W : Set ℂ) \ fu (s k)) := fun k =>
    hWm.diff (fu (s k)).isOpen.measurableSet
  have l1 : Tendsto (fun k => ∫ z in (W : Set ℂ) \ fu (s k), φ z ^ 2) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := volume) (f := fun z => φ z ^ 2) hsm
      (fun i j hij => sdiff_subset_sdiff_right (hs hij)) ⟨0, (int_sq φ).integrableOn⟩
    have e : ⋂ k, (W : Set ℂ) \ fu (s k) = ∅ := by
      rw [← sdiff_iUnion, hsu, sdiff_self]
    rwa [e, setIntegral_empty] at h
  have hδ' : 0 < δ / C := by positivity
  obtain ⟨k, hk⟩ := (l1.eventually (gt_mem_nhds hδ')).exists
  have l2 : Tendsto (fun j => ∫ z in (W : Set ℂ), (φ - cutT (s k, j) φ : Test U) z ^ 2) atTop
      (𝓝 (∫ z in (W : Set ℂ), ((W : Set ℂ) \ fu (s k)).indicator (fun z => φ z ^ 2) z)) := by
    have hc := chi_cut (s k)
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun j => (int_sq _).aestronglyMeasurable.restrict) (int_sq φ).integrableOn
      (fun j => ae_of_all _ fun z => ?_) ((ae_restrict_iff' hWm).2 (ae_of_all _ fun z hz => ?_))
    · have e : (φ - cutT (s k, j) φ : Test U) z = (1 - chi (s k) j z) * φ z := by
        change φ z - chi (s k) j z * φ z = _
        ring
      rw [e, mul_pow, Real.norm_of_nonneg (by positivity)]
      have h0 := hc.nonneg j z
      have h1 := hc.le_one j z
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
    · by_cases hzk : z ∈ (fu (s k) : Set ℂ)
      · rw [indicator_of_notMem fun h => h.2 hzk]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hc.event z hzk] with j hj
        change 0 = (φ z - chi (s k) j z * φ z) ^ 2
        rw [hj]; ring
      · rw [indicator_of_mem (show z ∈ (W : Set ℂ) \ fu (s k) from ⟨hz, hzk⟩)]
        refine tendsto_const_nhds.congr fun j => ?_
        have h0 : chi (s k) j z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hzk (hc.supp j h)
        change _ = (φ z - chi (s k) j z * φ z) ^ 2
        rw [h0]; ring
  rw [setIntegral_indicator (hsm k), inter_eq_right.2 sdiff_subset] at l2
  obtain ⟨j, hj⟩ := (l2.eventually (gt_mem_nhds hk)).exists
  refine ⟨(s k, j), hsW k, (hg W hW _).trans ?_⟩
  calc _ ≤ C * (δ / C) := by gcongr
    _ = δ := by field_simp

end CriticalFK.P1237
