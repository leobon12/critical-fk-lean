import CriticalFK.P851Rep
import CriticalFK.P851Area
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! P851: the two bounds for functions of the field and of the area, below 2 and in the limit along an ultrafilter on which the constant converges. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P851
open S49 P604

variable {l γ m : ℝ} {n : ℕ} {φ : Fin n → Test pWin} {f : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ}

/-- A function of the field and of the area. -/
def fg (γ : ℝ) (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ) (h : PField) : ℝ≥0∞ :=
  ENNReal.ofReal (f (fun i => h (φ i)) * g (mass γ h).toReal)

theorem fg_eq (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h : PField) : fg γ φ f g h = tst φ f h * ENNReal.ofReal (g (mass γ h).toReal) :=
  ENNReal.ofReal_mul (h01 _).1

theorem fg_meas (hγ : γ ≠ 2) (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : Continuous g) : Measurable (fg γ φ f g) := by
  rw [show fg γ φ f g = fun h => tst φ f h * ENNReal.ofReal (g (mass γ h).toReal) from funext (fg_eq h01)]
  exact (tst_meas hf).mul (hg.measurable.comp (meas_mass hγ).ennreal_toReal).ennreal_ofReal

theorem split (m : ℝ) (hm : 0 ≤ m) (F : ℝ → ℝ≥0∞) : ∫⁻ M in Ioi (0 : ℝ), F M = (∫⁻ M in Ioc 0 m, F M) + ∫⁻ M in Ioi m, F M := by
  rw [← Ioc_union_Ioi_eq_Ioi hm]
  exact lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)

theorem exp_tail {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (m : ℝ) :
    ∫⁻ M in Ioi m, ENNReal.ofReal (C * Real.exp (-(c * M))) = ENNReal.ofReal (C * (Real.exp (-(c * m)) / c)) := by
  have h1 : IntegrableOn (fun M : ℝ => C * Real.exp (-c * M)) (Ioi m) := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) m).const_mul C
  have e : ∀ M : ℝ, -(c * M) = -c * M := fun M => by ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun M => by positivity), integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hc)]
  congr 2
  rw [neg_div_neg_eq]

/-- **Upper bound below 2.** -/
theorem up_below (hγ : S04.Subcritical γ) (hb : AEMeasurable (below γ l) polarLaw) (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg : Continuous g) (g01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) {V q C : ℝ} (hV : 0 < V) (hq : 0 < q) (hC : 0 < C) (hs : ∀ v, g v ≠ 0 → 0 < v ∧ v ≤ V)
    (ht : ∀ M : ℝ, 0 < M → sect γ {x | mass γ (bl γ l (x, M)) ≤ ENNReal.ofReal V} ≤ ENNReal.ofReal (C * V ^ q * Real.exp (-(q * γ * M)))) (hm : 0 ≤ m) :
    ∫⁻ h, fg γ φ f g h ∂belowLaw γ l ≤ Jb γ l m φ f + ENNReal.ofReal (C * V ^ q * (Real.exp (-(q * γ * m)) / (q * γ))) := by
  have g0 : 0 < γ := (Real.sqrt_nonneg _).trans_lt hγ.1
  rw [rep hγ hb (fg_meas (ne_two hγ) hf h01 hg), split m hm, ← exp_tail (by positivity) (mul_pos hq g0) m]
  refine add_le_add ?_ (setLIntegral_mono' measurableSet_Ioi fun M hM => ?_)
  · unfold Jb
    refine lintegral_mono fun M => mul_le_mul_right (lintegral_mono fun x => ?_) _
    rw [fg_eq h01]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (g01 _).2)
  · have M0 : 0 < M := hm.trans_lt hM
    refine (mul_le_of_le_one_left' (ee_le hγ M0)).trans (le_trans ?_ (ht M M0))
    refine (lintegral_mono (g := indicator {x | mass γ (bl γ l (x, M)) ≤ ENNReal.ofReal V} 1) fun x => ?_).trans (lintegral_indicator_one_le _)
    by_cases h0 : g (mass γ (bl γ l (x, M))).toReal = 0
    · simp [fg, h0]
    · obtain ⟨h1, h2⟩ := hs _ h0
      have ht : mass γ (bl γ l (x, M)) ≠ ⊤ := fun h => by rw [h] at h1; simp at h1
      rw [indicator_of_mem (show x ∈ {x | mass γ (bl γ l (x, M)) ≤ ENNReal.ofReal V} from (ENNReal.le_ofReal_iff_toReal_le ht hV.le).2 h2)]
      exact ENNReal.ofReal_le_one.2 (mul_le_one₀ (h01 _).2 (g01 _).1 (g01 _).2)

/-- **Lower bound below 2.** -/
theorem low_below (hγ : S04.Subcritical γ) (hb : AEMeasurable (below γ l) polarLaw) (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg : Continuous g) {δ : ℝ≥0∞} (hm : 0 ≤ m)
    (ht : ∀ M : ℝ, 0 < M → M ≤ m → sect γ {x | g (mass γ (bl γ l (x, M))).toReal ≠ 1} ≤ δ) :
    Jb γ l m φ f ≤ ∫⁻ h, fg γ φ f g h ∂belowLaw γ l + ENNReal.ofReal m * δ := by
  rw [rep hγ hb (fg_meas (ne_two hγ) hf h01 hg), split m hm]
  refine le_trans ?_ (add_le_add_left (le_add_right le_rfl) _)
  have e : ENNReal.ofReal m * δ = ∫⁻ _ in Ioc 0 m, δ := by simp [mul_comm]
  rw [e, ← lintegral_add_right _ measurable_const]
  refine setLIntegral_mono' measurableSet_Ioc fun M hM => ?_
  set B := {x | g (mass γ (bl γ l (x, M))).toReal ≠ 1} with hB
  have h1 : ∫⁻ x, tst φ f (bl γ l (x, M)) ∂sect γ ≤ ∫⁻ x, fg γ φ f g (bl γ l (x, M)) ∂sect γ + δ := by
    calc _ ≤ ∫⁻ x, (fg γ φ f g (bl γ l (x, M)) + indicator (toMeasurable (sect γ) B) 1 x) ∂sect γ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ B
          · rw [indicator_of_mem (subset_toMeasurable _ _ hx)]
            exact (tst_le h01 _).trans le_add_self
          · have : g (mass γ (bl γ l (x, M))).toReal = 1 := not_not.1 hx
            refine le_add_right ?_
            rw [fg_eq h01, this, ENNReal.ofReal_one, mul_one]
      _ = ∫⁻ x, fg γ φ f g (bl γ l (x, M)) ∂sect γ + sect γ B := by
          rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_toMeasurable _ _)), lintegral_indicator_one (measurableSet_toMeasurable _ _),
            measure_toMeasurable]
      _ ≤ _ := by gcongr; exact ht M hM.1 hM.2
  calc _ ≤ ee γ M * (∫⁻ x, fg γ φ f g (bl γ l (x, M)) ∂sect γ + δ) := by gcongr
    _ = ee γ M * ∫⁻ x, fg γ φ f g (bl γ l (x, M)) ∂sect γ + ee γ M * δ := mul_add _ _ _
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_left' (ee_le hγ hM.1)

/-- **The plateau function is 1 up to a small mass**, uniformly in the height. -/
theorem plateau (hT : Tails) (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) : ∃ s A : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < A ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ M V : ℝ, 0 < M →
    A * Real.exp (2 * M) ≤ V → sect γ {x | pl s V (mass γ (bl γ l (x, M))).toReal ≠ 1} ≤ ENNReal.ofReal ε := by
  obtain ⟨h1, q, C, hq, hC, h2⟩ := hT.2 l hl
  obtain ⟨A, hA, h1⟩ := h1 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
  obtain ⟨s, hs, hs1, hsq⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ C * s ^ q ≤ ε / 2 := by
    have h0 : 0 < ε / 2 / C := by positivity
    have h3 : 0 < (ε / 2 / C) ^ q⁻¹ := Real.rpow_pos_of_pos h0 _
    refine ⟨min 1 ((ε / 2 / C) ^ q⁻¹), lt_min one_pos h3, min_le_left _ _, ?_⟩
    calc _ ≤ C * ((ε / 2 / C) ^ q⁻¹) ^ q := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by rw [Real.rpow_inv_rpow h0.le hq.ne']; field_simp
  refine ⟨s, A, hs, hs1, hA, ?_⟩
  filter_upwards [h1, h2, sub_ev] with γ h1 h2 hγ M V hM hV
  have g0 : 0 < γ := (Real.sqrt_nonneg _).trans_lt hγ.1
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hle : A * Real.exp (γ * M) ≤ V := le_trans (by gcongr; exact hγ.2.le) hV
  have e : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [e]
  refine (measure_mono (t := {x | ENNReal.ofReal (A * Real.exp (γ * M)) < mass γ (bl γ l (x, M))} ∪
    {x | mass γ (bl γ l (x, M)) ≤ ENNReal.ofReal s}) fun x hx => ?_).trans ((measure_union_le _ _).trans (add_le_add (h1 M hM) ((h2 M s hM hs).trans ?_)))
  · by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hn
    have ht : mass γ (bl γ l (x, M)) ≠ ⊤ := (hn.1.trans_lt ENNReal.ofReal_lt_top).ne
    exact hx (pl_one hs hV0 ((ENNReal.ofReal_lt_iff_lt_toReal hs.le ht).1 hn.2).le (ENNReal.toReal_le_of_le_ofReal hV0.le (hn.1.trans (ENNReal.ofReal_le_ofReal hle))))
  · refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)).trans hsq)
    have := mul_pos (mul_pos hq g0) hM
    linarith

/-- The value at 2 of the part `M ≤ m`, for the function 1. -/
theorem J2_one (l : ℝ) : J2 l m (Fin.elim0 : Fin 0 → Test pWin) (fun _ => 1) = ENNReal.ofReal m := by
  unfold J2 tst; simp

end CriticalFK.P851
