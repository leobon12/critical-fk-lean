import CriticalFK.P1491Use
import CriticalFK.P1491Goals

/-! P1491, law of the disk in use, last part: `InnerLaw` from the regularity of the step of the disk in use. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 S03 P579 P503 P578 P1498

/-- The constants. -/
theorem law_constants {a C u r P : ℝ} (ha : 0 < a) (hC : 0 < C) (hu : 0 < u) (hr : 0 < r) (hP : 0 < P) (Λ : ℝ≥0∞) :
    ENNReal.ofReal (2 / a * r) * (ENNReal.ofReal (C / (r * P)) * (ENNReal.ofReal ((u + 1) * P) * Λ)) = ENNReal.ofReal (2 / a * C * (u + 1)) * Λ := by
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem law_bound {a C u r P : ℝ} (ha : 0 < a) (hC : 0 < C) (hu : 0 < u) (hr : 0 < r) (hP : 0 < P) (Λ W : ℝ≥0∞) {n k : ℕ}
    (hN : (n:ℝ) ≤ 2 / a * r) (hk : (k:ℝ) ≤ (u + 1) * P) (hW : W ≤ k * Λ) :
    (n:ℝ≥0∞) * (ENNReal.ofReal (C / (r * P)) * W) ≤ ENNReal.ofReal (2 / a * C * (u + 1)) * Λ := by
  rw [← law_constants ha hC hu hr hP Λ]
  have h1 : (n:ℝ≥0∞) ≤ ENNReal.ofReal (2 / a * r) := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hN
  have h2 : (k:ℝ≥0∞) ≤ ENNReal.ofReal ((u + 1) * P) := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hk
  exact mul_le_mul' h1 (mul_le_mul' le_rfl (hW.trans (mul_le_mul' h2 le_rfl)))

/-- The sum over the window of perimeters against the targeted law. -/
theorem window_sum (e : PassageCase) (δ' : TargetedDesign) {a P r : ℝ} (ha : 0 < a) (hP0 : 0 < P) (h1 : (δ'.lower : ℝ) ≤ a)
    (h2 : 1 / a ≤ (δ'.upper : ℝ)) (S : Set TargetedSample) :
    ∑ k ∈ win a P, ∫⁻ D, share' S ⟨k,D⟩ ∂criticalDisk k ≤
      ((Finset.Icc ⌈(δ'.lower : ℝ)*P⌉₊ ⌊(δ'.upper : ℝ)*P⌋₊).card : ℝ≥0∞) * targetedLaw e δ' r P S := by
  set I := Finset.Icc ⌈(δ'.lower : ℝ)*P⌉₊ ⌊(δ'.upper : ℝ)*P⌋₊ with hI
  have hsub : win a P ⊆ I := by
    intro k hk
    obtain ⟨k1, k2⟩ := (mem_win ha hP0).1 hk
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (le_trans (by gcongr) k1), Nat.le_floor (k2.trans ?_)⟩
    calc P / a = 1/a * P := by ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum_of_subset hsub).trans ((Finset.sum_le_sum fun k _ => share_le e δ' r S k).trans ?_)
  rw [P1490.targeted_apply, P1490.uniform_integral, ← hI, ← mul_assoc]
  rcases Nat.eq_zero_or_pos I.card with hc | hc
  · rw [Finset.card_eq_zero.1 hc]; simp
  · rw [ENNReal.mul_inv_cancel (by exact_mod_cast hc.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- **Upper bound for the law of the disk in use with its inner exploration.** -/
theorem fine_law (red : Bool) (e : PassageCase) (δ δ' : TargetedDesign) {a : ℝ} (ha : 0 < a) (h1 : (δ'.lower : ℝ) ≤ a)
    (h2 : 1 / a ≤ (δ'.upper : ℝ)) : ∃ C : ℝ≥0, ∀ᶠ r : ℝ in atTop, ∀ S : Set TargetedSample,
      pairedLaw red e δ r (unitPerimeter r) (Prod.snd ⁻¹' {y : TargetedSample | Fine e a r y ∧ ∀ y', IsCore e r y y' → y' ∈ S}) ≤
        C * targetedLaw e δ' r (unitPerimeter r) S := by
  obtain ⟨C₀, h0⟩ := ordinary_fill
  obtain ⟨C, hC, hK⟩ := step_big ha
  have hu : (0:ℝ) < δ'.upper := lt_of_lt_of_le (by positivity) h2
  refine ⟨C₀ * (2 / a * C * (δ'.upper + 1)).toNNReal, ?_⟩
  filter_upwards [P1490.tendsto_dyadic.eventually h0, hK, eventually_ge_atTop (max a 1), P579.tendsto_unitPerimeter.eventually_ge_atTop 1]
    with r g0 g1 g2 g3 S
  have hr : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans g2)
  have hra : a ≤ r := (le_max_left _ _).trans g2
  have hP0 : 0 < unitPerimeter r := by linarith
  rw [P1490.paired_snd, ENNReal.coe_mul, mul_assoc]
  refine (g0 red (fun T => H19.inner e δ r T {y | Fine e a r y ∧ ∀ y', IsCore e r y y' → y' ∈ S}) (((⌊r/a⌋₊ + 1 : ℕ) : ℝ≥0∞) *
    (ENNReal.ofReal (C / (r * unitPerimeter r)) * ∑ k ∈ win a (unitPerimeter r), ∫⁻ D, share' S ⟨k,D⟩ ∂criticalDisk k)) fun p => ?_).trans ?_
  · exact (lintegral_mono fun D => fine_inner e δ a r S ⟨p,D⟩).trans (gain_le _ (g1 (share' S)) _ p)
  · refine mul_le_mul' le_rfl (law_bound ha hC hu hr hP0 _ _ ?_ ?_ (window_sum e δ' ha hP0 h1 h2 S))
    · have h4 : ((⌊r/a⌋₊ : ℕ) : ℝ) ≤ r / a := Nat.floor_le (by positivity)
      have h5 : 1 ≤ r / a := (one_le_div ha).2 hra
      push_cast
      calc _ ≤ r/a + r/a := by linarith
        _ = _ := by ring
    · have h3 : (Finset.Icc ⌈(δ'.lower : ℝ)*unitPerimeter r⌉₊ ⌊(δ'.upper : ℝ)*unitPerimeter r⌋₊).card ≤ ⌊(δ'.upper : ℝ)*unitPerimeter r⌋₊ + 1 := by
        rw [Nat.card_Icc]; omega
      have h4 : ((⌊(δ'.upper : ℝ)*unitPerimeter r⌋₊ : ℕ) : ℝ) ≤ δ'.upper * unitPerimeter r := Nat.floor_le (by positivity)
      have h5 : ((Finset.Icc ⌈(δ'.lower : ℝ)*unitPerimeter r⌉₊ ⌊(δ'.upper : ℝ)*unitPerimeter r⌋₊).card : ℝ) ≤ ⌊(δ'.upper : ℝ)*unitPerimeter r⌋₊ + 1 := by
        exact_mod_cast h3
      linarith

/-- A design with a wide enough range of perimeters. -/
theorem exists_design {a : ℝ} (ha : 0 < a) : ∃ δ' : TargetedDesign, δ'.Valid ∧ (δ'.lower : ℝ) ≤ a ∧ 1 / a ≤ (δ'.upper : ℝ) := by
  obtain ⟨l, hl0, hla⟩ := exists_rat_btwn ha
  obtain ⟨u, hu0, -⟩ := exists_rat_btwn (show max (1/a) l < max (1/a) l + 1 by linarith)
  have hl0' : 0 < l := by exact_mod_cast hl0
  have hlu : l < u := by exact_mod_cast (le_max_right _ _).trans_lt hu0
  exact ⟨⟨l, u, 1⟩, ⟨hl0', hlu, one_pos⟩, hla.le, (le_max_left _ _).trans hu0.le⟩

/-- `InnerLaw` from tightness of `Fine`. -/
theorem inner_law_of (hF : ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → e.hasHelper = true → δ.Valid →
    ∀ η : ℝ≥0, 0 < η → ∃ a > 0, ∀ᶠ r : ℝ in atTop,
      pairedLaw red e δ r (unitPerimeter r) {w | Tested e r (unitPerimeter r) w.2 ∧ ¬ Fine e a r w.2} ≤ η) : InnerLaw := by
  intro red d e δ he hh hδ η hη
  obtain ⟨a, ha, h1⟩ := hF red d e δ he hh hδ η hη
  obtain ⟨δ', hδ', k1, k2⟩ := exists_design ha
  obtain ⟨C, h2⟩ := fine_law red e δ δ' ha k1 k2
  refine ⟨δ', hδ', C, ?_⟩
  filter_upwards [h1, h2] with r g1 g2 S
  refine (measure_mono (t := (Prod.snd ⁻¹' {y : TargetedSample | Fine e a r y ∧ ∀ y', IsCore e r y y' → y' ∈ S}) ∪
    {w | Tested e r (unitPerimeter r) w.2 ∧ ¬ Fine e a r w.2}) fun w hw => ?_).trans ((measure_union_le _ _).trans (add_le_add (g2 S) g1))
  by_cases hf : Fine e a r w.2
  · exact .inl ⟨hf, hw.2⟩
  · exact .inr ⟨hw.1, hf⟩

end CriticalFK.P1491
