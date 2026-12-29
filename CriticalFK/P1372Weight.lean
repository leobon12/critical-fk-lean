import CriticalFK.P1317Average
import CriticalFK.P1187Side

/-! P1372: a bounded error which vanishes at the boundary of the cell has a vanishing
normalized weighted average, because the weighted disc has infinite mass. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1372
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
open P25 P25.Disc P1317

theorem mass_steps (n : ℕ) : (n : ℝ≥0∞) * ENNReal.ofReal (1 / 8) ≤
    mass (ball 0 (1 - (1 / 2) ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ (mass_step n)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih le_rfl

theorem weight_large {B : ℝ≥0∞} (hB : B ≠ ⊤) : ∀ᶠ j in atTop, B ≤ weight j := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal (1 / 8)) (by simp) hB
  have h1 : (1 : ℝ) - (1 / 2) ^ n < 1 := by
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  filter_upwards [rn_ev h1] with j hj
  exact hn.le.trans ((mass_steps n).trans (mass_mono (ball_subset_ball hj.le)))

/-- On a compact part of the cell the weights stay bounded up to the full disc. -/
theorem weight_compact {S : Set ℂ} (hS : IsOpen (H \ S)) {z : ℂ}
    (hs : ∀ y ∈ H \ S, IsSimplyConnected (connectedComponentIn (H \ S) y))
    {L : Set ℂ} (hL : IsCompact L) (hLS : L ⊆ H \ S) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ ρ < 1, ∫⁻ y in L, W ρ S z y ≤ B := by
  by_cases hz : z ∈ H \ S
  swap
  · exact ⟨0, by simp, fun ρ _ => by simp [W_zero hz]⟩
  obtain ⟨φ, f, hV⟩ := cell_of hS hz (hs z hz)
  set V := connectedComponentIn (H \ S) z with hVd
  have hK : IsCompact (L ∩ V) := by
    have : L ∩ V = L \ ((H \ S) \ V) := by
      ext y
      exact ⟨fun h => ⟨h.1, fun k => k.2 h.2⟩, fun h => ⟨h.1, by_contra fun k => h.2 ⟨hLS h.1, k⟩⟩⟩
    rw [this]
    exact hL.diff (cell_facts hS hVd).1
  have hc : ContinuousOn (fun y => ‖deriv φ y‖ ^ 2 * wt ‖φ y‖) V := by
    refine ((hV.dφ.deriv hV.isOpen).continuousOn.norm.pow 2).mul ?_
    exact (wt_cont le_rfl).comp hV.dφ.continuousOn.norm fun y hy =>
      ⟨norm_nonneg _, mem_ball_zero_iff.1 (hV.mφ hy)⟩
  obtain ⟨D, hD⟩ := hK.bddAbove_image (hc.mono inter_subset_right)
  refine ⟨ENNReal.ofReal D * volume L, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hL.measure_lt_top.ne, fun ρ hρ => ?_⟩
  rw [← setLIntegral_const]
  refine setLIntegral_mono_ae' hL.measurableSet ?_
  have hne : ∀ᵐ y : ℂ, y ≠ z := by rw [ae_iff]; simp
  filter_upwards [hne] with y hy hyL
  rw [W_eq hS hVd hV hρ hy, dens]
  by_cases h : y ∈ V ∩ {y | ‖φ y‖ < ρ}
  · rw [indicator_of_mem h]
    exact ENNReal.ofReal_le_ofReal (hD ⟨y, ⟨hyL, h.1⟩, rfl⟩)
  · rw [indicator_of_notMem h]; exact zero_le

theorem measurable_weight {S : Set ℂ} (hSH : S ⊆ H) (hS : IsOpen (H \ S)) (ρ : ℝ) (z : ℂ) :
    Measurable fun y => W ρ S z y := by
  have h1 : ∀ n, Measurable fun y => densA (dn n) ρ S z y := fun n => by
    have h := measurable_densA (Ω := Unit) (A := fun _ => S) measurable_const
      (fun _ => ⟨hSH, hS⟩) (dn_pos n) ρ z
    exact Measurable.of_uncurry_left (f := fun (_ : Unit) y => densA (dn n) ρ S z y) h (x := ())
  exact Measurable.liminf h1

/-- **The boundary remainder.** -/
theorem remainder {S : Set ℂ} (hSH : S ⊆ H) (hS : IsOpen (H \ S)) {z : ℂ}
    (hs : ∀ y ∈ H \ S, IsSimplyConnected (connectedComponentIn (H \ S) y))
    {R : ℂ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hR : ∀ y, R y ≤ M)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ L : Set ℂ, IsCompact L ∧ L ⊆ H \ S ∧
      ∀ y ∉ L, R y ≤ ENNReal.ofReal ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∫⁻ y, W (rn j) S z y * R y ≤ ENNReal.ofReal ε * weight j := by
  obtain ⟨L, hL, hLS, hRL⟩ := hv (ε / 2) (half_pos hε)
  obtain ⟨B, hB, hWB⟩ := weight_compact hS (z := z) hs hL hLS
  have he : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  filter_upwards [weight_large (B := B * M / ENNReal.ofReal (ε / 2))
    (ENNReal.div_ne_top (ENNReal.mul_ne_top hB hM) he)] with j hj
  have hj' : B * M ≤ ENNReal.ofReal (ε / 2) * weight j := by
    rw [mul_comm (ENNReal.ofReal _)]
    exact (ENNReal.div_le_iff he ENNReal.ofReal_ne_top).1 hj
  calc ∫⁻ y, W (rn j) S z y * R y ≤ ∫⁻ y, (W (rn j) S z y * ENNReal.ofReal (ε / 2) +
        L.indicator (fun y => W (rn j) S z y * M) y) := by
        refine lintegral_mono fun y => ?_
        by_cases h : y ∈ L
        · rw [indicator_of_mem h]
          exact (mul_le_mul_right (hR y) _).trans le_add_self
        · rw [indicator_of_notMem h, add_zero]
          exact mul_le_mul_right (hRL y h) _
    _ ≤ (∫⁻ y, W (rn j) S z y * ENNReal.ofReal (ε / 2)) +
        ∫⁻ y, L.indicator (fun y => W (rn j) S z y * M) y := by
        rw [lintegral_add_left ((measurable_weight hSH hS (rn j) z).mul_const _)]
    _ ≤ ENNReal.ofReal (ε / 2) * weight j + B * M := by
        refine add_le_add ?_ ?_
        · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
          exact mul_le_mul_right (lintegral_W hS hs (rn_lt j)) _
        · rw [lintegral_indicator hL.measurableSet, lintegral_mul_const' _ _ hM]
          exact mul_le_mul_left (hWB _ (rn_lt j)) _
    _ ≤ ENNReal.ofReal (ε / 2) * weight j + ENNReal.ofReal (ε / 2) * weight j :=
        add_le_add le_rfl hj'
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end CriticalFK.P1372
