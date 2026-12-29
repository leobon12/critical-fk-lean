import CriticalFK.P391Bands
import CriticalFK.P391Prefixes
import CriticalFK.P391Exponential

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19

lemma ancestry_event_subset (P A δ : ℝ) (hA : 0 ≤ A) :
    {t | ∃ (a : List ℕ) (k : ℕ), BeforeCrossing P t a ∧
      A * Real.exp (δ * k) < bandVisits P k t a} ⊆
    ⋃ k : ℕ, {t | ∃ b, FirstBandVisit P k (⌊A * Real.exp (δ * k)⌋₊ + 1) t b} := by
  rintro t ⟨a, k, ha, hv⟩
  apply mem_iUnion.mpr
  refine ⟨k, ancestry_has_first ha (by omega) ?_⟩
  have hf : (⌊A * Real.exp (δ * k)⌋₊ : ℝ) ≤ A * Real.exp (δ * k) :=
    Nat.floor_le (by positivity)
  have hn : ⌊A * Real.exp (δ * k)⌋₊ < bandVisits P k t a := by
    exact_mod_cast hf.trans_lt hv
  omega

/-- The stopping line at the first visit above each threshold controls all
branches at once, and the sum over bands can be made arbitrarily small. -/
lemma simultaneous_ancestry {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : ∃ A > 0,
    ∀ P ≥ 1, ∀ p : ℕ, 0 < p → (p : ℝ) ≤ P →
      treeLaw p {t | ∃ (a : List ℕ) (k : ℕ), BeforeCrossing P t a ∧
        A * Real.exp (δ * k) < bandVisits P k t a} ≤ ENNReal.ofReal η := by
  obtain ⟨D, hD, hv⟩ := band_volume_ratio zero_lt_one le_rfl
  obtain ⟨E, hE, ht⟩ := tail_parameters (half_pos hδ)
  obtain ⟨τ, hτ, hterm, hsum⟩ := exponential_sum_small hD (half_pos hδ) hη
  let A := E * τ
  have hA : 0 < A := mul_pos hE hτ
  refine ⟨A, hA, fun P hP p hp hpP => ?_⟩
  calc
    _ ≤ treeLaw p (⋃ k : ℕ, {t | ∃ b,
        FirstBandVisit P k (⌊A * Real.exp (δ * k)⌋₊ + 1) t b}) :=
      measure_mono (ancestry_event_subset P A δ hA.le)
    _ ≤ ∑' k : ℕ, treeLaw p {t | ∃ b,
        FirstBandVisit P k (⌊A * Real.exp (δ * k)⌋₊ + 1) t b} := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (D * Real.exp (1 - τ) * Real.exp (-1) ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      obtain ⟨q, L, hq, hq1, hL, hratio, htail⟩ := ht P hP k
      have hexp := scaled_tail_bound hE hA.le hq hq1 hL hratio
      have hscale : 2 * (δ / 2) = δ := by ring
      have hAE : A / E = τ := by dsimp [A]; field_simp
      rw [hscale, hAE] at hexp
      have hvol : ∀ q, InPerimeterBand P k q → V p / V q ≤ D * Real.exp (3 * k) := by
        simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hv hp hpP k
      calc
        _ ≤ ENNReal.ofReal (D * Real.exp (3 * k)) *
            spineLaw (upperTransition K P) p
              {x | ((⌊A * Real.exp (δ * k)⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ spineVisits P k x} :=
          line_probability_bound hp hpP (by omega) hvol
        _ ≤ ENNReal.ofReal (D * Real.exp (3 * k)) *
            ENNReal.ofReal ((1 - q) ^ (⌊A * Real.exp (δ * k)⌋₊ / L)) := by
          apply mul_le_mul_of_nonneg_left _ zero_le
          simpa only [Nat.add_sub_cancel] using htail p hp hpP (⌊A * Real.exp (δ * k)⌋₊ + 1)
        _ ≤ ENNReal.ofReal (D * Real.exp (3 * k)) *
            ENNReal.ofReal (Real.exp (1 - τ * Real.exp (δ / 2 * k))) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp) zero_le
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hterm k)
    _ ≤ _ := hsum

theorem SimultaneousAncestry_of : CriticalFK.S19.SimultaneousAncestry := by
  intro a b C ha hab hbC
  refine ⟨1, zero_lt_one, fun δ hδ η hη => ?_⟩
  obtain ⟨A, hA, H⟩ := simultaneous_ancestry hδ.1 hη
  refine ⟨A, hA, Eventually.of_forall fun n p hp => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hB : 0 < S03.B n := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.1
    exact (mul_pos_iff_of_pos_left hb).mp (this.trans_le hp.2.2)
  have hpP : (p : ℝ) ≤ C * S03.B n := hp.2.2.trans (by gcongr)
  have hP : 1 ≤ C * S03.B n := (show (1 : ℝ) ≤ p by exact_mod_cast hp.1).trans hpP
  exact H _ hP p hp.1 hpP

end CriticalFK.P391
