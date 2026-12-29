import CriticalFK.P162Reciprocal
import CriticalFK.P162Mean

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

/-- Squeezing with arbitrarily small multiplicative errors. -/
lemma tendsto_of_squeezed_factors {f A B : ℝ → ℝ} {L : ℝ}
    (hA : Tendsto A atTop (𝓝 L)) (hB : Tendsto B atTop (𝓝 L))
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ P in atTop,
      (1 - ε) * A P ≤ f P ∧ f P ≤ (1 + ε) * B P) :
    Tendsto f atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    have hc : Tendsto (fun ε : ℝ => (1 - ε) * L) (𝓝[>] 0) (𝓝 L) := by
      have hh : Continuous (fun ε : ℝ => (1 - ε) * L) := by fun_prop
      simpa using hh.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 ∧ l < (1 - ε) * L := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds, hc.eventually (eventually_gt_nhds hl)] with ε hε hε1 hh
      exact ⟨hε, hε1, hh⟩
    obtain ⟨ε, hε, hε1, hh⟩ := he.exists
    filter_upwards [h ε hε hε1,
      (hA.const_mul (1 - ε)).eventually (eventually_gt_nhds hh)] with P hP hlt
    exact hlt.trans_le hP.1
  · intro u hu
    have hc : Tendsto (fun ε : ℝ => (1 + ε) * L) (𝓝[>] 0) (𝓝 L) := by
      have hh : Continuous (fun ε : ℝ => (1 + ε) * L) := by fun_prop
      simpa using hh.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 ∧ (1 + ε) * L < u := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds, hc.eventually (eventually_lt_nhds hu)] with ε hε hε1 hh
      exact ⟨hε, hε1, hh⟩
    obtain ⟨ε, hε, hε1, hh⟩ := he.exists
    filter_upwards [h ε hε hε1,
      (hB.const_mul (1 + ε)).eventually (eventually_lt_nhds hh)] with P hP hlt
    exact hP.2.trans_lt hlt

lemma tail_bounds {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => w n / (log n / (π ^ 2 * (n : ℝ) ^ 2)))
      atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n ∧
      (1 - ε) * log n / (π ^ 2 * (n : ℝ) ^ 2) ≤ w n ∧
      w n ≤ (1 + ε) * log n / (π ^ 2 * (n : ℝ) ^ 2) := by
  have hl := hw.eventually (eventually_gt_nhds (show 1 - ε < 1 by linarith))
  have hu := hw.eventually (eventually_lt_nhds (show 1 < 1 + ε by linarith))
  apply eventually_atTop.1
  filter_upwards [hl, hu, eventually_ge_atTop 2] with n hn₁ hn₂ hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hd : 0 < log n / (π ^ 2 * (n : ℝ) ^ 2) := div_pos (log_pos hn') (by positivity)
  refine ⟨hn, ?_, ?_⟩
  · simpa only [mul_div_assoc] using ((lt_div_iff₀ hd).1 hn₁).le
  · simpa only [mul_div_assoc] using ((div_lt_iff₀ hd).1 hn₂).le

/-- The marked positive tail on a half-open interval has the exact clock. -/
lemma lattice_intensity {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => w n / (log n / (π ^ 2 * (n : ℝ) ^ 2)))
      atTop (𝓝 1)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun P : ℝ => F05.peelingTime P *
      ∑ n ∈ Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊, w n)
      atTop (𝓝 ((a⁻¹ - b⁻¹) / 2)) := by
  have hb := ha.trans hab
  let S := fun P : ℝ => ∑ n ∈ Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊, ((n : ℝ) ^ 2)⁻¹
  have hA : Tendsto (fun P : ℝ => log (a * P) / log P * (P * S P) / 2)
      atTop (𝓝 ((a⁻¹ - b⁻¹) / 2)) := by
    simpa only [one_mul] using ((log_mul_ratio ha).mul (reciprocal_lattice_limit ha hab)).div_const 2
  have hB : Tendsto (fun P : ℝ => log (b * P) / log P * (P * S P) / 2)
      atTop (𝓝 ((a⁻¹ - b⁻¹) / 2)) := by
    simpa only [one_mul] using ((log_mul_ratio hb).mul (reciprocal_lattice_limit ha hab)).div_const 2
  apply tendsto_of_squeezed_factors hA hB
  intro ε hε hε1
  obtain ⟨N, hN⟩ := tail_bounds hw hε
  have hf : Tendsto (fun P : ℝ => ⌊a * P⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hf.eventually (eventually_ge_atTop N)] with P hP hNP
  have hp : 0 < P := zero_lt_one.trans hP
  have hlogP := log_pos hP
  have ht : 0 ≤ F05.peelingTime P := by unfold F05.peelingTime; positivity
  have he (r c : ℝ) :
      F05.peelingTime P * (r * log (c * P) / π ^ 2 * S P) =
        r * (log (c * P) / log P * (P * S P) / 2) := by
    unfold F05.peelingTime
    field_simp
  have hbds :
      (1 - ε) * log (a * P) / π ^ 2 * S P ≤
          ∑ n ∈ Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊, w n ∧
      (∑ n ∈ Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊, w n) ≤
          (1 + ε) * log (b * P) / π ^ 2 * S P := by
    constructor
    · dsimp only [S]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.1 hn
      obtain ⟨hn2, hnl, hnu⟩ := hN n (by omega)
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog : log (a * P) ≤ log n := by
        apply log_le_log (mul_pos ha hp)
        have hf' := Nat.lt_floor_add_one (a * P)
        have hn' : (⌊a * P⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hnlo
        linarith
      calc
        _ = (1 - ε) * log (a * P) / (π ^ 2 * (n : ℝ) ^ 2) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (1 - ε) * log n / (π ^ 2 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by linarith)) (by positivity)
        _ ≤ _ := hnl
    · dsimp only [S]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.1 hn
      obtain ⟨hn2, hnl, hnu⟩ := hN n (by omega)
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog : log n ≤ log (b * P) := by
        apply log_le_log hn0
        exact (show (n : ℝ) ≤ ⌊b * P⌋₊ by exact_mod_cast hnhi).trans
          (Nat.floor_le (mul_pos hb hp).le)
      calc
        _ ≤ (1 + ε) * log n / (π ^ 2 * (n : ℝ) ^ 2) := hnu
        _ ≤ (1 + ε) * log (b * P) / (π ^ 2 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by linarith)) (by positivity)
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  exact ⟨(he _ _).symm.trans_le (mul_le_mul_of_nonneg_left hbds.1 ht),
    (mul_le_mul_of_nonneg_left hbds.2 ht).trans_eq (he _ _)⟩

end CriticalFK.P162
