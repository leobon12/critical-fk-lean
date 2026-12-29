import CriticalFK.P1399Prod
import CriticalFK.P577RecordLaws
import CriticalFK.P394Limit
import CriticalFK.P394Moments

/-! P1399: a tilted ring seen through a window of at most half of its corners has at most a
constant times the mass of independent geometric runs, uniformly in all rings. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 S08 P161

instance geo_prob : IsProbabilityMeasure geometricRun := P577.geometricRun_probability

theorem geo_atom (k : ℕ) : geometricRun {k} = (1/2 : ℝ≥0∞) ^ (k+1) := by
  rw [geometricRun, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_singleton k), smul_eq_mul, mul_one,
      ENNReal.ofReal_pow (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  · intro b hb; simp [hb]

/-- Independent runs at `K` corners. -/
def geoPi (K : ℕ) : Measure (Fin K → ℕ) := Measure.pi fun _ => geometricRun
instance (K : ℕ) : IsProbabilityMeasure (geoPi K) := by unfold geoPi; infer_instance

theorem geo_sum (K : ℕ) (Ψ : List ℕ → ℝ≥0∞) :
    lenSum K (fun r => (1/2 : ℝ≥0∞) ^ (K + r.sum) * Ψ r) = ∫⁻ y, Ψ (List.ofFn y) ∂geoPi K := by
  rw [lintegral_countable', lenSum, ← (List.ofFn_injective (α := ℕ) (n := K)).tsum_eq]
  · refine tsum_congr fun y => ?_
    rw [ite_eq_left (by simp), geoPi, Measure.pi_singleton, mul_comm]
    congr 1
    simp only [geo_atom]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, List.sum_ofFn]
    simp [add_comm]
  · intro r hr
    have hl : r.length = K := by by_contra h; exact hr (ite_eq_right h)
    subst hl
    exact ⟨fun j => r[j], List.ofFn_getElem⟩

/-- The decay of the disk weights. -/
def dec (s : ℕ) : ℝ := Real.log (s+2) / (s+1 : ℝ)^2

theorem dec_pos (s : ℕ) : 0 < dec s := by
  have : 0 < Real.log ((s:ℝ)+2) := Real.log_pos (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)])
  unfold dec; positivity

theorem dec_low (s : ℕ) : Real.log 2 / (s+1 : ℝ)^2 ≤ dec s := by
  unfold dec; gcongr; linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]

theorem dec_anti {s t : ℕ} (h : t ≤ s) : dec s ≤ 3 * dec t := by
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hts : (t:ℝ) ≤ s := by exact_mod_cast h
  have hl : 1/2 ≤ Real.log ((t:ℝ)+2) := by
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log 2 ≤ Real.log ((t:ℝ)+2) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h1 : Real.log ((s:ℝ)+2) ≤ Real.log ((t:ℝ)+2) + (s-t)/(t+2) := by
    have h4 := Real.log_le_sub_one_of_pos (show 0 < ((s:ℝ)+2)/(t+2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h4
    have : ((s:ℝ)+2)/(t+2) - 1 = (s-t)/(t+2) := by field_simp; ring
    linarith
  have h5 : ((s:ℝ)-t)/(t+2) / (s+1)^2 ≤ 1/(t+1)^2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : ((s:ℝ)-t) ≤ s+1 := by linarith
    calc ((s:ℝ)-t)*((t:ℝ)+1)^2 ≤ ((s:ℝ)+1)*((t:ℝ)+1)^2 := by gcongr
      _ = ((t:ℝ)+1)*(((s:ℝ)+1)*((t:ℝ)+1)) := by ring
      _ ≤ ((t:ℝ)+2)*(((s:ℝ)+1)*((s:ℝ)+1)) := by gcongr; linarith
      _ = _ := by ring
  unfold dec
  calc _ ≤ (Real.log ((t:ℝ)+2) + (s-t)/(t+2)) / (s+1)^2 := by gcongr
    _ = Real.log ((t:ℝ)+2)/(s+1)^2 + (s-t)/(t+2)/(s+1)^2 := by ring
    _ ≤ Real.log ((t:ℝ)+2)/(t+1)^2 + 1/(t+1)^2 := by gcongr
    _ ≤ Real.log ((t:ℝ)+2)/(t+1)^2 + (2*Real.log ((t:ℝ)+2))/(t+1)^2 := by gcongr; linarith
    _ = _ := by ring

theorem dec_eighth (K : ℕ) : dec (K/8) ≤ 64 * dec K := by
  have h : ((K:ℝ)+1) ≤ 8*(((K/8 : ℕ):ℝ)+1) := by
    have : K + 1 ≤ 8*(K/8+1) := by omega
    exact_mod_cast this
  have h2 : ((K/8 : ℕ):ℝ) ≤ K := by exact_mod_cast Nat.div_le_self K 8
  have h3 : (0:ℝ) ≤ ((K/8 : ℕ):ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ Real.log ((K:ℝ)+2) := Real.log_nonneg (by linarith)
  unfold dec
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ Real.log ((K:ℝ)+2) * (8*(((K/8 : ℕ):ℝ)+1))^2 := by gcongr
    _ = _ := by ring

theorem weight_upper : ∃ C : ℝ, 0 < C ∧ ∀ s, S03.f s ≤ C * dec s := by
  obtain ⟨_, C, _, hC, H⟩ := (P75.U3_criticalDisk_of P73.E3_3_of).2.2.1
  exact ⟨C, hC, fun s => (H s).2.trans_eq (by unfold dec; ring)⟩

theorem total_eq (K : ℕ) : ringTotal S03.f K = lenSum K fun r =>
    (1/2 : ℝ≥0∞) ^ (K + r.sum) * ENNReal.ofReal (S03.f r.sum) := by
  have h := ringMass_sum S03.f K univ
  simp only [indicator_univ] at h
  rw [ringTotal, h]
  exact lenSum_congr fun r _ => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]

theorem total_lower_all : ∃ c : ℝ, 0 < c ∧ ∀ K, ENNReal.ofReal (c * dec K) ≤ ringTotal S03.f K := by
  have hr : S03.E3_3 := P73.E3_3_of
  obtain ⟨C, _, hC, _, H⟩ := (P75.U3_criticalDisk_of hr).2.2.1
  obtain ⟨N, hN⟩ := P442.normalizer_limit hr (ε := 1/2) (by norm_num)
  have hf0 := f_pos hr 0
  refine ⟨min (C/2) ((1/2)^N * S03.f 0), by positivity, fun K => ?_⟩
  by_cases hK : N ≤ K
  · apply ENNReal.ofReal_le_of_le_toReal
    have hf := f_pos hr K
    have h1 : (1/2 : ℝ) < (ringTotal S03.f K).toReal / S03.f K := by
      have h := (abs_lt.mp (hN K hK)).1
      change _ < (ringTotal S03.f K).toReal / S03.f K - 1 at h
      linarith
    rw [lt_div_iff₀ hf] at h1
    have h2 : C * dec K ≤ S03.f K := le_trans (le_of_eq (by unfold dec; ring)) (H K).1
    have h3 : min (C/2) ((1/2)^N * S03.f 0) * dec K ≤ C/2 * dec K :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (dec_pos K).le
    linarith
  · have h1 : dec K ≤ 1 := by
      have h0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < K+2 by linarith)
      unfold dec
      rw [div_le_one (by positivity)]
      nlinarith
    have h2 : (1/2 : ℝ)^N ≤ (1/2)^K := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : ringMass S03.f K (List.replicate K 0) ≤ ringTotal S03.f K := ENNReal.le_tsum _
    have h4 : ringMass S03.f K (List.replicate K 0) = ENNReal.ofReal ((1/2)^K * S03.f 0) := by
      simp [ringMass]
    rw [h4] at h3
    refine le_trans ?_ h3
    · apply ENNReal.ofReal_le_ofReal
      calc _ ≤ ((1/2)^N * S03.f 0) * 1 := by
            apply mul_le_mul (min_le_right _ _) h1 (dec_pos K).le (by positivity)
        _ ≤ _ := by rw [mul_one]; gcongr

theorem exp_small : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, (4/5 : ℝ)^M * (2*M+1)^2 ≤ C := by
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (show |(4/5 : ℝ)| < 1 by norm_num [abs_lt])
  obtain ⟨B, hB⟩ := h1.bddAbove_range
  have hb : ∀ M : ℕ, (M:ℝ)^2 * (4/5)^M ≤ B := fun M => hB ⟨M, rfl⟩
  have hB0 : 0 ≤ B := le_trans (by positivity) (hb 0)
  refine ⟨8*B+2, by linarith, fun M => ?_⟩
  have h2 : (4/5 : ℝ)^M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (0:ℝ) < (4/5)^M := by positivity
  have h4 : (2*(M:ℝ)+1)^2 ≤ 8*M^2+2 := by nlinarith [sq_nonneg (2*(M:ℝ)-1)]
  nlinarith [mul_le_mul_of_nonneg_left h4 h3.le, hb M]

theorem half_moment : ∫⁻ k, (1/2 : ℝ≥0∞)^k ∂geometricRun = ENNReal.ofReal (2/3) := by
  rw [lintegral_countable']
  have h : ∀ k : ℕ, (1/2 : ℝ≥0∞)^k * geometricRun {k} = ENNReal.ofReal ((1/2) * (1/4)^k) := by
    intro k
    rw [geo_atom, show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by norm_num [ENNReal.ofReal_div_of_pos],
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (1/4 : ℝ) = (1/2)*(1/2) by norm_num, mul_pow]; ring
  simp_rw [h]
  have hs := (hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1/2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq]
  norm_num

/-- The tilt costs a constant when the window has at most half of the corners. -/
theorem ring_window : ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧ ∀ (K : ℕ) (W : Finset (Fin K)), 2 * W.card ≤ K →
    ∀ H : (Fin K → ℕ) → ℝ≥0∞, On W H →
      ∫⁻ y, ENNReal.ofReal (S03.f (∑ j, y j)) * H y ∂geoPi K ≤
        C * ringTotal S03.f K * ∫⁻ y, H y ∂geoPi K := by
  have hr : S03.E3_3 := P73.E3_3_of
  obtain ⟨A, hA, hup⟩ := weight_upper
  obtain ⟨c, hc, hlow⟩ := total_lower_all
  obtain ⟨B, hB, hexp⟩ := exp_small
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := (A*192 + 2*B/Real.log 2) / c with hD
  have hD0 : 0 < D := by positivity
  refine ⟨ENNReal.ofReal D + 1, le_add_self, by finiteness, fun K W hW H hH => ?_⟩
  set M := K - W.card with hM
  have hWK : W.card ≤ K := by simpa using W.card_le_univ
  have hWc : Wᶜ.card = M := by rw [Finset.card_compl, Fintype.card_fin]
  let Z : (Fin K → ℕ) → ℝ≥0∞ := fun y => ∏ j ∈ Wᶜ, (1/2 : ℝ≥0∞)^(y j)
  have hpt : ∀ y : Fin K → ℕ, ENNReal.ofReal (S03.f (∑ j, y j)) ≤
      ENNReal.ofReal (A*192*dec K) + ENNReal.ofReal (2*2^(K/8)) * Z y := by
    intro y
    set S := ∑ j ∈ Wᶜ, y j with hS
    have hle : S ≤ ∑ j, y j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    by_cases h : K/8 ≤ S
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      calc _ ≤ A * dec (∑ j, y j) := hup _
        _ ≤ A * (3 * dec (K/8)) := by gcongr; exact dec_anti (h.trans hle)
        _ ≤ A * (3 * (64 * dec K)) := by gcongr; exact dec_eighth K
        _ = _ := by ring
    · refine le_add_left ?_
      have hZ : Z y = ENNReal.ofReal ((1/2)^S) := by
        simp only [Z]
        rw [Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_pow (by norm_num), ← hS]
        norm_num [ENNReal.ofReal_div_of_pos]
      rw [hZ, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((P75.actual_f_le_two hr _).trans ?_)
      have : (1:ℝ) ≤ 2^(K/8) * (1/2)^S := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hZH : ∫⁻ y, Z y * H y ∂geoPi K = ENNReal.ofReal ((2/3)^M) * ∫⁻ y, H y ∂geoPi K := by
    have h1 := prod_dep (fun _ : Fin K => geometricRun) (Finset.univ : Finset Bool)
      (fun b => if b then Wᶜ else W) (by
        intro a _ b _ hab
        cases a <;> cases b <;> simp_all [disjoint_compl_right, disjoint_compl_left])
      (fun b => if b then Z else H) (by
        intro b _
        cases b
        · simpa using hH
        · simp only [ite_true]
          exact fun x y h => Finset.prod_congr rfl fun j hj => by rw [h j hj])
    simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h1
    change ∫⁻ y, Z y * H y ∂geoPi K = (∫⁻ y, Z y ∂geoPi K) * ∫⁻ y, H y ∂geoPi K at h1
    rw [h1]
    congr 1
    have h2 := prod_dep (fun _ : Fin K => geometricRun) Wᶜ (fun j => {j})
      (fun a _ b _ h => Finset.disjoint_singleton.2 h) (fun j y => (1/2 : ℝ≥0∞)^(y j))
      (fun j _ x y h => by simp only [h j (Finset.mem_singleton_self j)])
    change ∫⁻ y, Z y ∂geoPi K = _ at h2
    rw [h2]
    have h3 : ∀ j : Fin K, ∫⁻ y : Fin K → ℕ, (1/2 : ℝ≥0∞)^(y j) ∂Measure.pi (fun _ => geometricRun) =
        ENNReal.ofReal (2/3) := fun j => by
      rw [← half_moment]
      exact (measurePreserving_eval (fun _ : Fin K => geometricRun) j).lintegral_comp
        (f := fun k : ℕ => (1/2 : ℝ≥0∞)^k) (measurable_of_countable _)
    simp only [h3]
    rw [Finset.prod_const, hWc, ENNReal.ofReal_pow (by norm_num)]
  have hcoef : 2*2^(K/8)*(2/3 : ℝ)^M ≤ 2*B/Real.log 2 * dec K := by
    have h1 : (2:ℝ)^(K/8) ≤ (6/5)^M := by
      calc (2:ℝ)^(K/8) ≤ ((6/5)^4)^(K/8) := by gcongr; norm_num
        _ = (6/5)^(4*(K/8)) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2:ℝ)^(K/8)*(2/3)^M ≤ (4/5)^M := by
      calc _ ≤ (6/5 : ℝ)^M*(2/3)^M := by gcongr
        _ = _ := by rw [← mul_pow]; norm_num
    have h3 : (K:ℝ)+1 ≤ 2*M+1 := by
      have : K ≤ 2*M := by omega
      have : (K:ℝ) ≤ 2*M := by exact_mod_cast this
      linarith
    have h4 : (4/5 : ℝ)^M ≤ B/((K:ℝ)+1)^2 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (hexp M)
      gcongr
    calc _ = 2*((2:ℝ)^(K/8)*(2/3)^M) := by ring
      _ ≤ 2*(B/((K:ℝ)+1)^2) := by gcongr; exact h2.trans h4
      _ = 2*B/Real.log 2 * (Real.log 2/((K:ℝ)+1)^2) := by field_simp
      _ ≤ _ := by gcongr; exact dec_low K
  calc ∫⁻ y, ENNReal.ofReal (S03.f (∑ j, y j)) * H y ∂geoPi K
      ≤ ∫⁻ y, (ENNReal.ofReal (A*192*dec K) * H y + ENNReal.ofReal (2*2^(K/8)) * (Z y * H y)) ∂geoPi K := by
        refine lintegral_mono fun y => (mul_le_mul_left (hpt y) _).trans (le_of_eq ?_)
        ring
    _ = (ENNReal.ofReal (A*192*dec K) + ENNReal.ofReal (2*2^(K/8)*(2/3)^M)) * ∫⁻ y, H y ∂geoPi K := by
        rw [lintegral_add_left (measurable_of_countable _), lintegral_const_mul _ (measurable_of_countable _),
          lintegral_const_mul _ (measurable_of_countable _), hZH, add_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (D * (c*dec K)) * ∫⁻ y, H y ∂geoPi K := by
        refine mul_le_mul_left ?_ _
        have hd := dec_pos K
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : D*(c*dec K) = A*192*dec K + 2*B/Real.log 2*dec K := by rw [hD]; field_simp
        linarith
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [ENNReal.ofReal_mul hD0.le]
        exact mul_le_mul' le_self_add (hlow K)

end CriticalFK.P1399
