import CriticalFK.P846Edge
import CriticalFK.P604Plan

/-! P846: the uniform moment of the area of a unit band, `P604.Gap3`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P846
open MoT MoT.S03A5 MoT.Sk03 CriticalFK.S49 CriticalFK.P603 CriticalFK.P604

/-- Finitely many points of the circle see all of its neighbourhood. -/
theorem circle_net {r : ℝ} (hr : 0 < r) : ∃ t : Finset ℂ, (∀ c ∈ t, ‖c‖ = 1) ∧
    ∀ u : ℂ, 0 < ‖u‖ → ‖u‖ < 1 → 1 - r / 2 < ‖u‖ → ∃ c ∈ t, u ∈ nb c r := by
  obtain ⟨t, hts, htf, hc⟩ := (isCompact_sphere (0 : ℂ) 1).finite_cover_balls (half_pos hr)
  refine ⟨htf.toFinset, fun c hc => by simpa using hts (htf.mem_toFinset.1 hc), fun u h0 h1 h2 => ?_⟩
  have hu : u ≠ 0 := norm_pos_iff.1 h0
  set w : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ) * u with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  obtain ⟨c, hct, hcw⟩ := mem_iUnion₂.1 (hc (show w ∈ Metric.sphere (0 : ℂ) 1 by simpa using hw1))
  refine ⟨c, htf.mem_toFinset.2 hct, h0, h1, ?_⟩
  have e : u - w = ((‖u‖ - 1 : ℝ) : ℂ) * w := by
    have : u = ((‖u‖ : ℝ) : ℂ) * w := by
      rw [hw, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_mul]
    push_cast
    rw [sub_mul, one_mul, ← this]
  have h3 : ‖u - w‖ < r / 2 := by
    rw [e, norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
  have h4 : ‖w - c‖ < r / 2 := by simpa [dist_eq_norm] using hcw
  calc ‖u - c‖ = ‖(u - w) + (w - c)‖ := by congr 1; ring
    _ ≤ ‖u - w‖ + ‖w - c‖ := norm_add_le _ _
    _ < r := by linarith

theorem sum_rpow_le {ι : Type} (t : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : (∑ c ∈ t, f c) ^ q ≤ ∑ c ∈ t, f c ^ q := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans (add_le_add_right ih _)

/-- A smaller moment, for the lateral field of the disk. -/
theorem moment_mono {X : PField → ℝ≥0∞} {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) {C : ℝ≥0∞} (h : ∫⁻ G, X G ^ p ∂halfLat ≤ C) :
    ∫⁻ G, X G ^ q ∂halfLat ≤ 1 + C := by
  refine (lintegral_mono fun G => P98.rpow_one_add hq hqp (X G)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add_right h 1

theorem Gap3_of : CriticalFK.P604.Gap3 := by
  intro hL
  obtain ⟨s, γ₁, hs, hs1, hγ₁, hin⟩ := inner hL
  obtain ⟨p, γ₂, hp, hp1, hγ₂, hbase⟩ := base_area
  obtain ⟨θ, hθ, hM⟩ := hbase 1 one_pos
  obtain ⟨D, hD, hlat⟩ := lat_le_free
  set r : ℝ := min (1 / 8) θ
  have hr : 0 < r := lt_min (by norm_num) hθ
  have hr8 : r ≤ 1 / 8 := min_le_left _ _
  obtain ⟨t, ht1, ht⟩ := circle_net hr
  obtain ⟨n, hn⟩ := exists_rad (R := 1 - r / 2) (by linarith)
  obtain ⟨C, hC, hin⟩ := hin n
  let q : ℝ := min s p
  have hq : 0 < q := lt_min hs hp
  have hq1 : q ≤ 1 := (min_le_left _ _).trans hs1
  refine ⟨q, hq, hq1, (1 + C) + ∑ _c ∈ t, (1 + ex 4 * (D * ex 8)), ?_, ?_⟩
  · refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩, ENNReal.sum_lt_top.2 fun _ _ => ?_⟩
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (ex_ne_top _).lt_top (ENNReal.mul_lt_top hD (ex_ne_top _).lt_top)⟩
  have hev : ∀ᶠ γ in 𝓝[<] (2 : ℝ), γ ∈ Ioo (max γ₁ γ₂) 2 := Ioo_mem_nhdsLT (max_lt hγ₁.2 hγ₂.2)
  filter_upwards [hev] with γ hγ k
  have hγ1 : γ ∈ Ioo γ₁ 2 := ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
  have hγ2 : γ ∈ Ioo γ₂ 2 := ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₁.1.trans_lt hγ1.1, hγ.2⟩
  let S : Set ℂ := P604.band k ∩ {u | ‖u‖ ≤ rad n}
  have hS : MeasurableSet S := (measurableSet_band k).inter (measurableSet_disc _)
  have mX : ∀ {B : Set ℂ}, MeasurableSet B → Measurable fun G : PField => nC γ (charged γ G) B := fun hB =>
    (measurable_nC γ pWin hB).comp (measurable_charged γ)
  have hcov : P604.band k ⊆ S ∪ ⋃ c ∈ t, nb c r := fun u hu => by
    rcases le_or_gt ‖u‖ (rad n) with h | h
    · exact Or.inl ⟨hu, h⟩
    · obtain ⟨c, hc, h1⟩ := ht u (norm_pos_iff.2 hu.1) hu.2.1 (hn.trans_lt h)
      exact Or.inr (mem_iUnion₂.2 ⟨c, hc, h1⟩)
  have hpt : ∀ G : PField, nC γ (charged γ G) (P604.band k) ^ q ≤
      nC γ (charged γ G) S ^ q + ∑ c ∈ t, nC γ (charged γ G) (nb c r) ^ q := fun G => by
    refine (ENNReal.rpow_le_rpow ((measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add_right (measure_biUnion_finset_le t _) _))) hq.le).trans ?_
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans (add_le_add_right (sum_rpow_le t _ hq hq1) _)
  have hedge : ∀ c ∈ t, ∫⁻ G, nC γ (charged γ G) (nb c r) ^ p ∂halfLat ≤ ex 4 * (D * ex 8) := fun c hc => by
    have hbig : ∀ u ∈ nb c r, Real.exp (-1) ≤ ‖u‖ := fun u hu => by
      have h1 : ‖c‖ ≤ ‖u‖ + ‖u - c‖ := by
        calc ‖c‖ = ‖u - (u - c)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      rw [ht1 c hc] at h1
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp 1])
      linarith [hu.2.2]
    obtain ⟨hQ, hgQ⟩ := gQ_le hγ0
    have h1 : ∀ᵐ G ∂halfLat, nC γ (charged γ G) (nb c r) ^ p ≤ ex 4 * nC γ G (nb c r) ^ p := (lat_lim hγ0).mono fun G hG => by
      have h2 : nC γ (charged γ G) (nb c r) ≤ ex (γ * Q γ) * nC γ G (nb c r) := by
        refine nC_add_le hγ0.1.le hG (cont_Ql γ) (measurableSet_nb c r) fun u hu _ => ?_
        have h3 := Real.log_le_log (Real.exp_pos _) (hbig u hu)
        rw [Real.log_exp] at h3
        nlinarith
      refine (ENNReal.rpow_le_rpow h2 hp.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ex_rpow]
      exact mul_le_mul_left (ex_mono ((mul_le_of_le_one_right (mul_nonneg hγ0.1.le hQ) hp1).trans hgQ)) _
    calc _ ≤ ∫⁻ G, ex 4 * nC γ G (nb c r) ^ p ∂halfLat := lintegral_mono_ae h1
      _ = ex 4 * ∫⁻ G, nC γ G (nb c r) ^ p ∂halfLat := lintegral_const_mul' _ _ (ex_ne_top _)
      _ ≤ ex 4 * (D * ∫⁻ h, nC γ h (nb c r) ^ p ∂freeP) :=
          mul_le_mul_right (hlat γ hγ0 p hp hp1 _ (measurableSet_nb c r) fun u hu _ => hbig u hu) _
      _ ≤ ex 4 * (D * ex 8) := by
          rw [rot_edge hγ0 (ht1 c hc)]
          exact mul_le_mul_right (mul_le_mul_right (edge_free hγ0 hp hp1 hr8 (min_le_right _ _) (hM γ hγ2)) _) _
  calc _ ≤ ∫⁻ G, (nC γ (charged γ G) S ^ q + ∑ c ∈ t, nC γ (charged γ G) (nb c r) ^ q) ∂halfLat := lintegral_mono hpt
    _ = ∫⁻ G, nC γ (charged γ G) S ^ q ∂halfLat + ∑ c ∈ t, ∫⁻ G, nC γ (charged γ G) (nb c r) ^ q ∂halfLat := by
        rw [lintegral_add_left ((mX hS).pow_const q), lintegral_finsetSum _ fun c _ => (mX (measurableSet_nb c r)).pow_const q]
    _ ≤ _ := add_le_add (moment_mono hq.le (min_le_left _ _) (hin γ hγ1 k))
        (Finset.sum_le_sum fun c hc => moment_mono hq.le (min_le_right _ _) (hedge c hc))

end CriticalFK.P846
