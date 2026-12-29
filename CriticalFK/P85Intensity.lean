import CriticalFK.P85TypedMain
import CriticalFK.P85IntensityLimit

/-! E3.1b: vague convergence of the first counting intensity. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03 ST1

theorem window_pos {a b : ℝ} (ha : 0 < a) {n k : ℕ} (hB : 0 < B n) (hw : scaleWindow a b n k) :
    0 < k := by
  have h1 := (le_div_iff₀ hB).mp hw.1
  have : (0:ℝ) < k := lt_of_lt_of_le (by positivity) h1
  exact_mod_cast this

/-- Every finite part of the discarded mass is bounded by the total discarded mass. -/
theorem tail_finite (hr : U3_ring) {a b : ℝ} (ha : 0 < a) (n : ℕ+) (hB : 0 < B n) {e : ℝ}
    (he : 0 ≤ e) (h : ringTail a b n ≤ ENNReal.ofReal e) (R S : Finset ℕ) :
    ∑ k ∈ R, ∑ l ∈ S, (if scaleWindow a b n k ∧ ¬centralWindow k l then
      expectedRingCount n k l else 0) ≤ e := by
  have h0 : ∀ k l : ℕ, 0 ≤ (if scaleWindow a b n k ∧ ¬centralWindow k l then
      expectedRingCount n k l else 0) := by
    intro k l
    by_cases hc : scaleWindow a b n k ∧ ¬centralWindow k l
    · rw [ite_eq_left hc]
      exact expected_nonneg hr n (by have := window_pos ha hB hc.1; omega)
    · rw [ite_eq_right hc]
  rw [← ENNReal.ofReal_le_ofReal_iff he]
  refine le_trans ?_ h
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun l _ => h0 k l]
  unfold ringTail
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (ENNReal.sum_le_tsum R)
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ => h0 k l]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (ENNReal.sum_le_tsum S)
  split_ifs <;> simp

theorem tau_le {a b : ℝ} (ha : 0 < a) {n k : ℕ} (hB : 0 < B n) (hw : scaleWindow a b n k) :
    tau n k ≤ 1/(a^5*B n) := by
  unfold tau
  have h1 : a^5 ≤ (k/B n)^5 := pow_le_pow_left₀ ha.le hw.1 5
  have h2 : 1 ≤ 4*π^2 := by nlinarith [two_le_pi]
  refine one_div_le_one_div_of_le (by positivity) ?_
  gcongr
  calc a^5 ≤ (k/B n)^5 := h1
    _ ≤ 4*π^2*(k/B n)^5 := le_mul_of_one_le_left (by have := ha.trans_le hw.1; positivity) h2

theorem tau_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hB : 1 ≤ B n) :
    ∑ k ∈ Finset.range (⌊b*B n⌋₊+1), (if scaleWindow a b n k then tau n k else 0) ≤
      (b+1)/a^5 := by
  have hB0 : 0 < B n := by linarith
  have h1 : ∀ k ∈ Finset.range (⌊b*B n⌋₊+1), (if scaleWindow a b n k then tau n k else 0) ≤
      1/(a^5*B n) := by
    intro k _
    split_ifs with hw
    · exact tau_le ha hB0 hw
    · positivity
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := Nat.floor_le (show 0 ≤ b*B n by positivity)
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (⌊b*B n⌋₊:ℝ)+1 ≤ (b+1)*B n := by nlinarith
  calc _ ≤ ((b+1)*B n)*a^5 := by gcongr
    _ = _ := by ring

theorem exp_small {e : ℝ} (he : 0 < e) {k : ℕ} (hk : (192/e)^2 ≤ (k:ℝ)) :
    12*exp (-(1/16)*sqrt k) ≤ e := by
  have h1 : 192/e ≤ sqrt k := le_sqrt_of_sq_le hk
  have h2 : 0 < sqrt k := lt_of_lt_of_le (by positivity) h1
  have h3 : sqrt k/16 ≤ exp (sqrt k/16) := by
    have := add_one_le_exp (sqrt k/16); linarith
  have h4 : exp (-(1/16)*sqrt k) = (exp (sqrt k/16))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [h4, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rw [div_le_iff₀ he] at h1
  nlinarith

/-- One row (fixed blue perimeter) of the double sum over loop types. -/
theorem row_estimate {k K : ℕ} (hk : 1 ≤ k) (hK : ∀ l, centralWindow k l → l < K)
    {I X : ℕ → ℝ} {t J D η η' : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (hJ : |J| ≤ D)
    (htail : 12*exp (-(1/16)*sqrt k) ≤ η')
    (hc : ∀ l, centralWindow k l → |I l - ringKernel k l*t*J| ≤ ringKernel k l*t*η)
    (hn : ∀ l, ¬centralWindow k l → |I l| ≤ X l) :
    |(∑ l ∈ Finset.range K, I l) - 2*t*J| ≤
      (∑ l ∈ Finset.range K, if ¬centralWindow k l then X l else 0) + t*(2*η+D*η') := by
  have hη' : 0 ≤ η' := le_trans (by positivity) htail
  have h1 : ∀ l ∈ Finset.range K, |I l - (if centralWindow k l then ringKernel k l else 0)*(t*J)| ≤
      (if ¬centralWindow k l then X l else 0) + ringKernel k l*(t*η) := by
    intro l _
    have h0 := mul_nonneg (ringKernel_nonneg k l) (mul_nonneg ht hη)
    by_cases h : centralWindow k l
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), zero_add, ← mul_assoc, ← mul_assoc]
      exact hc l h
    · rw [ite_eq_right h, ite_eq_left h, zero_mul, sub_zero]
      linarith [hn l h]
  have h2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul] at h2
  have h3 : ∑ l ∈ Finset.range K, ringKernel k l ≤ 2 :=
    sum_le_hasSum _ (fun l _ => ringKernel_nonneg k l) (ringKernel_mass_two k)
  have h4 := (central_sum hk hK).trans htail
  set c := ∑ l ∈ Finset.range K, if centralWindow k l then ringKernel k l else 0
  have h5 : |c*(t*J) - 2*t*J| ≤ t*(D*η') := by
    rw [show c*(t*J) - 2*t*J = t*(J*(c-2)) by ring, abs_mul, abs_mul, abs_of_nonneg ht]
    gcongr
    exact (abs_nonneg _).trans hJ
  have h6 := abs_sub_le (∑ l ∈ Finset.range K, I l) (c*(t*J)) (2*t*J)
  have h7 : (∑ l ∈ Finset.range K, ringKernel k l)*(t*η) ≤ 2*(t*η) := by gcongr
  linarith

theorem E3_1b_of (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.U3_areaError)
    (h3 : CriticalFK.S03.U3_ringConcentration) (h4 : CriticalFK.S03.U3_scaling)
    (h5 : CriticalFK.S03.E3_1a) : CriticalFK.S03.E3_1b := by
  rintro ψ ⟨hψ, -, a, b, ha, hab, hsupp⟩
  have hb := ha.trans hab
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨A, hA1, hA⟩ := test_bound hψ ha b
  obtain ⟨D, hD0, hD⟩ := limit_bound hψ ha b
  set T : ℝ := (b+1)/a^5 with hT
  have hT0 : 0 < T := by positivity
  set η : ℝ := eps/(16*T) with hη
  set η' : ℝ := eps/(8*T*D) with hη'
  have hη0 : 0 < η := by positivity
  have hη0' : 0 < η' := by positivity
  obtain ⟨N₁, hN1, H₁⟩ := typed_main h1 h2 h4 h5 ha hab hψ hη0
  obtain ⟨R, hR1, H₂⟩ := perimeter_riemann hψ ha hab hsupp (show 0 < eps/4 by positivity)
  obtain ⟨N₂, H₂'⟩ := eventually_atTop.mp (P70.B_tendsto.eventually_ge_atTop R)
  have hlim := h3.2.2.2.1 a b ha hab
  obtain ⟨N₃, H₃⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds
    (show (0:ℝ≥0∞) < ENNReal.ofReal (eps/(4*A)) from ENNReal.ofReal_pos.mpr (by positivity))))
  obtain ⟨N₄, -, H₄⟩ := window_large (b := b) ha ((192/η')^2)
  obtain ⟨N₅, -, H₅⟩ := window_geometry (δ := 1/2) ha hab (by norm_num)
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)), fun m hm => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨m1, m2⟩, m3, m4, m5⟩ := hm
  have hm0 : 0 < m := by omega
  rw [loopIntensity, dite_eq_left hm0, Real.dist_eq]
  set n : ℕ+ := ⟨m, hm0⟩ with hn
  have hnm : (n:ℕ) = m := rfl
  have hBR : R ≤ B n := H₂' m m2
  have hB1 : 1 ≤ B n := hR1.trans hBR
  have hB0 : 0 < B n := by linarith
  set M : ℕ := ⌊b*B n⌋₊ with hM
  set K : ℕ := 2*(n:ℕ)+1 with hK
  have harea : ∀ (x : ST1.F n) L, blueArea (representative x) L ∈ Icc (0:ℝ) 1 := fun x L =>
    ⟨(h2.2.1 n (representative x) L).2.1, (h2.2.1 n (representative x) L).2.2.1⟩
  set I : ℕ → ℕ → ℝ := fun k l =>
    ∫ x, typedLoop k l (fun u => ψ (k/B n, u)) x ∂FiniteModel.finiteModelMeasure n with hI
  have hsplit : ∫ x, loopTest ψ x ∂FiniteModel.finiteModelMeasure n =
      ∑ k ∈ Finset.range (M+1), ∑ l ∈ Finset.range K, I k l := by
    have e : ∀ x : ST1.F n, loopTest ψ x = ∑ k ∈ Finset.range (M+1), ∑ l ∈ Finset.range K,
        typedLoop k l (fun u => ψ (k/B n, u)) x := fun x => by
      refine loopTest_types ψ x (M+1) (fun k hk u hu => hsupp _ u hu fun hc => ?_) (harea x)
      have h6 : (k:ℝ) ≤ b*B n := (div_le_iff₀ hB0).mp hc.2
      have := Nat.le_floor h6
      omega
    simp_rw [e]
    rw [integral_finsetSum _ fun k _ => model_integrable _]
    exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => model_integrable _
  have hrow : ∀ k ∈ Finset.range (M+1),
      |(∑ l ∈ Finset.range K, I k l) - 1/B n * limitDensity ψ (k/B n)| ≤
      A * (∑ l ∈ Finset.range K, (if scaleWindow a b n k ∧ ¬centralWindow k l then
        expectedRingCount n k l else 0)) +
        (if scaleWindow a b n k then tau n k else 0)*(2*η+D*η') := by
    intro k _
    by_cases hw : scaleWindow a b n k
    swap
    · have hz : ∀ l, I k l = 0 := by
        intro l
        have : ∀ x : ST1.F n, typedLoop k l (fun u => ψ (k/B n, u)) x = 0 := by
          intro x
          unfold typedLoop
          refine Finset.sum_eq_zero fun L _ => ?_
          split_ifs
          · exact hsupp _ _ (harea x L) hw
          · rfl
        simp only [hI, this, integral_zero]
      rw [limitDensity, mass_zero hsupp hw]
      simp [hz, hw]
    have hkpos : 1 ≤ k := window_pos ha hB0 hw
    have hKc : ∀ l, centralWindow k l → l < K := by
      intro l hc
      have g := (H₅ n k l m5 hw hc).2.2.2.2.1
      have hn0 : (0:ℝ) < (n:ℕ) := by exact_mod_cast n.pos
      rw [div_le_iff₀ (by positivity)] at g
      have : ((k+l:ℕ):ℝ) ≤ (n:ℕ) := by linarith
      have : k+l ≤ (n:ℕ) := by exact_mod_cast this
      omega
    have e2 : 1/B n * limitDensity ψ (k/B n) = 2*tau n k*∫ v in (0:ℝ)..1, dens ψ (k/B n) v := by
      have hs0 : 0 < (k:ℝ)/B n := ha.trans_le hw.1
      rw [limitDensity, tau]
      field_simp
      ring
    have hr := row_estimate hkpos hKc (I := I k) (X := fun l => A*expectedRingCount n k l)
      (tau_nonneg hB0 k) hη0.le (hD _ hw) (exp_small hη0' (H₄ n k m4 hw).1)
      (fun l hc => H₁ n k l m1 hw hc)
      (fun l _ => typed_integral_le h1 n (by omega) fun x L => by
        have := hA _ hw (blueArea (representative x) L)
        rwa [clip_eq (harea x L)] at this)
    rw [e2, ite_eq_left hw, Finset.mul_sum]
    refine hr.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hc : centralWindow k l <;> simp [hc, hw]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have t1 := tail_finite h1 ha n hB0 (e := eps/(4*A)) (by positivity) (H₃ m m3).le
    (Finset.range (M+1)) (Finset.range K)
  have t2 := tau_sum ha hb hB1
  have t3 := H₂ (B n) hBR
  rw [← hM] at t2 t3
  have c1 : A*(eps/(4*A)) = eps/4 := by field_simp
  have c2 : T*(2*η+D*η') = eps/4 := by rw [hη, hη']; field_simp; norm_num
  have s1 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ A)
  have s2 := mul_le_mul_of_nonneg_right t2 (by positivity : 0 ≤ 2*η+D*η')
  rw [c1, Finset.mul_sum] at s1
  rw [← hT, c2] at s2
  rw [hsplit]
  have := abs_sub_le (∑ k ∈ Finset.range (M+1), ∑ l ∈ Finset.range K, I k l)
    (∑ k ∈ Finset.range (M+1), 1/B n * limitDensity ψ (k/B n)) (limitingIntensity ψ)
  linarith

#print axioms E3_1b_of
end CriticalFK.P85
