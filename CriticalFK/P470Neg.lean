import CriticalFK.P470Tour
import CriticalFK.P229Tip
import IGBlueprint.Lib.ExtWangWuLevelAut
import InteractingSLE.Spec.Supplement.Aux10FullTD

/-! P470, part 10: the side of a negative cut is seen from the tip, and an automorphism of the half-plane which fixes the tip changes `1/z` by an
affine map; so two linked explorations see a cut region on the same side. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P470
open P105 (CutOff)
open InteractingSLE (IsLoewnerTrace)
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (fwdHull fwdMap fwdMapInv)

local notation "ℍₒ" => QuantumZipper.H

/-- An automorphism of the half-plane which fixes the origin. -/
theorem inv_form {M : ℂ → ℂ} (hM : IsConformalBijection M ℍₒ ℍₒ) (h0 : ∀ ε > (0 : ℝ), ∃ z ∈ ℍₒ, ‖z‖ < ε ∧ ‖M z‖ < ε) :
    ∃ α κ : ℝ, 0 < α ∧ ∀ z ∈ ℍₒ, (M z)⁻¹ = α * z⁻¹ + κ := by
  have hne : ∀ z ∈ ℍₒ, z ≠ 0 := fun z hz e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz
  rcases IGBlueprint.Lib.ExtWangWuLevel.aut_cases hM with ⟨a, b, ha, h⟩ | ⟨x, a, b, ha, h⟩
  · have hb : b = 0 := by
      by_contra hb
      have hb' : 0 < |b| := abs_pos.2 hb
      obtain ⟨z, hz, h1, h2⟩ := h0 (|b| / (2 * (a + 1))) (by positivity)
      rw [h z hz] at h2
      have h3 : |b| ≤ ‖(a : ℂ) * z + b‖ + a * ‖z‖ := by
        have := norm_sub_le ((a : ℂ) * z + b) (a * z)
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
        exact this
      have h4 : (|b| / (2 * (a + 1))) * (a + 1) = |b| / 2 := by field_simp
      nlinarith
    refine ⟨a⁻¹, 0, inv_pos.2 ha, fun z hz => ?_⟩
    rw [h z hz, hb]; push_cast; rw [add_zero, add_zero, mul_inv]
  · have hneg : ∀ z : ℂ, InteractingSLE.WangWu.negInv z = -z⁻¹ := fun z => rfl
    have hzx : ∀ z ∈ ℍₒ, z - (x : ℂ) ≠ 0 := fun z hz e => by
      have := congrArg Complex.im e
      simp at this
      have hz' : 0 < z.im := hz
      linarith
    -- the values near the origin force `x ≠ 0` and `b x = -a`
    have key : b * x = -a := by
      by_contra hk
      have hk' : 0 < |b * x + a| := abs_pos.2 fun h => hk (by linarith)
      obtain ⟨z, hz, h1, h2⟩ := h0 (min 1 (|b * x + a| / (2 * (|b| + |x| + 2)))) (lt_min one_pos (by positivity))
      have e : (M z) * (z - x) = b * z - ((b * x + a : ℝ) : ℂ) := by
        rw [h z hz, hneg]; push_cast; field_simp [hzx z hz]; ring
      have h3 : |b * x + a| ≤ |b| * ‖z‖ + ‖M z‖ * (‖z‖ + |x|) := by
        have e2 : ((b * x + a : ℝ) : ℂ) = b * z - (M z) * (z - x) := by rw [e]; ring
        have := congrArg norm e2
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        rw [this]
        refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]) ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        rw [Complex.norm_real, Real.norm_eq_abs]
      set ε := |b * x + a| / (2 * (|b| + |x| + 2)) with hε
      have h4 : ε * (|b| + |x| + 2) = |b * x + a| / 2 := by rw [hε]; field_simp
      have a1 := h1.trans_le (min_le_left _ _)
      have a2 := h1.trans_le (min_le_right _ _)
      have a3 := h2.trans_le (min_le_right _ _)
      have b1 : |b| * ‖z‖ ≤ |b| * ε := mul_le_mul_of_nonneg_left a2.le (abs_nonneg _)
      have b2 : ‖M z‖ * (‖z‖ + |x|) ≤ ε * (1 + |x|) :=
        mul_le_mul a3.le (by linarith) (by positivity) (by positivity)
      have hε0 : 0 < ε := by positivity
      nlinarith
    have hx : x ≠ 0 := fun h => by rw [h, mul_zero] at key; linarith
    have hb : b = -a / x := by field_simp; linarith
    refine ⟨x ^ 2 / a, -x / a, by positivity, fun z hz => ?_⟩
    have h1 := hne z hz
    have h2 := hzx z hz
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have e : M z = -(a * z) / (x * (z - x)) := by
      rw [h z hz, hneg, hb]; push_cast; field_simp; ring
    rw [e, inv_div]; push_cast
    field_simp
    ring

section Late
variable {W : ℝ → ℝ} {η : ℝ → ℂ} {s : ℝ} {U : Set ℂ} (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
include hη hW hW0

/-- Late, a point of the region is seen under a small angle to one side (`P114.late_side` with a bound). -/
theorem late_arg (hs : 0 < s) (c : CutOff W η s U) {q : ℂ} (hq : q ∈ U) :
    ∀ᶠ u in 𝓝[<] s, ‖fwdMap W u q‖ ≤ 2 * (fwdMap W u q).re ∨ ‖fwdMap W u q‖ ≤ -(2 * (fwdMap W u q).re) := by
  obtain ⟨p, hp⟩ : ∃ p, p = η s := ⟨_, rfl⟩
  have hpm : p ∈ η '' Icc 0 s := ⟨s, ⟨hs.le, le_rfl⟩, hp.symm⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ‖q - p‖ := ⟨_, rfl⟩
  have hmp : 0 < m := by
    rw [hm]; exact norm_pos_iff.2 (sub_ne_zero.2 fun e => c.off q hq (e ▸ hpm))
  obtain ⟨R₀, hR₀⟩ := ((InteractingSLE.isBounded_fwdHull hW s).subset c.dead).subset_closedBall p
  obtain ⟨R, hR⟩ : ∃ R, R = max R₀ 1 := ⟨_, rfl⟩
  have hR1 : ∀ z ∈ U, ‖z - p‖ ≤ R := fun z hz => ((dist_eq_norm z p) ▸ Metric.mem_closedBall.1 (hR₀ hz)).trans (hR ▸ le_max_left _ _)
  have hRp : 0 < R := hR ▸ lt_max_of_lt_right one_pos
  obtain ⟨A, hA⟩ : ∃ A, A = max (Real.log R - Real.log m) 0 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ le_max_right _ _
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * A + 1 := ⟨_, rfl⟩
  have hBp : 0 < B := by rw [hB]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = R * Real.exp (-B) := ⟨_, rfl⟩
  have hδp : 0 < δ := by rw [hδ]; positivity
  have hδR : δ < R := by rw [hδ]; exact mul_lt_of_lt_one_right hRp (Real.exp_lt_one_iff.2 (by linarith))
  have hlog : Real.log (R / δ) = B := by
    rw [hδ, div_mul_eq_div_div, div_self hRp.ne', Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]; ring
  have hsmall : Real.pi * ((Real.log R - Real.log ‖q - p‖) / Real.log (R / δ)) ≤ Real.pi / 3 := by
    have h1 : Real.log R - Real.log ‖q - p‖ ≤ A := by rw [← hm]; exact hA ▸ le_max_left _ _
    have h2 : (Real.log R - Real.log ‖q - p‖) / Real.log (R / δ) ≤ 1 / 3 := by
      rw [hlog, div_le_iff₀ hBp]; linarith
    nlinarith [Real.pi_pos]
  have hc : ContinuousWithinAt η (Ici 0) s := hη.2.1 s hs.le
  obtain ⟨r, hr, hrη⟩ := Metric.continuousWithinAt_iff.1 hc δ hδp
  filter_upwards [Ioo_mem_nhdsLT hs, Ioo_mem_nhdsLT (show s - r < s by linarith)] with u hu hur
  have hηδ : ∀ t ∈ Icc u s, ‖η t - p‖ < δ := fun t ht => by
    have := hrη (show t ∈ Ici 0 from hu.1.le.trans ht.1) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1, hur.1])
    rwa [dist_eq_norm, ← hp] at this
  set w := fwdMap W u q with hw
  have him : 0 < w.im := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu.1.le (CutOff.dom hη hW hW0 c hu.1.le hu.2 hq)
  have hre : w.re = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
  have h0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 him.le
  have hπ := Complex.arg_le_pi w
  have hp3 : 0 < Real.pi := Real.pi_pos
  rcases CutOff.one_side hη hW hW0 c hu.1.le hu.2 hpm hδp hδR hηδ hR1 with h | h
  · left
    have h1 := (h q hq).trans hsmall
    have h2 : (1 : ℝ) / 2 ≤ Real.cos w.arg := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
    rw [hre]; nlinarith [norm_nonneg w]
  · right
    have h1 := (h q hq).trans hsmall
    have h2 : (1 : ℝ) / 2 ≤ -Real.cos w.arg := by
      rw [← Real.cos_pi_sub, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
    rw [hre]; nlinarith [norm_nonneg w]

omit hη hW0 in
theorem fwd_cont {z : ℂ} (hz : z ∈ ℍₒ) {t : ℝ} (ht : 0 ≤ t) (hzt : z ∉ fwdHull W t) :
    ContinuousOn (fun u => fwdMap W u z) (Icc 0 t) := by
  obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull ht hz hzt
  exact hv.1.congr fun u hu => QuantumZipper.fwdMap_eq hW hz hv hu

/-- If a point of the region is not seen on the left at last, it is seen on the right at last. -/
theorem late_pos (hs : 0 < s) (c : CutOff W η s U) {q : ℂ} (hq : q ∈ U) (hn : ¬ ∀ᶠ u in 𝓝[<] s, (fwdMap W u q).re < 0) :
    ∀ᶠ u in 𝓝[<] s, 0 < (fwdMap W u q).re := by
  have hpm : η s ∈ η '' Icc 0 s := ⟨s, ⟨hs.le, le_rfl⟩, rfl⟩
  have hmp : 0 < ‖q - η s‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => c.off q hq (e ▸ hpm))
  have h1 := P114.late_side hη hW hW0 hs c hmp
  obtain ⟨a, ha, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).1 (h1.and (Ioo_mem_nhdsLT hs))
  have h3 : ∀ u ∈ Ioo a s, 0 < u ∧ (0 < (fwdMap W u q).re ∨ (fwdMap W u q).re < 0) := fun u hu =>
    ⟨(h2 hu).2.1, (h2 hu).1.imp (fun h => h q hq le_rfl) fun h => h q hq le_rfl⟩
  have hc : ContinuousOn (fun u => (fwdMap W u q).re) (Ioo a s) := fun u hu => by
    obtain ⟨b, hb⟩ := exists_between hu.2
    have h0 := (h3 u hu).1
    have := fwd_cont hW (c.sub hq) (h0.trans hb.1).le (disjoint_left.1 (c.alive b (h0.trans hb.1).le hb.2) hq)
    exact (Complex.continuous_re.comp_continuousOn this).continuousAt (Icc_mem_nhds h0 hb.1) |>.continuousWithinAt
  have h4 : ∃ v ∈ Ioo a s, 0 < (fwdMap W v q).re := by
    by_contra h
    push Not at h
    refine hn ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with u hu
    exact (h3 u hu).2.resolve_left (not_lt.2 (h u hu))
  obtain ⟨v, hv, hv'⟩ := h4
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu
  refine (h3 u hu).2.resolve_right fun hneg => ?_
  obtain ⟨w, hw, e⟩ := isPreconnected_Ioo.intermediate_value hu hv hc ⟨hneg.le, hv'.le⟩
  rcases (h3 w hw).2 with k | k <;> simp only at e <;> linarith

omit hη hW0 in
theorem late_small (hs : 0 < s) (c : CutOff W η s U) {q : ℂ} (hq : q ∈ U) : Tendsto (fun u => fwdMap W u q) (𝓝[<] s) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hc⟩ := Metric.continuousAt_iff.1 (hW.continuousAt (x := s)) (ε / 8) (by positivity)
  set δ := min (r / 2) (min s ((ε / 8) ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show s - δ < s by linarith), Ioo_mem_nhdsLT hs] with u hu hu0
  have h1 : 0 < s - u := sub_pos.2 hu.2
  have h2 : s - u < δ := by linarith [hu.1]
  have hb : ∀ v ∈ Icc (0 : ℝ) (s - u), |W (u + v) - W u| ≤ ε / 4 := fun v hv => by
    have k1 := hc (x := u + v) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2, min_le_left (r / 2) (min s ((ε / 8) ^ 2))])
    have k2 := hc (x := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (r / 2) (min s ((ε / 8) ^ 2))])
    rw [Real.dist_eq, abs_lt] at k1 k2
    rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have hmem : fwdMap W u q ∈ fwdHull (fun r => W (u + r) - W u) (s - u) := by
    have := QuantumZipper.fwdHull_add_diff hW hu0.1.le h1.le
    rw [add_sub_cancel] at this
    exact (this.subset ⟨c.dead hq, disjoint_left.1 (c.alive u hu0.1.le hu.2) hq⟩).2
  have h3 := QuantumZipper.CaraR.fwdHull_subset_closedBall (A := fun r => W (u + r) - W u)
    ((hW.comp (by fun_prop)).sub continuous_const) h1 hb hmem
  rw [mem_closedBall_zero_iff] at h3
  rw [dist_zero_right]
  have h4 : Real.sqrt (s - u) ≤ ε / 8 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact h2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  linarith

/-- The dichotomy of the sides, for `1/z`. -/
theorem late_inv (hs : 0 < s) (c : CutOff W η s U) {q : ℂ} (hq : q ∈ U) :
    ((∀ᶠ u in 𝓝[<] s, (fwdMap W u q).re < 0) ∧ Tendsto (fun u => ((fwdMap W u q)⁻¹).re) (𝓝[<] s) atBot) ∨
      ((∀ᶠ u in 𝓝[<] s, 0 < (fwdMap W u q).re) ∧ Tendsto (fun u => ((fwdMap W u q)⁻¹).re) (𝓝[<] s) atTop) := by
  have h2 := late_arg hη hW hW0 hs c hq
  have h3 := (tendsto_norm_zero.comp (late_small hW hs c hq))
  have h0 : ∀ᶠ u in 𝓝[<] s, 0 < ‖fwdMap W u q‖ := by
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    refine norm_pos_iff.2 fun e => ?_
    have : 0 < (fwdMap W u q).im := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu.1.le (CutOff.dom hη hW hW0 c hu.1.le hu.2 hq)
    rw [e] at this; exact lt_irrefl _ this
  have h4 : Tendsto (fun u => ‖fwdMap W u q‖⁻¹) (𝓝[<] s) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h3, h0⟩)
  have hre : ∀ w : ℂ, 0 < ‖w‖ → (w⁻¹).re = w.re / ‖w‖ ^ 2 := fun w _ => by rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  by_cases hs' : ∀ᶠ u in 𝓝[<] s, (fwdMap W u q).re < 0
  · refine Or.inl ⟨hs', ?_⟩
    refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp (h4.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    filter_upwards [hs', h2, h0] with u a b d
    rw [hre _ d, Function.comp, div_le_iff₀ (by positivity)]
    have : ‖fwdMap W u q‖ ≤ -(2 * (fwdMap W u q).re) := b.resolve_left fun b => by linarith
    field_simp
    linarith
  · have hs2 : ∀ᶠ u in 𝓝[<] s, 0 < (fwdMap W u q).re := late_pos hη hW hW0 hs c hq hs'
    refine Or.inr ⟨hs2, ?_⟩
    refine tendsto_atTop_mono' _ ?_ (h4.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hs2, h2, h0] with u a b d
    rw [hre _ d, le_div_iff₀ (by positivity)]
    have : ‖fwdMap W u q‖ ≤ 2 * (fwdMap W u q).re := b.resolve_right fun b => by linarith
    field_simp
    linarith

end Late
end CriticalFK.P470
