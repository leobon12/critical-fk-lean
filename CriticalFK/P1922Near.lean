import CriticalFK.P1922Sums
import CriticalFK.P1922Step
import CriticalFK.P966Sweeps
import CriticalFK.P580Near

/-! P1922: near a scale the words of all sweeps have at most R T steps and moves of size at most 2 M P; so the rings of
one nuisance sweep are balanced with mass near 1. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1922
open I01 P1751

/-- Near a point the durations and the paths of all sweeps are bounded. -/
theorem scales_near (n : ℕ) (s : ChartScales) : ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∃ V, IsOpen V ∧ s ∈ V ∧
    ∀ S ∈ V, ∀ i < n, S.2.1 i ≤ R ∧ ∀ u ≤ R.toNNReal, ‖S.2.2 i u‖ ≤ M := by
  set R : ℝ := 1 + ∑ i ∈ Finset.range n, |s.2.1 i| with hR
  have hR0 : 0 < R := by positivity
  choose B hB0 hB using fun i => GMCTilings.CadlagPath.exists_bound (s.2.2 i) (R.toNNReal + 1)
  set M : ℝ := 1 + ∑ i ∈ Finset.range n, B i with hM
  have hM0 : 0 < M := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range n) => hB0 i; positivity
  have h : ∀ᶠ S in 𝓝 s, ∀ i ∈ Finset.range n, S.2.1 i ≤ R ∧ ∀ u ≤ R.toNNReal, ‖S.2.2 i u‖ ≤ M := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    have c1 : Continuous fun S : ChartScales => S.2.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have c2 : Continuous fun S : ChartScales => S.2.2 i := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    have h1 : s.2.1 i < R := by
      have := Finset.single_le_sum (fun i _ => abs_nonneg (s.2.1 i)) hi
      linarith [le_abs_self (s.2.1 i)]
    have h2 : B i + 1 ≤ M := by
      have := Finset.single_le_sum (fun i _ => hB0 i) hi
      linarith
    filter_upwards [c1.continuousAt.eventually (eventually_lt_nhds h1),
      c2.continuousAt.eventually (P580.near_path (s.2.2 i) one_pos (R.toNNReal + 1))] with S g1 g2
    refine ⟨g1.le, fun u hu => ?_⟩
    obtain ⟨l, l1, l2⟩ := g2
    have ht : l.symm u ≤ R.toNNReal + 1 := by
      have h3 := l1 (l.symm u)
      rw [l.apply_symm_apply] at h3
      rw [← NNReal.coe_le_coe] at hu ⊢
      push_cast
      linarith [(abs_le.1 h3).1]
    have h4 := l2 _ ht
    rw [l.apply_symm_apply, dist_eq_norm] at h4
    calc ‖S.2.2 i u‖ = ‖(S.2.2 i u - s.2.2 i (l.symm u)) + s.2.2 i (l.symm u)‖ := by rw [sub_add_cancel]
      _ ≤ 1 + B i := (norm_add_le _ _).trans (add_le_add h4 (hB i _ ht))
      _ ≤ M := by linarith
  obtain ⟨V, hV, o, hs⟩ := mem_nhds_iff.1 h
  exact ⟨R, M, hR0, hM0, V, o, hs, fun S hS i hi => hV hS i (Finset.mem_range.2 hi)⟩

/-- The moves of a word whose path is bounded. -/
theorem moves_small {R M P : ℝ} (hP : 1 < P) (hR : 0 < R) {w : List S08.RawMove}
    (h1 : (w.length : ℝ) / F05.peelingTime P ≤ R) (h2 : ∀ u ≤ R.toNNReal, ‖stepWordPath P w u‖ ≤ M) :
    (w.length : ℝ) ≤ R * F05.peelingTime P ∧ ∀ a ∈ w, |(a.2 : ℝ)| ≤ 2 * (M * P) := by
  have hT := P163.clock_pos hP
  have hn : (w.length : ℝ) ≤ R * F05.peelingTime P := (div_le_iff₀ hT).1 h1
  refine ⟨hn, fun a ha => ?_⟩
  let x : ℕ → S08.RawMove := fun j => w.getD j (.left, 0)
  have hx : P966.start w.length x = w := by
    refine List.ext_getElem (by simp [P966.start]) fun i h1 h2 => ?_
    simp [P966.start, x, h2]
  have hb := P966.walk_bound (K := {p | ∀ u ≤ R.toNNReal, ‖p u‖ ≤ M}) hP (fun _ h => h) hR hn (x := x)
    (by rw [hx]; exact h2)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := P966.move_small (hb i hi.le) (hb (i + 1) hi)
  simpa [x, hi] using this

/-- Bernoulli in the extended half line. -/
theorem prod_lower {ε : ℝ} (h1 : ε ≤ 1) (n : ℕ) : ENNReal.ofReal (1 - n * ε) ≤ ENNReal.ofReal (1 - ε) ^ n := by
  rw [← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := one_add_mul_le_pow (a := -ε) (by linarith) n
  calc 1 - n * ε = 1 + n * -ε := by ring
    _ ≤ (1 + -ε) ^ n := this
    _ = _ := by rw [sub_eq_add_neg]

/-- One nuisance sweep: all rings are balanced with mass near 1. -/
theorem sweep_lower {A ε : ℝ} (h1 : ε ≤ 1) (w : List S08.RawMove)
    (h : ∀ a ∈ w, ENNReal.ofReal (1 - ε) ≤ ∑' d, if Fair A d then stepDecorationMass a d else 0) :
    ENNReal.ofReal (1 - w.length * ε) ≤
      ∑' l, if ∀ d ∈ l, Fair A d then decorationLaw w l else 0 := by
  refine (prod_lower h1 _).trans ?_
  have h2 : ENNReal.ofReal (1 - ε) ^ w.length ≤
      (w.map fun a => ∑' d, if Fair A d then stepDecorationMass a d else 0).prod := by
    clear h1
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
      exact mul_le_mul' (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
  refine h2.trans ?_
  rw [← word_sum (fun a d => if Fair A d then stepDecorationMass a d else 0) w]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases hl : l.length = w.length
  · rw [ite_eq_left hl]
    by_cases hf : ∀ d ∈ l, Fair A d
    · rw [ite_eq_left hf, decorationLaw, ite_eq_left hl]
      refine le_of_eq (congrArg List.prod (List.map_congr_left fun q hq => ?_))
      exact ite_eq_left (hf _ (List.of_mem_zip (show (q.1, q.2) ∈ w.zip l from hq)).2)
    · rw [ite_eq_right hf]
      push Not at hf
      obtain ⟨d, hd, hd'⟩ := hf
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      refine le_of_eq (List.prod_eq_zero (List.mem_map.2 ⟨(w[i]'(hl ▸ hi), l[i]), ?_, ite_eq_right hd'⟩))
      exact List.mem_iff_getElem.2 ⟨i, by simp [hi, hl ▸ hi], by simp⟩
  · rw [ite_eq_right hl]; exact zero_le

/-- The error goes to 0. -/
theorem error_lim {b : ℝ} (hb : 0 < b) : Tendsto (fun P : ℝ => P ^ 4 * Real.exp (-b * √P)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 b hb).comp Real.tendsto_sqrt_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with P hP
  have e : √P ^ (8 : ℝ) = P ^ 4 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show 8 = 2 * 4 from rfl, pow_mul, Real.sq_sqrt hP]
  simp only [Function.comp, e]

/-- The error of one move at the scale p. -/
def moveError (B M p : ℝ) : ℝ := B * (2 * M + 3) ^ 3 * (p ^ 3 * Real.exp (-(12 * (2 * M + 2))⁻¹ * √p))

theorem error_le {B M p : ℝ} (hB : 0 < B) (hM : 0 < M) (hp : 1 < p) :
    B * ((2 * M + 2) * p + 1) ^ 3 * Real.exp (-((p ^ (3/4 : ℝ)) ^ 2 / (12 * ((2 * M + 2) * p)))) ≤ moveError B M p := by
  have hp0 : 0 < p := by linarith
  have e3 : (p ^ (3/4 : ℝ)) ^ 2 = p * √p := by
    have h1 : p * √p = p ^ (1 + 1/2 : ℝ) := by rw [Real.rpow_add hp0, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have e4 : -((p ^ (3/4 : ℝ)) ^ 2 / (12 * ((2 * M + 2) * p))) = -(12 * (2 * M + 2))⁻¹ * √p := by
    rw [e3]; field_simp
  have h5 : (2 * M + 2) * p + 1 ≤ (2 * M + 3) * p := by linarith
  rw [e4]
  calc _ ≤ B * ((2 * M + 3) * p) ^ 3 * Real.exp (-(12 * (2 * M + 2))⁻¹ * √p) := by gcongr
    _ = _ := by unfold moveError; ring

/-- One word near a scale. -/
theorem word_good {B : ℝ} (hB : 0 < B)
    (hmass : ∀ N A : ℝ, 0 ≤ N → 0 < A → A ≤ 3 / 4 * N → ∀ a : S08.RawMove, (a.2 : ℝ) + 2 ≤ N →
      (∑' d, if Fair A d then 0 else stepDecorationMass a d) ≤
        ENNReal.ofReal (B * (N + 1) ^ 3 * Real.exp (-(A ^ 2 / (12 * N)))))
    {R M p : ℝ} (hR : 0 < R) (hM : 0 < M) (hp : Real.exp 1 ≤ p) (h1 : moveError B M p ≤ 1) {w : List S08.RawMove}
    (hl : (w.length : ℝ) ≤ R * F05.peelingTime p) (hw : ∀ a ∈ w, |(a.2 : ℝ)| ≤ 2 * (M * p)) :
    ENNReal.ofReal (1 - Real.pi ^ 2 / 2 * R * (p * moveError B M p)) ≤
      ∑' l, if ∀ d ∈ l, Fair (p ^ (3/4 : ℝ)) d then decorationLaw w l else 0 := by
  have hp0 : 0 < p := (Real.exp_pos 1).trans_le hp
  have hp1 : 1 < p := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h0 : 0 ≤ moveError B M p := by unfold moveError; positivity
  have hT : F05.peelingTime p ≤ Real.pi ^ 2 / 2 * p :=
    div_le_self (by positivity) ((Real.le_log_iff_exp_le hp0).2 hp)
  have hA : p ^ (3/4 : ℝ) ≤ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le hp1.le (show (3/4 : ℝ) ≤ 1 by norm_num)
  have hMp : 0 < M * p := by positivity
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (sweep_lower h1 w fun a ha => fair_mass h0 a ?_)
  · have : (w.length : ℝ) * moveError B M p ≤ R * (Real.pi ^ 2 / 2 * p) * moveError B M p :=
      mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left hT hR.le)) h0
    linarith
  · refine (hmass ((2 * M + 2) * p) _ (by positivity) (by positivity) (by linarith) a ?_).trans
      (ENNReal.ofReal_le_ofReal (error_le hB hM hp1))
    have := (abs_le.1 (hw a ha)).2
    linarith

theorem error_tendsto (B M C : ℝ) (hM : 0 < M) :
    Tendsto (fun p : ℝ => C * (p * moveError B M p)) atTop (𝓝 0) := by
  have h := (error_lim (b := (12 * (2 * M + 2))⁻¹) (by positivity)).const_mul (C * (B * (2 * M + 3) ^ 3))
  rw [mul_zero] at h
  exact h.congr fun p => by unfold moveError; ring

end CriticalFK.P1922
