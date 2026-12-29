import CriticalFK.P162Adapters
import GMCTilings.Skorokhod.Topology

/-! P443: a path is led continuously to a prescribed end value. This map is continuous in J1 at
EVERY path, jointly in the path, the end value and a linear change of time. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P443

abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma cadlag_blend {x : ℝ≥0 → E2} (hx : IsCadlag x) {φ : ℝ≥0 → ℝ} (hφ : Continuous φ) (ζ : E2) :
    IsCadlag (fun u => ζ + φ u • (x u - ζ)) where
  isRightContinuous u := by
    have h1 : Tendsto x (𝓝[>] u) (𝓝 (x u)) := hx.isRightContinuous u
    have h2 : Tendsto φ (𝓝[>] u) (𝓝 (φ u)) := (hφ.tendsto u).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.add (h2.smul (h1.sub tendsto_const_nhds))
  tendsto_nhdsLT u := by
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT u
    have h2 : Tendsto φ (𝓝[<] u) (𝓝 (φ u)) := (hφ.tendsto u).mono_left nhdsWithin_le_nhds
    exact ⟨_, tendsto_const_nhds.add (h2.smul (hl.sub tendsto_const_nhds))⟩

lemma cadlag_scale {x : ℝ≥0 → E2} (hx : IsCadlag x) (c : ℝ≥0) : IsCadlag (fun u => x (c * u)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul]; exact IsCadlag.const
  have hc' : 0 < c := pos_iff_ne_zero.2 hc
  have hcont : Continuous fun u : ℝ≥0 => c * u := by fun_prop
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have h1 : Tendsto x (𝓝[>] (c * u)) (𝓝 (x (c * u))) := hx.isRightContinuous (c * u)
    refine h1.comp (tendsto_nhdsWithin_iff.2
      ⟨(hcont.tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact mul_lt_mul_of_pos_left hv hc'
  · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (c * u)
    refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2
      ⟨(hcont.tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact mul_lt_mul_of_pos_left hv hc'

/-- The path `p(c u)`, multiplied into the end value `ζ` by the weight `φ`. -/
def blend (φ : C(ℝ≥0, ℝ)) (c : ℝ≥0) (ζ : E2) (p : S08.VectorPath) : S08.VectorPath :=
  ⟨fun u => ζ + φ u • (p (c * u) - ζ), cadlag_blend (cadlag_scale p.cadlag c) φ.continuous ζ⟩

lemma blend_apply (φ : C(ℝ≥0, ℝ)) (c : ℝ≥0) (ζ : E2) (p : S08.VectorPath) (u : ℝ≥0) :
    blend φ c ζ p u = ζ + φ u • (p (c * u) - ζ) := rfl

lemma measurable_blend (φ : C(ℝ≥0, ℝ)) (c : ℝ≥0) (ζ : E2) : Measurable (blend φ c ζ) := by
  refine GMCTilings.CadlagPath.measurable_of_forall_eval fun u => ?_
  have h : Measurable fun p : S08.VectorPath => p (c * u) :=
    GMCTilings.CadlagPath.measurable_eval (c * u)
  exact measurable_const.add ((h.sub measurable_const).const_smul (φ u))

/-- Value at a moving time which tends to a time of continuity. -/
lemma tendsto_eval {X : ℕ → S08.VectorPath} {x : S08.VectorPath} (hX : Tendsto X atTop (𝓝 x))
    {e : ℕ → ℝ≥0} {t : ℝ≥0} (he : Tendsto e atTop (𝓝 t)) (hc : ContinuousAt (fun s => x s) t) :
    Tendsto (fun n => X n (e n)) atTop (𝓝 (x t)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  have hη : 0 < min (ε / 4) (δ / 4) := by positivity
  have hη' : 0 < min (δ / 4) 1 := by positivity
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hX _ hη (t + δ.toNNReal),
    (Metric.tendsto_nhds.1 he) _ hη'] with n hn hen
  obtain ⟨l, hl, hx⟩ := hn
  set u := l.symm (e n) with hu
  have hlu : l u = e n := l.apply_symm_apply _
  have h1 : dist u (e n) ≤ δ / 4 := by
    rw [NNReal.dist_eq, abs_sub_comm, ← hlu]
    exact (hl u).trans (min_le_right _ _)
  have h2 : dist u t < δ := by
    have := dist_triangle u (e n) t
    have := min_le_left (δ / 4) 1
    linarith
  have h3 : u ≤ t + δ.toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
    rw [NNReal.dist_eq] at h2
    linarith [(abs_lt.1 h2).2]
  have h4 := hx u h3
  rw [hlu] at h4
  have h5 := hcont h2
  have := dist_triangle (X n (e n)) (x u) (x t)
  have := min_le_left (ε / 4) (δ / 4)
  linarith

lemma blend_diff (ζ ζ' a b : E2) {s s' : ℝ} (h0 : 0 ≤ s') (h1 : s' ≤ 1) :
    dist (ζ' + s' • (a - ζ')) (ζ + s • (b - ζ)) ≤
      dist ζ' ζ + dist a b + |s' - s| * (‖ζ‖ + ‖b‖) := by
  have e : ζ' + s' • (a - ζ') - (ζ + s • (b - ζ)) =
      (1 - s') • (ζ' - ζ) + s' • (a - b) + (s' - s) • (b - ζ) := by module
  rw [dist_eq_norm, e, dist_eq_norm, dist_eq_norm]
  have n1 : ‖(1 - s') • (ζ' - ζ)‖ ≤ ‖ζ' - ζ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have n2 : ‖s' • (a - b)‖ ≤ ‖a - b‖ := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have n3 : ‖(s' - s) • (b - ζ)‖ ≤ |s' - s| * (‖ζ‖ + ‖b‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have := norm_sub_le b ζ
    gcongr; linarith
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)

/-- Joint J1 continuity, with no condition on the limit path. -/
theorem tendsto_blend {φ : C(ℝ≥0, ℝ)} (h0 : ∀ u, 0 ≤ φ u) (h1 : ∀ u, φ u ≤ 1) {L : ℝ}
    (hL : 0 ≤ L) (hφ : ∀ u v : ℝ≥0, |φ u - φ v| ≤ L * |(u : ℝ) - v|)
    {X : ℕ → S08.VectorPath} {x : S08.VectorPath} (hX : Tendsto X atTop (𝓝 x))
    {c : ℕ → ℝ≥0} {t : ℝ≥0} (ht : 0 < t) (hc : Tendsto c atTop (𝓝 t))
    {ζ : ℕ → E2} {ζ₀ : E2} (hζ : Tendsto ζ atTop (𝓝 ζ₀)) :
    Tendsto (fun n => blend φ (c n) (ζ n) (X n)) atTop (𝓝 (blend φ t ζ₀ x)) := by
  refine GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.2 fun ε hε T => ?_
  obtain ⟨B, hB0, hB⟩ := GMCTilings.CadlagPath.exists_bound x (t * T)
  have ht' : (0 : ℝ) < t := ht
  set M : ℝ := L * (‖ζ₀‖ + B) + 1 with hM
  have hM0 : 0 < M := by positivity
  set κ : ℝ := min ε (ε / (4 * M)) with hκ
  have hκ0 : 0 < κ := by positivity
  set η : ℝ := min (ε / 4) (κ * t / 4) with hηd
  have hη : 0 < η := by positivity
  have hs : 0 < min ((t : ℝ) / 2) (κ * t / (4 * (T + 1))) := by positivity
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hX η hη (t * T),
    (Metric.tendsto_nhds.1 hc) _ hs, (Metric.tendsto_nhds.1 hζ) (ε / 4) (by positivity)]
    with n hn hcn hζn
  obtain ⟨l, hl, hx⟩ := hn
  rw [NNReal.dist_eq] at hcn
  have hc1 : |(c n : ℝ) - t| < t / 2 := hcn.trans_le (min_le_left _ _)
  have hc2 : |(c n : ℝ) - t| * (T + 1) ≤ κ * t / 4 := by
    have h := (hcn.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hcp : (t : ℝ) / 2 < c n := by linarith [(abs_lt.1 hc1).1]
  have hcn0 : 0 < c n := by
    rw [← NNReal.coe_pos]; linarith
  -- the change of time `λ (t u) / c`
  let m : ℝ≥0 ≃o ℝ≥0 := ((OrderIso.mulLeft₀ t ht).trans l).trans (OrderIso.mulLeft₀ (c n) hcn0).symm
  have hm : ∀ u, c n * m u = l (t * u) := fun u =>
    (OrderIso.mulLeft₀ (c n) hcn0).apply_symm_apply (l (t * u))
  have hmu : ∀ u ≤ T, |(m u : ℝ) - u| ≤ κ := by
    intro u hu
    have hu' : (u : ℝ) ≤ T := by exact_mod_cast hu
    have e1 : (c n : ℝ) * m u = l (t * u) := by exact_mod_cast hm u
    have e2 := hl (t * u)
    rw [NNReal.coe_mul] at e2
    have e3 : (c n : ℝ) * ((m u : ℝ) - u) = ((l (t * u) : ℝ) - t * u) + (t - c n) * u := by
      rw [mul_sub, e1]; ring
    have e4 : (c n : ℝ) * |(m u : ℝ) - u| ≤ κ * t / 2 := by
      rw [← abs_of_pos (show (0 : ℝ) < c n by linarith), ← abs_mul, e3]
      refine (abs_add_le _ _).trans ?_
      have f1 : |((t : ℝ) - c n) * u| ≤ |(c n : ℝ) - t| * (T + 1) := by
        rw [abs_mul, abs_sub_comm, abs_of_nonneg (NNReal.coe_nonneg u)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have f2 : η ≤ κ * t / 4 := min_le_right _ _
      linarith
    have e5 : (t : ℝ) / 2 * |(m u : ℝ) - u| ≤ (c n : ℝ) * |(m u : ℝ) - u| := by gcongr
    have e6 : (t : ℝ) / 2 * |(m u : ℝ) - u| ≤ t / 2 * κ := by linarith
    exact le_of_mul_le_mul_left e6 (by positivity)
  refine ⟨GMCTilings.truncIso m T, fun u => (GMCTilings.abs_truncIso_sub_le hmu u).trans
    (min_le_left _ _), fun u hu => ?_⟩
  rw [GMCTilings.truncIso_apply, GMCTilings.truncFun_of_le m hu, blend_apply, blend_apply, hm]
  refine (blend_diff ζ₀ (ζ n) _ _ (h0 _) (h1 _)).trans ?_
  have g1 := hx (t * u) (mul_le_mul_right hu t)
  have g2 := hB (t * u) (mul_le_mul_right hu t)
  have g3 : |φ (m u) - φ u| * (‖ζ₀‖ + ‖x (t * u)‖) ≤ ε / 4 := by
    calc _ ≤ L * κ * (‖ζ₀‖ + B) := by
          gcongr
          exact (hφ _ _).trans (by gcongr; exact hmu u hu)
      _ = κ * (L * (‖ζ₀‖ + B)) := by ring
      _ ≤ ε / (4 * M) * M := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε / 4 := by field_simp
  have g4 : η ≤ ε / 4 := min_le_left _ _
  linarith

/-- Uniform closeness before a large time gives closeness in the metric of J1. -/
lemma edist_le_of_uniform {p q : S08.VectorPath} {r : ℝ} (N : ℕ)
    (h : ∀ u, dist (p u) (q u) ≤ r) : edist p q ≤ ENNReal.ofReal r + 2⁻¹ ^ N :=
  (GMCTilings.CadlagPath.edist_le_luDist p q).trans
    (GMCTilings.CadlagPath.luDist_le_of_forall_le fun u _ => by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h u))

/-- The weight: one up to `1 - δ`, zero from `1 - δ/2` on. -/
def ramp (δ : ℝ) : C(ℝ≥0, ℝ) :=
  ⟨fun u => max 0 (min 1 ((1 - δ / 2 - u) * (2 / δ))), by fun_prop⟩

lemma ramp_apply (δ : ℝ) (u : ℝ≥0) :
    ramp δ u = max 0 (min 1 ((1 - δ / 2 - u) * (2 / δ))) := rfl

lemma ramp_nonneg (δ : ℝ) (u : ℝ≥0) : 0 ≤ ramp δ u := le_max_left _ _

lemma ramp_le_one (δ : ℝ) (u : ℝ≥0) : ramp δ u ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_one {δ : ℝ} (hδ : 0 < δ) {u : ℝ≥0} (h : (u : ℝ) ≤ 1 - δ) : ramp δ u = 1 := by
  have : 1 ≤ (1 - δ / 2 - u) * (2 / δ) := by
    calc (1 : ℝ) = δ / 2 * (2 / δ) := by field_simp
      _ ≤ _ := by gcongr; linarith
  rw [ramp_apply, min_eq_left this, max_eq_right zero_le_one]

lemma ramp_zero {δ : ℝ} (hδ : 0 < δ) {u : ℝ≥0} (h : 1 - δ / 2 ≤ (u : ℝ)) : ramp δ u = 0 := by
  have : (1 - δ / 2 - u) * (2 / δ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [ramp_apply, max_eq_left ((min_le_right _ _).trans this)]

lemma ramp_lipschitz {δ : ℝ} (hδ : 0 < δ) (u v : ℝ≥0) :
    |ramp δ u - ramp δ v| ≤ 2 / δ * |(u : ℝ) - v| := by
  rw [ramp_apply, ramp_apply, max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
  refine (abs_min_sub_min_le_max _ (1 : ℝ) _ (1 : ℝ)).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_mul, abs_mul,
    abs_of_pos (show 0 < 2 / δ by positivity), mul_comm]
  refine le_of_eq (congrArg _ ?_)
  rw [abs_sub_comm]
  exact congrArg _ (by ring)

/-- A path which is near `ζ` from `1 - δ` on is uniformly near its blend. -/
lemma dist_blend_le {δ : ℝ} (hδ : 0 < δ) {ζ : E2} {p : S08.VectorPath} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ u : ℝ≥0, 1 - δ < (u : ℝ) → dist (p u) ζ ≤ r) (u : ℝ≥0) :
    dist (p u) (blend (ramp δ) 1 ζ p u) ≤ r := by
  rw [blend_apply, one_mul]
  rcases le_or_gt (u : ℝ) (1 - δ) with hu | hu
  · rw [ramp_one hδ hu, one_smul, add_sub_cancel, dist_self]; exact hr
  · have e : p u - (ζ + ramp δ u • (p u - ζ)) = (1 - ramp δ u) • (p u - ζ) := by module
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by linarith [ramp_le_one δ u]),
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (by linarith [ramp_nonneg δ u])).trans (h u hu)

end CriticalFK.P443
