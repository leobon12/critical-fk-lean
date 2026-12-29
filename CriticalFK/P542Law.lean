import CriticalFK.P542Raw
import CriticalFK.P515
import CriticalFK.P538RawStages
import CriticalFK.P557Record

/-! P542: a bound on the rings passes from one raw extraction to another with the same laws of the stages. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

/-- The ring between 6s/5 and 9s/5 around z, as an image of the standard closed ring. -/
def ringPt (z : ℂ) (s : ℝ) (w : ClosedRing) : ℂ := z + ((s * (3 / 5 + 3 / 5 * ‖w.1‖) / ‖w.1‖ : ℝ) : ℂ) * w.1

theorem ringPt_dist {z : ℂ} {s : ℝ} (hs : 0 < s) (w : ClosedRing) :
    dist (ringPt z s w) z = s * (3 / 5 + 3 / 5 * ‖w.1‖) := by
  have h1 : 0 < ‖w.1‖ := lt_of_lt_of_le one_pos w.2.1
  rw [ringPt, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  field_simp

theorem ringPt_surj {z : ℂ} {s : ℝ} (hs : 0 < s) {p : ℂ} (h1 : 6 / 5 * s ≤ dist p z) (h2 : dist p z ≤ 9 / 5 * s) :
    ∃ w : ClosedRing, ringPt z s w = p ∧ dist p z = s * (3 / 5 + 3 / 5 * ‖w.1‖) := by
  have hd : 0 < dist p z := lt_of_lt_of_le (by positivity) h1
  set d := dist p z with hdd
  let a : ℝ := (5 / 3 * (d / s) - 1)
  have ha1 : 1 ≤ a := by
    have : 6 / 5 ≤ d / s := (le_div_iff₀ hs).2 h1
    simp only [a]; linarith
  have ha2 : a ≤ 2 := by
    have : d / s ≤ 9 / 5 := (div_le_iff₀ hs).2 h2
    simp only [a]; linarith
  have hn : ‖((a / d : ℝ) : ℂ) * (p - z)‖ = a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, ← hdd]
    field_simp
  have he : s * (3 / 5 + 3 / 5 * a) = d := by simp only [a]; field_simp; ring
  refine ⟨⟨((a / d : ℝ) : ℂ) * (p - z), by rw [hn]; exact ⟨ha1, ha2⟩⟩, ?_, by simp only [hn]; exact he.symm⟩
  simp only [ringPt, hn, he]
  have h3 : ((d / a : ℝ) : ℂ) * (((a / d : ℝ) : ℂ) * (p - z)) = p - z := by
    rw [← mul_assoc, ← Complex.ofReal_mul, show d / a * (a / d) = 1 by field_simp]; simp
  rw [h3]; ring

theorem ringPt_injective (z : ℂ) {s : ℝ} (hs : 0 < s) : Function.Injective (ringPt z s) := by
  intro v w h
  have h1 := ringPt_dist (z := z) hs v
  rw [h, ringPt_dist hs w] at h1
  have h2 : ‖w.1‖ = ‖v.1‖ := by have := mul_left_cancel₀ hs.ne' h1; linarith
  have h3 : 0 < ‖v.1‖ := lt_of_lt_of_le one_pos v.2.1
  have h4 : ((s * (3 / 5 + 3 / 5 * ‖v.1‖) / ‖v.1‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  simp only [ringPt, h2] at h
  exact Subtype.ext (mul_left_cancel₀ h4 (add_left_cancel h))

def ringMap (z : ℂ) (s : ℝ) : C(ClosedRing, ST1.Sphere) :=
  ⟨fun w => pt (ringPt z s w), OnePoint.continuous_coe.comp (by
    unfold ringPt
    refine continuous_const.add ((Complex.continuous_ofReal.comp ?_).mul continuous_subtype_val)
    refine Continuous.div (by fun_prop) (by fun_prop) fun w => ?_
    exact (lt_of_lt_of_le one_pos w.2.1).ne')⟩

/-- The narrow ring in the chart f. -/
def stageRing (z : ℂ) (s : ℝ) (f : SphereContinuous) : JordanRing ST1.Sphere := ⟨f.comp (ringMap z s)⟩

def stageLength (z : ℂ) (s : ℝ) (f : SphereContinuous) : ℝ≥0∞ :=
  extremalLength roundArea (stageRing z s f).through

theorem ringMap_injective (z : ℂ) {s : ℝ} (hs : 0 < s) : Function.Injective (ringMap z s) := fun _ _ h =>
  ringPt_injective z hs (OnePoint.coe_injective h)

theorem stageRing_jordan (z : ℂ) {s : ℝ} (hs : 0 < s) (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    (stageRing z s ⟨f, f.continuous⟩).Jordan := f.injective.comp (ringMap_injective z hs)

/-- The Borel event that the narrow ring has extremal length at least e. -/
theorem measurableSet_stage (z : ℂ) (s : ℝ) (e : ℝ≥0∞) :
    MeasurableSet {t : P557.ChartStage | (stageRing z s t).Jordan ∧ e ≤ stageLength z s t} := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have _ : BorelSpace SphereContinuous := ⟨rfl⟩
  let _ : MeasurableSpace C(ClosedRing, ST1.Sphere) := borel _
  have _ : BorelSpace C(ClosedRing, ST1.Sphere) := ⟨rfl⟩
  have h1 : Measurable fun f : SphereContinuous => f.comp (ringMap z s) :=
    (ContinuousMap.continuous_precomp (ringMap z s)).measurable
  let J : Set SphereContinuous := {f | (stageRing z s f).Jordan}
  have hJ : MeasurableSet J := h1 P515.measurableSet_injective_sphere
  have hr : Measurable (stageRing z s) := measurable_comap_iff.2 h1
  have hm : Measurable fun f : J => stageLength z s f.1 :=
    (P515.sphere_ring_flow (fun f : J => stageRing z s f.1) (hr.comp measurable_subtype_coe) fun f => f.2).1
  have h2 : MeasurableSet {f | f ∈ J ∧ e ≤ stageLength z s f} := by
    have : {f | f ∈ J ∧ e ≤ stageLength z s f} = Subtype.val '' ((fun f : J => stageLength z s f.1) ⁻¹' Ici e) := by
      ext f; simp [and_comm]
    rw [this]; exact hJ.subtype_image (hm measurableSet_Ici)
  exact h2

theorem through_of {z : ℂ} {s : ℝ} (hs : 0 < s) (f : ST1.Sphere ≃ₜ ST1.Sphere) {γ : Curve ST1.Sphere} {p : Curve ℂ}
    (hp : p ∈ (narrow z s).through) (he : ∀ t, γ t = f (pt (p t))) :
    γ ∈ (stageRing z s ⟨f, f.continuous⟩).through := by
  have hb := through_bounds (r := narrow z s) (by change 6 / 5 * s ≤ 9 / 5 * s; linarith) hp
  have hc := fun t => ringPt_surj (z := z) hs (hb.2.2 t).1 (hb.2.2 t).2
  have hg : ∀ {t : Time} {w : ClosedRing}, ringPt z s w = p t → (stageRing z s ⟨f, f.continuous⟩).map w = γ t :=
    fun {t w} h => by rw [he, ← h]; rfl
  refine ⟨?_, ?_, fun t h0 h1 => ?_⟩
  · obtain ⟨w, h1, h2⟩ := hc ⟨0, by norm_num⟩
    refine ⟨w, ?_, hg h1⟩
    have h3 := hb.1; change dist _ z = 6 / 5 * s at h3
    rw [h3] at h2
    have := mul_left_cancel₀ hs.ne' ((mul_comm s _).trans h2)
    change ‖w.1‖ = 1; linarith
  · obtain ⟨w, h1, h2⟩ := hc ⟨1, by norm_num⟩
    refine ⟨w, ?_, hg h1⟩
    have h3 := hb.2.1; change dist _ z = 9 / 5 * s at h3
    rw [h3] at h2
    have := mul_left_cancel₀ hs.ne' ((mul_comm s _).trans h2)
    change ‖w.1‖ = 2; linarith
  · obtain ⟨w, h2, h3⟩ := hc t
    refine ⟨w, ?_, hg h2⟩
    obtain ⟨h4, h5⟩ := hp.2.2 t h0 h1
    change 6 / 5 * s < dist _ z at h4
    change dist _ z < 9 / 5 * s at h5
    rw [h3, mul_comm s] at h4 h5
    have h6 := lt_of_mul_lt_mul_right h4 hs.le
    have h7 := lt_of_mul_lt_mul_right h5 hs.le
    exact ⟨by linarith, by linarith⟩

theorem ringFam_of_through {z : ℂ} {s R : ℝ} (hz : Allowed R z s) (f : ST1.Sphere ≃ₜ ST1.Sphere)
    {γ : Curve ST1.Sphere} (h : γ ∈ (stageRing z s ⟨f, f.continuous⟩).through) : γ ∈ ringFam f R (narrow z s) := by
  have hs := hz.1
  have hw : ∀ w : ClosedRing, ringPt z s w ∈ Metric.ball (0 : ℂ) R := fun w => hz.2.1 (by
    rw [Metric.mem_closedBall, ringPt_dist hs]; nlinarith [w.2.2])
  let q : ST1.Sphere → ℂ := fun x => planeExtension R (f.symm x)
  have hq : ∀ w : ClosedRing, q ((stageRing z s ⟨f, f.continuous⟩).map w) = ringPt z s w := fun w => by
    change planeExtension R (f.symm (f (pt (ringPt z s w)))) = _
    rw [f.symm_apply_apply, P516.planeExtension_eq R _ (by simpa using (Metric.mem_ball.1 (hw w)).le)]
  have hall : ∀ t, ∃ w : ClosedRing, (stageRing z s ⟨f, f.continuous⟩).map w = γ t := fun t => by
    by_cases ht0 : (t : ℝ) = 0
    · obtain ⟨w, -, h1⟩ := h.1
      exact ⟨w, h1.trans (congrArg γ (Subtype.ext ht0.symm))⟩
    by_cases ht1 : (t : ℝ) = 1
    · obtain ⟨w, -, h1⟩ := h.2.1
      exact ⟨w, h1.trans (congrArg γ (Subtype.ext ht1.symm))⟩
    obtain ⟨w, -, h1⟩ := h.2.2 t (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) (lt_of_le_of_ne t.2.2 ht1)
    exact ⟨w, h1⟩
  refine ⟨?_, ?_, ?_, fun t h0 h1 => ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨w, h1⟩ := hall t
    exact ⟨pt (ringPt z s w), mem_image_of_mem _ (hw w), h1⟩
  · obtain ⟨w, h2, h1⟩ := h.1
    change dist (q (γ _)) z = 6 / 5 * s
    change ‖w.1‖ = 1 at h2
    rw [← h1, hq, ringPt_dist hs, h2]; ring
  · obtain ⟨w, h2, h1⟩ := h.2.1
    change dist (q (γ _)) z = 9 / 5 * s
    change ‖w.1‖ = 2 at h2
    rw [← h1, hq, ringPt_dist hs, h2]; ring
  · obtain ⟨w, ⟨h2, h3⟩, h4⟩ := h.2.2 t h0 h1
    change 6 / 5 * s < dist (q (γ t)) z ∧ dist (q (γ t)) z < 9 / 5 * s
    rw [← h4, hq, ringPt_dist hs]
    exact ⟨by nlinarith, by nlinarith⟩

theorem ring_le_stage {z : ℂ} {s R : ℝ} (hz : Allowed R z s) (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    extremalLength roundArea (ringFam f R (narrow z s)) ≤ stageLength z s ⟨f, f.continuous⟩ :=
  P30.comparison' roundArea fun γ hγ => ⟨γ, ringFam_of_through hz f hγ, ContinuousMap.id _, Or.inl monotone_id, rfl⟩

theorem stage_le_test {z : ℂ} {s : ℝ} (hs : 0 < s) (f : ST1.Sphere ≃ₜ ST1.Sphere) {q k : ℕ}
    (h : Forces q k z s) : stageLength z s ⟨f, f.continuous⟩ ≤ extremalLength roundArea (testFam f q k) := by
  refine P30.comparison' roundArea fun γ hγ => ?_
  obtain ⟨g, hg, p, hp, he⟩ := h _ hγ
  exact ⟨γ.comp g, through_of hs f hp fun t => by rw [← he]; exact (f.apply_symm_apply _).symm, g, hg, rfl⟩

/-- What holds eventually for one extraction holds for the limits of the tests of the other. -/
theorem testBound_transfer {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} (hx : IsRawChartExtraction x) (hy : IsRawChartExtraction y) {r : ℕ → ℕ}
    (hr : StrictMono r) (hxy : SameChartLaws x y r) (hl : HasRawELLimits x (fun _ => 1)) {R c : ℝ}
    (h : ∀ᵐ ω ∂y.primary.law, ∀ z s, Allowed R z s → ∀ᶠ j in atTop,
      ENNReal.ofReal c ≤ extremalLength roundArea (ringFam (primaryCoordinate y.primary ω j) R (narrow z s))) :
    ∀ᵐ ω ∂x.primary.law, TestBound R c fun q k => liminf (fun j =>
        extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k)) atTop := by
  have hPx := P515.raw_probability hx
  have hPy := P515.raw_probability hy
  -- for one ring: infinitely often along r
  have key : ∀ z s, Allowed R z s → ∀ᵐ ω ∂x.primary.law, ∃ᶠ j in atTop, ENNReal.ofReal c ≤
      stageLength z s ⟨primaryCoordinate x.primary ω (r j), (primaryCoordinate x.primary ω (r j)).continuous⟩ := by
    intro z s hz
    let S : Set P557.ChartStage := {t | (stageRing z s t).Jordan ∧ ENNReal.ofReal c ≤ stageLength z s t}
    have hS : MeasurableSet S := measurableSet_stage z s _
    have hSx : ∀ j, MeasurableSet (P557.chartStage x (r j) ⁻¹' S) := fun j => P557.chartStage_measurable hx _ hS
    have hSy : ∀ j, MeasurableSet (P557.chartStage y j ⁻¹' S) := fun j => P557.chartStage_measurable hy _ hS
    have hlaw : ∀ j, x.primary.law (P557.chartStage x (r j) ⁻¹' S) = y.primary.law (P557.chartStage y j ⁻¹' S) := fun j => by
      rw [← Measure.map_apply (P557.chartStage_measurable hx _) hS, ← Measure.map_apply (P557.chartStage_measurable hy _) hS]
      exact congrArg (fun μ : Measure P557.ChartStage => μ S) (hxy.2 j).symm
    have hy1 : ∀ᵐ ω ∂y.primary.law, ∀ᶠ j in atTop, ω ∈ P557.chartStage y j ⁻¹' S := by
      filter_upwards [h] with ω hω
      filter_upwards [hω z s hz] with j hj
      exact ⟨stageRing_jordan z hz.1 _, hj.trans (ring_le_stage hz _)⟩
    have hy2 : Tendsto (fun j => y.primary.law (P557.chartStage y j ⁻¹' S)) atTop (𝓝 1) := by
      have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := y.primary.law) atTop
        (A := univ) MeasurableSet.univ hSy (hy1.mono fun ω hω => hω.mono fun j hj => by simpa using hj)
      rwa [measure_univ] at this
    have hx2 : ∀ᵐ ω ∂x.primary.law, ∃ᶠ j in atTop, ω ∈ P557.chartStage x (r j) ⁻¹' S := by
      let A : ℕ → Set Ω := fun j => P557.chartStage x (r j) ⁻¹' S
      have h1 : 1 ≤ x.primary.law (limsup A atTop) := by
        refine le_of_forall_lt fun e he => ?_
        obtain ⟨e', h2, h3⟩ := exists_between he
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hy2.eventually_const_le h3)
        refine h2.trans_le ?_
        rw [← limsup_nat_add A N]
        exact IGBlueprint.Lib.N27_1.le_measure_limsup (fun n => hSx (n + N)) fun n => by
          rw [show x.primary.law (A (n + N)) = _ from hlaw (n + N)]; exact hN _ (Nat.le_add_left _ _)
      have h2 : MeasurableSet (limsup A atTop) := MeasurableSet.measurableSet_limsup hSx
      filter_upwards [(mem_ae_iff_prob_eq_one h2).2 (le_antisymm prob_le_one h1)] with ω hω
      exact mem_limsup_iff_frequently_mem.1 hω
    filter_upwards [hx2] with ω hω using hω.mono fun j hj => hj.2
  have hcount : ∀ q k : ℕ, ∀ᵐ ω ∂x.primary.law, (∃ z s, Allowed R z s ∧ Forces q k z s) → ENNReal.ofReal c ≤
      liminf (fun j => extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k)) atTop := by
    intro q k
    by_cases he : ∃ z s, Allowed R z s ∧ Forces q k z s
    · obtain ⟨z, s, hz, hf⟩ := he
      filter_upwards [key z s hz, raw_limits hl] with ω hω hlim _
      refine ge_of_tendsto_of_frequently ((hlim q k).comp hr.tendsto_atTop) (hω.mono fun j hj => ?_)
      exact hj.trans (stage_le_test hz.1 _ hf)
    · exact Eventually.of_forall fun ω h => absurd h he
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 (hcount q)] with ω hω z s q k hz hf
  exact hω q k ⟨z, s, hz, hf⟩

theorem raw_testBound (h : U8_5_raw_on') {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsRawChartExtraction x) (hs : IsSharedInput (inputLaw x)) (hl : HasRawELLimits x (fun _ => 1)) {R : ℝ}
    (hR : 0 < R) : ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂x.primary.law, TestBound R c fun q k => liminf (fun j =>
        extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k)) atTop := by
  obtain ⟨Ω', m, y, r, hr, hy, hxy, -, hb⟩ := h Ω x hx hs
  obtain ⟨c, C, a, hc, hC, ha, hb⟩ := hb R hR hy.1.1.1.1
  refine ⟨ringConst c C, ringConst_pos hc hC, testBound_transfer hx hy hr hxy hl ?_⟩
  change ∀ᵐ ω ∂y.primary.law, _ at hb
  filter_upwards [hb] with ω hω z s hz
  exact ring_of_budget (f := fun j => primaryCoordinate y.primary ω j) hc hC ha hz.1
    (hω _ (c84b_of_budget.ordinary_ball hz)) (by norm_num) (by norm_num)

/-- **C8.4b** (repaired text) from the budgets (repaired text). -/
theorem C8_4b'_of (h : U8_5_raw_on') : C8_4b' := by
  intro Ω _ x hx hs hl R hR
  obtain ⟨c, hc, hb⟩ := raw_testBound h hx hs hl hR
  refine (c84b_iff R).2 ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hb, raw_limits hl] with ω hω hlim z s hz
  exact rings_of_testBound hc hlim hω z s hz

end CriticalFK.P542
