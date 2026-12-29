import CriticalFK.P205Unique
import CriticalFK.P205Side
import CriticalFK.S10StatementsPalm
import IGBlueprint.Lib.N25_2FieldBasics

/-! P205: U6.1f, third clause: the harmonic extension of a valid pair exists and is unique. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace CriticalFK.S10
open IGBlueprint hiding Wall
namespace CriticalFK.P205

variable {f F : SphereMap} {V S : Region}

theorem regular_top {u : ℂ → ℝ} (hu : LocallyIntegrable u volume) (φ : PlaneTest) :
    (regular ⊤ u) φ = ∫ z, u z * φ z :=
  Lib.N25_2.regular_apply (W := ⊤) (fun x _ => (hu x).filter_mono nhdsWithin_le_nhds) φ

/-- The distributional trace read in the disk. -/
theorem trace_iff (hf : Extended f disc V) {u : ℂ → ℝ} (hu : LocallyIntegrable u volume) (θ : ℝ)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {c : ℝ} :
    Tendsto (fun n => (regular ⊤ u) (transportedSleeve ⊤ f θ n ψ)) atTop (𝓝 c) ↔
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * u (localCoord f (cis θ * w))) atTop (𝓝 c) := by
  refine tendsto_congr' ?_
  filter_upwards [transported hf θ hψ] with n hn
  rw [regular_top hu, hn.2]

theorem local_cont (hf : Extended f disc V) {w : ℂ} (hw : w ∈ finDisc f) :
    ContinuousAt (localCoord f) w :=
  ((local_diff hf).differentiableAt ((finDisc_open hf).mem_nhds hw)).continuousAt

/-- Boundary limits in the chart give the angular traces. -/
theorem trace_of_limit (hf : Extended f disc V) {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    {C : ℝ} (hC : ∀ z, |u z| ≤ C) {O : Set ℂ} (hO : IsOpen O) (huO : ContinuousOn u O) {ρ : ℝ}
    (hρ : ρ < 1) (hin : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → w ∈ finDisc f ∧ localCoord f w ∈ O)
    {v : ℂ → ℝ} (hv : ∀ᵐ t : ℝ, Tendsto (fun w => u (localCoord f w)) (𝓝[ball 0 1] (cis t))
      (𝓝 (v (cis t)))) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    Tendsto (fun n => (regular ⊤ u) (transportedSleeve ⊤ f θ n ψ)) atTop
      (𝓝 (∫ t, v (cis (θ + t)) * ψ t)) := by
  rw [trace_iff hf hu θ hψ]
  refine tendsto_sleeve hψ (F := fun w => u (localCoord f (cis θ * w))) (ρ := ρ) (C := C) hρ ?_
    (fun w _ _ => hC _) (v := fun t => v (cis (θ + t))) ?_
  · intro w hw
    have h1 := hin (cis θ * w) (by rw [norm_cis_mul]; exact hw.1) (by rw [norm_cis_mul]; exact hw.2)
    have h2 : ContinuousAt u (localCoord f (cis θ * w)) := huO.continuousAt (hO.mem_nhds h1.2)
    have h3 : ContinuousAt (fun w => localCoord f (cis θ * w)) w :=
      ContinuousAt.comp (g := localCoord f) (local_cont hf h1.1)
        (continuous_const.mul continuous_id).continuousAt
    exact (ContinuousAt.comp (g := u) (f := fun w => localCoord f (cis θ * w)) h2 h3).continuousWithinAt
  · have h1 : ∀ᵐ t : ℝ, Tendsto (fun w => u (localCoord f w)) (𝓝[ball 0 1] (cis (θ + t)))
        (𝓝 (v (cis (θ + t)))) :=
      (measurePreserving_add_left volume θ).quasiMeasurePreserving.ae hv
    filter_upwards [h1] with t ht
    refine ht.comp (f := fun r : ℝ => cis θ * ((r : ℂ) * cis t)) ?_
    have h2 : cis (θ + t) = cis θ * cis t := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun r : ℝ => cis θ * ((r : ℂ) * cis t) := by fun_prop
      have h4 := h3.tendsto 1
      rw [Complex.ofReal_one, one_mul, ← h2] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
      rw [mem_ball_zero_iff, norm_cis_mul, norm_mul, cis_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2

/-- Zero angular traces give zero boundary limits, read on the sphere. -/
theorem limit_of_trace (hf : Extended f disc V) {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    {O : Set ℂ} (hOo : IsOpen O) (hOV : ∀ z ∈ O, pt z ∈ V) (huO : HarmonicOnNhd u O) {C : ℝ}
    (hC : ∀ z ∈ O, |u z| ≤ C) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hin : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → w ∈ finDisc f ∧ localCoord f w ∈ O)
    (h0 : ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun n => (regular ⊤ u) (transportedSleeve ⊤ f θ n ψ)) atTop (𝓝 0)) :
    ∀ e > 0, ∃ r < 1, ∀ z ∈ O, r < ‖inv f (pt z)‖ → |u z| < e := by
  intro e he
  have hF : HarmonicOnNhd (fun w => u (localCoord f w)) {w | ρ < ‖w‖ ∧ ‖w‖ < 1} := fun w hw => by
    have h2 := hin w hw.1 hw.2
    exact Lib.N80GreenDisk.harmonicAt_comp (u := u) (huO _ h2.2)
      ((local_diff hf).analyticAt ((finDisc_open hf).mem_nhds h2.1))
  obtain ⟨r, hr, h1⟩ := vanish (F := fun w => u (localCoord f w)) hρ0 hρ (C := C) hF
    (fun w h1 h2 => hC _ (hin w h1 h2).2) (fun θ ψ hψ => (trace_iff hf hu θ hψ).1 (h0 θ ψ hψ)) he
  refine ⟨r, hr, fun z hz hz' => ?_⟩
  have h2 := h1 (inv f (pt z)) hz' (inv_spec hf (hOV z hz)).1
  have h3 : localCoord f (inv f (pt z)) = z := local_coord hf (hOV z hz)
  simpa only [h3] using h2

theorem im_ne_ae : ∀ᵐ t : ℝ, (cis t).im ≠ 0 := by
  have h1 : {t : ℝ | (cis t).im = 0} ⊆ range fun n : ℤ => (n : ℝ) * Real.pi := by
    intro t ht
    have h2 : Real.sin t = 0 := by
      rw [← Complex.exp_ofReal_mul_I_im]; exact ht
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h2
    exact ⟨n, hn⟩
  have h2 : volume {t : ℝ | (cis t).im = 0} = 0 :=
    ((countable_range _).mono h1).measure_zero volume
  exact measure_eq_zero_iff_ae_notMem.1 h2

theorem finiteTrace_eq (a : Curve) : a.finiteTrace = {z : ℂ | pt z ∈ a.trace} := rfl

theorem sideWindow_points (W : Wall) (s : Side) (h : IsOpen (W.side s)) :
    points (sideWindow W s) = flat (W.side s) := (flat_open h).interior_eq

theorem pairDomain_points (x : Wall × ArcData) (s : Side) (h : IsOpen (x.1.side s)) :
    points (pairDomain x s) = cutArea (x.1.side s) x.2.arc.trace := by
  have h1 : points (sideWindow x.1 s) \ x.2.arc.finiteTrace = cutArea (x.1.side s) x.2.arc.trace := by
    rw [sideWindow_points _ _ h]; rfl
  show interior _ = _
  rw [h1]
  exact (cutArea_open h (trace_closed _)).interior_eq

/-- The collars of the two charts of a valid pair. -/
theorem outer_collar (hf : Extended f disc V) (hS : IsClosed S) (hSV : S ⊆ V) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → w ∈ finDisc f ∧ localCoord f w ∈ cutArea V S := by
  obtain ⟨ρ, h0, h1, h2⟩ := exists_collar hf
  obtain ⟨ρ', h0', h1', h2'⟩ := exists_avoid hf hS hSV
  refine ⟨max ρ ρ', h0.trans (le_max_left _ _), max_lt h1 h1', fun w hw hw' => ?_⟩
  have h3 : w ∈ finDisc f := ⟨hw', h2 w ((le_max_left _ _).trans_lt hw) hw'⟩
  refine ⟨h3, local_mem hf h3, ?_⟩
  rw [pt_local h3.2]
  exact h2' w ((le_max_right _ _).trans_lt hw) hw'

theorem inner_collar (hF : Extended F disc Sᶜ) (hV : IsOpen V) (hSV : S ⊆ V) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → w ∈ finDisc F ∧ localCoord F w ∈ cutArea V S := by
  obtain ⟨ρ, h0, h1, h2⟩ := outer_collar hF hV.isClosed_compl (compl_subset_compl.2 hSV)
  refine ⟨ρ, h0, h1, fun w hw hw' => ⟨(h2 w hw hw').1, ?_⟩⟩
  have h3 := (h2 w hw hw').2
  exact ⟨not_not.1 h3.2, h3.1⟩

/-- **U6.1f, third clause.** -/
theorem pair_unique (r : PairRecord) (s : Side) (h : ValidPair r s) :
    PairHarmonic r s (pairHarmonic r s) ∧
      ∀ u, PairHarmonic r s u → EqOn u (pairHarmonic r s) (points (pairDomain (r.1, r.2.1) s)) := by
  obtain ⟨hW, hsimple, -, hne, hdis⟩ := h
  obtain ⟨B, hB⟩ := side_twoSides hW s
  have hVo : IsOpen (r.1.side s) := hB.openA
  have hf := (sideChart_spec hW s).1
  have hF := roundChart_spec hsimple hne
  have hS := trace_closed r.2.1.arc
  have hSV : r.2.1.arc.trace ⊆ r.1.side s := hdis.1
  have hdom := pairDomain_points (r.1, r.2.1) s hVo
  have hOo := cutArea_open hVo hS
  obtain ⟨ρ₁, h10, h11, hin1⟩ := outer_collar hf hS hSV
  obtain ⟨ρ₂, h20, h21, hin2⟩ := inner_collar hF hVo hSV
  have hcongr : ∀ θ n ψ, transportedSleeve ⊤ (slitRoundChart r.2.1.arc) θ n ψ =
      transportedSleeve ⊤ (roundChart r.2.1.arc) θ n ψ := fun θ n ψ =>
    transported_congr (round_eq _) ⊤ θ n ψ
  have hex : ∃ u, PairHarmonic r s u := by
    obtain ⟨z₀, hz₀⟩ := hB.connB.nonempty
    have hz₀' : z₀ ∉ closure (r.1.side s) := fun h' =>
      (hB.disj.closure_left hB.openB).le_bot ⟨h', hz₀⟩
    obtain ⟨u, ⟨C, hC⟩, hu1, hu0, hu2, hu3⟩ := exists_mean hf hF hS hSV hz₀' (r.1.datum s)
      r.2.2 heightGap
    have huc : ContinuousOn u (cutArea (r.1.side s) r.2.1.arc.trace) := fun z hz =>
      (hu1 z hz).1.continuousAt.continuousWithinAt
    have hum : AEStronglyMeasurable u volume := by
      have h1 : u = (cutArea (r.1.side s) r.2.1.arc.trace).indicator u := by
        funext z
        by_cases hz : z ∈ cutArea (r.1.side s) r.2.1.arc.trace
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz, hu0 z hz]
      rw [h1, aestronglyMeasurable_indicator_iff hOo.measurableSet]
      exact huc.aestronglyMeasurable hOo.measurableSet
    have hul : LocallyIntegrable u volume := by
      refine (locallyIntegrable_const C).mono hum (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hC z).trans (le_abs_self C)
    refine ⟨u, hul, ?_, ⟨C, fun z _ => hC z⟩, fun θ ψ hψ => ?_, fun θ ψ hψ => ?_⟩
    · rw [hdom]; exact hu1
    · have h1 := trace_of_limit hf hul hC hOo huc h11 hin1 (v := fun _ => r.1.datum s)
        (Eventually.of_forall fun t => hu2 _ (cis_norm t)) θ hψ
      rwa [integral_const_mul] at h1
    · simp only [hcongr]
      exact trace_of_limit hF hul hC hOo huc h21 hin2 (v := step r.2.2 heightGap)
        (by filter_upwards [im_ne_ae] with t ht using hu3 _ (cis_norm t) ht) θ hψ
  have hsel : PairHarmonic r s (pairHarmonic r s) := Classical.epsilon_spec hex
  refine ⟨hsel, fun u hu z hz => ?_⟩
  rw [hdom] at hz
  set u' := pairHarmonic r s
  have hl : LocallyIntegrable (fun z => u z - u' z) volume := hu.1.sub hsel.1
  have hv1 : HarmonicOnNhd (fun z => u z - u' z) (cutArea (r.1.side s) r.2.1.arc.trace) :=
    fun z hz => (hu.2.1 z (hdom ▸ hz)).sub (hsel.2.1 z (hdom ▸ hz))
  obtain ⟨C, hC⟩ := hu.2.2.1
  obtain ⟨C', hC'⟩ := hsel.2.2.1
  have hv2 : ∀ z ∈ cutArea (r.1.side s) r.2.1.arc.trace, |u z - u' z| ≤ C + C' := fun z hz =>
    (abs_sub _ _).trans (add_le_add (hC z (hdom ▸ hz)) (hC' z (hdom ▸ hz)))
  have hsub : ∀ φ : PlaneTest, (regular ⊤ fun z => u z - u' z) φ =
      (regular ⊤ u) φ - (regular ⊤ u') φ := fun φ => by
    have hi : ∀ {w : ℂ → ℝ}, LocallyIntegrable w volume → Integrable fun z => w z * φ z := fun hw =>
by
      have h1 := hw.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
      simpa only [smul_eq_mul, mul_comm] using h1
    rw [regular_top hl, regular_top hu.1, regular_top hsel.1, ← integral_sub (hi hu.1) (hi hsel.1)]
    simp only [sub_mul]
  have key := eq_zero_of_charts hf hF hS hv1 hv2
    (limit_of_trace hf hl hOo (fun z hz => hz.1) hv1 hv2 h10 h11 hin1 fun θ ψ hψ => by
      simp only [hsub]
      simpa using (hu.2.2.2.1 θ ψ hψ).sub (hsel.2.2.2.1 θ ψ hψ))
    (limit_of_trace hF hl hOo (fun z hz => hz.2) hv1 hv2 h20 h21 hin2 fun θ ψ hψ => by
      simp only [hsub]
      have h1 := (hu.2.2.2.2 θ ψ hψ).sub (hsel.2.2.2.2 θ ψ hψ)
      simp only [hcongr, sub_self] at h1
      exact h1)
    z hz
  linarith

end CriticalFK.P205
