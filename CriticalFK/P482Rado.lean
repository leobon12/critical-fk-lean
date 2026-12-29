import CriticalFK.P192JordanBase
import IGBlueprint.Lib.N9_4FinLoop
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N48_1FinSmall

/-! A Jordan curve which is uniformly near the unit circle as a parametrized curve bounds a disk with a
parametrization near the identity which extends the given one of the curve (Radó's theorem). -/
noncomputable section
open Set Filter Topology Metric Bornology
namespace CriticalFK.P482
open InteractingSLE.WangWu InteractingSLE.Foundations.Schoenflies QuantumZipper.CA.Topo
open LQGMetric.JordanMap (IsJordanCurve)
open scoped ComplexOrder

theorem inside_near {γ : ℂ → ℂ} (hc : ContinuousOn γ (sphere 0 1)) {δ : ℝ}
    (hd : ∀ u ∈ sphere (0 : ℂ) 1, dist (γ u) u < δ) {w : ℂ} (hw1 : ‖w‖ < 1) (hw : δ ≤ (1 - ‖w‖) / 2) :
    w ∈ jordanIn (γ '' sphere 0 1) := by
  have hm (t : unitInterval) : circleLoop 1 t ∈ sphere (0 : ℂ) 1 := by
    simp [circleLoop, norm_circleMap_zero]
  let L : C(unitInterval, ℂ) := ⟨fun t => γ (circleLoop 1 t),
    hc.comp_continuous (circleLoop 1).continuous hm⟩
  have hr : range L = γ '' sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, hm t, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s : unitInterval, circleLoop 1 s = u := by
        have h1 : u ∈ circleMap 0 1 '' Ioc 0 (2 * Real.pi) := by
          rw [image_circleMap_Ioc]
          simpa using hu
        obtain ⟨x, hx, rfl⟩ := h1
        refine ⟨⟨x / (2 * Real.pi), by have := hx.1; positivity, by
          rw [div_le_one (by positivity)]; exact hx.2⟩, ?_⟩
        simp only [circleLoop, ContinuousMap.coe_mk]
        congr 1
        field_simp
      exact ⟨s, congrArg γ hs⟩
  rw [← hr]
  refine P192.near_circle_inside L (by simp [L, circleLoop, circleMap]) hw1 fun t => ?_
  rw [← dist_eq_norm]
  exact (hd _ (hm t)).trans_le hw

/-- The normalized conformal map of the inside. -/
theorem normalized_map {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) (h0 : (0 : ℂ) ∈ jordanIn Γ) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = 0 ∧ φ '' ball 0 1 = jordanIn Γ ∧
      φ '' sphere 0 1 = Γ ∧ 0 < deriv φ 0 := by
  obtain ⟨φ, hc, hi, hd, h1, h2, h3⟩ := schoenflies_disc hΓ h0.1 h0.2
  rw [InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hΓ h0] at h2
  have hn := IGBlueprint.Lib.Koebe.deriv_ne_zero hd (hi.mono ball_subset_closedBall)
    (mem_ball_self one_pos)
  set a := deriv φ 0 with ha
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 hn
  set c : ℂ := (‖a‖ : ℂ) / a with hcd
  have hcn : ‖c‖ = 1 := by
    rw [hcd, norm_div, Complex.norm_real, norm_norm, div_self hna]
  have hc0 : c ≠ 0 := fun h => by simp [h] at hcn
  have hB (z : ℂ) : c * z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := by simp [hcn]
  have hC (z : ℂ) : c * z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1 := by simp [hcn]
  have hS (z : ℂ) : c * z ∈ sphere (0 : ℂ) 1 ↔ z ∈ sphere (0 : ℂ) 1 := by simp [hcn]
  have im (A : Set ℂ) (hA : ∀ z, c * z ∈ A ↔ z ∈ A) : (fun z => φ (c * z)) '' A = φ '' A := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, (hA z).2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z / c, (hA _).1 (by rwa [mul_div_cancel₀ _ hc0]), ?_⟩
      simp only [mul_div_cancel₀ _ hc0]
  refine ⟨fun z => φ (c * z), hc.comp (by fun_prop) fun z hz => (hC z).2 hz,
    fun z hz w hw h => mul_left_cancel₀ hc0 (hi ((hC z).2 hz) ((hC w).2 hw) h),
    hd.comp (by fun_prop) fun z hz => (hB z).2 hz, by simp [h1], (im _ hB).trans h2,
    (im _ hS).trans h3, ?_⟩
  have h4 : HasDerivAt φ a (c * 0) := by
    rw [mul_zero]
    exact (hd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h5 : HasDerivAt (fun z : ℂ => c * z) c 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have h6 : deriv (fun z : ℂ => φ (c * z)) 0 = a * c := (h4.comp (0 : ℂ) h5).deriv
  rw [h6, hcd, mul_div_cancel₀ _ hn]
  exact_mod_cast lt_of_le_of_ne (norm_nonneg a) hna.symm

/-- Radó's theorem in the only case needed: the limit curve is the unit circle. -/
theorem maps_near {γ : ℕ → ℂ → ℂ} (hc : ∀ n, ContinuousOn (γ n) (sphere 0 1))
    (hi : ∀ n, InjOn (γ n) (sphere 0 1)) (hd : ∀ n, ∀ u ∈ sphere (0 : ℂ) 1, dist (γ n u) u < 1 / (n + 4 : ℝ))
    {φ : ℕ → ℂ → ℂ} (h1 : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (h2 : ∀ n, InjOn (φ n) (ball 0 1))
    (h3 : ∀ n, φ n '' ball 0 1 = jordanIn (γ n '' sphere 0 1)) (h4 : ∀ n, φ n 0 = 0)
    (h5 : ∀ n, 0 < deriv (φ n) 0) : TendstoUniformlyOn φ id atTop (ball 0 1) := by
  have hJ (n) : IsJordanCurve (γ n '' sphere 0 1) := ⟨γ n, hc n, hi n, rfl⟩
  have hq (n : ℕ) : (0 : ℝ) < n + 4 := by positivity
  have hq4 (n : ℕ) : 1 / (n + 4 : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have hz : Tendsto (fun n : ℕ => 1 / (n + 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hs (z : Circle) : (z : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  let Γ : ℕ → C(Circle, ℂ) := fun n => ⟨fun z => γ n z, (hc n).comp_continuous (by fun_prop) hs⟩
  let g : C(Circle, ℂ) := ⟨fun z => z, by fun_prop⟩
  have hr (n) : range (Γ n) = γ n '' sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, hs t, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, by simpa [Submonoid.unitSphere] using hu⟩, rfl⟩
  have hin (n : ℕ) (w : ℂ) (hw : 1 / (n + 4 : ℝ) ≤ (1 - ‖w‖) / 2) : w ∈ jordanIn (γ n '' sphere 0 1) :=
    inside_near (hc n) (hd n) (by have := one_div_pos.2 (hq n); linarith) hw
  have hout (n : ℕ) : jordanIn (γ n '' sphere 0 1) ⊆ ball 0 3 := by
    refine (IGBlueprint.Lib.N48_1Fin.jordanIn_ball zero_le_two ?_).trans (closedBall_subset_ball (by norm_num))
    rintro _ ⟨u, hu, rfl⟩
    have h6 := hd n u hu
    have h7 := hq4 n
    rw [mem_sphere_zero_iff_norm] at hu
    rw [mem_closedBall_zero_iff]
    have h8 := norm_sub_norm_le (γ n u) u
    rw [dist_eq_norm] at h6
    linarith
  refine IGBlueprint.Lib.N9_4Fin.kernel_uniform (γ := Γ) (g := g) (D := ball 0 1) (r := 1 / 2) (R := 3)
    (by norm_num) (by norm_num)
    (fun n => ⟨isOpen_jordanIn (hJ n), ⟨0, hin n 0 (by have := hq4 n; simp only [norm_zero]; linarith)⟩,
      isPreconnected_jordanIn (hJ n)⟩)
    (fun n => ⟨fun w hw => hin n w ?_, hout n⟩) ?_ ?_ ?_ ?_ ?_ h1 h2 h3 h4 h5 differentiableOn_id
    (injOn_id _) (image_id _) rfl (by simp) ⟨Or.inr ⟨isOpen_ball, ⟨⟨0, by simp⟩, (convex_ball _ _).isPreconnected⟩,
      ?_, by simp, ?_⟩, ?_⟩
  · have := hq4 n; rw [mem_ball_zero_iff] at hw; linarith
  · rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn z
    rw [dist_comm]
    exact (hd n z (hs z)).trans hn
  · exact fun n a b h => Subtype.ext (hi n (hs a) (hs b) h)
  · exact fun a b h => Subtype.ext h
  · exact fun n => by rw [hr, frontier_jordanIn (hJ n)]
  · exact fun n => by
      rw [hr]; exact disjoint_left.2 fun _ h6 h7 => h7.1 h6
  · intro h
    have : (2 : ℂ) ∈ ball (0 : ℂ) 1 := h ▸ mem_univ _
    norm_num at this
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    refine ⟨ball w ((1 - ‖w‖) / 2), ball_mem_nhds _ (by linarith), ?_⟩
    filter_upwards [hz.eventually (ge_mem_nhds (show (0 : ℝ) < (1 - ‖w‖) / 4 by linarith))] with n hn z hz'
    refine hin n z ?_
    rw [mem_ball, dist_eq_norm] at hz'
    have := norm_sub_norm_le z w
    linarith
  · intro w hw
    rw [frontier_ball _ one_ne_zero] at hw
    refine ⟨fun n => γ n w, fun n => ?_, ?_⟩
    · rw [frontier_jordanIn (hJ n)]; exact mem_image_of_mem _ hw
    · rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n w hw).le) hz

theorem radialExt_near {ψ : ℂ → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ u ∈ sphere (0 : ℂ) 1, dist (ψ u) u ≤ ε)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : dist (radialExt ψ z) z ≤ ε := by
  by_cases h0 : z = 0
  · simp [h0, radialExt, hε]
  have hu := div_norm_mem_sphere h0
  have e1 : z = ((‖z‖ : ℝ) : ℂ) * (z / ((‖z‖ : ℝ) : ℂ)) := by rw [mul_div_cancel₀ _ (ofReal_norm_ne_zero h0)]
  have e2 : radialExt ψ z - z = ((‖z‖ : ℝ) : ℂ) * (ψ (z / ((‖z‖ : ℝ) : ℂ)) - z / ((‖z‖ : ℝ) : ℂ)) := by
    rw [mul_sub, ← e1]; rfl
  rw [dist_eq_norm, e2, norm_mul, Complex.norm_real, norm_norm, ← dist_eq_norm]
  calc _ ≤ 1 * ε := mul_le_mul hz (h _ hu) dist_nonneg zero_le_one
    _ = ε := one_mul ε

/-- **Quantitative Schoenflies near the circle.** -/
theorem rado {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ γ : ℂ → ℂ, ContinuousOn γ (sphere 0 1) →
    InjOn γ (sphere 0 1) → (∀ u ∈ sphere (0 : ℂ) 1, dist (γ u) u < δ) →
    ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      EqOn f γ (sphere 0 1) ∧ f '' ball 0 1 = jordanIn (γ '' sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, dist (f z) z < ε := by
  by_contra hcon
  push Not at hcon
  choose γ hc hi hd hno using fun n : ℕ => hcon (1 / (n + 4 : ℝ)) (by positivity)
  have hJ (n) : IsJordanCurve (γ n '' sphere 0 1) := ⟨γ n, hc n, hi n, rfl⟩
  have h0 (n : ℕ) : (0 : ℂ) ∈ jordanIn (γ n '' sphere 0 1) := inside_near (hc n) (hd n) (by simp) (by
    have : 1 / (n + 4 : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [norm_zero]; linarith)
  choose φ h1 h2 h3 h4 h5 h6 h7 using fun n => normalized_map (hJ n) (h0 n)
  have hu := maps_near hc hi hd h3 (fun n => (h2 n).mono ball_subset_closedBall) h5 h4 h7
  have hu' : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, dist (φ n z) z ≤ ε / 8 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (ε / 8) (by linarith)] with n hn z hz
    have hcl : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    refine ContinuousWithinAt.closure_le (f := fun z => dist (φ n z) z) (g := fun _ => ε / 8) hcl ?_
      continuousWithinAt_const fun w hw => ?_
    · exact (((h1 n) z hz).mono ball_subset_closedBall).dist continuousWithinAt_id
    · rw [dist_comm]; exact (hn w hw).le
  have hz : Tendsto (fun n : ℕ => 1 / (n + 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn, hn'⟩ := (hu'.and (hz.eventually (gt_mem_nhds (show 0 < ε / 8 by linarith)))).exists
  -- the change of parameter on the circle
  have hex (u : ℂ) (hu : u ∈ sphere (0 : ℂ) 1) : ∃ v ∈ sphere (0 : ℂ) 1, φ n v = γ n u := by
    have : γ n u ∈ φ n '' sphere 0 1 := h6 n ▸ mem_image_of_mem _ hu
    exact this
  choose! ψ hψ1 hψ2 using hex
  have hsc : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hψi : InjOn ψ (sphere 0 1) := fun u hu v hv e => hi n hu hv (by rw [← hψ2 u hu, ← hψ2 v hv, e])
  have hψs : SurjOn ψ (sphere 0 1) (sphere 0 1) := fun v hv => by
    obtain ⟨u, hu, e⟩ : φ n v ∈ γ n '' sphere 0 1 := h6 n ▸ mem_image_of_mem _ hv
    exact ⟨u, hu, h2 n (hsc (hψ1 u hu)) (hsc hv) ((hψ2 u hu).trans e)⟩
  have hψc : ContinuousOn ψ (sphere 0 1) := by
    have he : IsClosedEmbedding ((sphere (0 : ℂ) 1).domRestrict (φ n)) :=
      ((h1 n).mono hsc).domRestrict.isClosedEmbedding ((h2 n).mono hsc).injective
    rw [continuousOn_iff_continuous_domRestrict]
    let k : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun u => ⟨ψ u, hψ1 u u.2⟩
    have : Continuous k := by
      rw [he.isInducing.continuous_iff]
      have e : ((sphere (0 : ℂ) 1).domRestrict (φ n)) ∘ k = (sphere (0 : ℂ) 1).domRestrict (γ n) :=
        funext fun u => hψ2 u u.2
      rw [e]; exact (hc n).domRestrict
    exact continuous_subtype_val.comp this
  have hψn (u : ℂ) (hu : u ∈ sphere (0 : ℂ) 1) : dist (ψ u) u ≤ ε / 4 := by
    have a1 := hn _ (hsc (hψ1 u hu))
    rw [hψ2 u hu] at a1
    have a2 := hd n u hu
    have a3 := dist_triangle_left (ψ u) u (γ n u)
    linarith
  have hR (z : ℂ) (hz : ‖z‖ ≤ 1) : radialExt ψ z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_radialExt hψ1]; exact hz
  obtain ⟨z, hz, hbad⟩ := hno n (fun z => φ n (radialExt ψ z))
    ((h1 n).comp (continuous_radialExt hψc hψ1).continuousOn fun z hz => hR z (mem_closedBall_zero_iff.1 hz))
    (fun z hz w hw e => injective_radialExt hψ1 hψi (h2 n (hR z (mem_closedBall_zero_iff.1 hz))
      (hR w (mem_closedBall_zero_iff.1 hw)) e))
    (fun u hu => by simp only [radialExt_of_mem_sphere hu, hψ2 u hu])
    (by
      rw [← h5 n, ← image_image (g := φ n)]
      congr 1
      have := image_norm_preimage (norm_radialExt hψ1) (surjective_radialExt hψs) (Iio 1)
      convert this using 2 <;> ext <;> simp)
  have hz' := mem_closedBall_zero_iff.1 hz
  have a1 := hn _ (hR z hz')
  have a2 := radialExt_near (by linarith) hψn hz'
  have a3 := dist_triangle (φ n (radialExt ψ z)) (radialExt ψ z) z
  linarith

#print axioms rado
end CriticalFK.P482
