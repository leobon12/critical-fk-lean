import CriticalFK.P2009Length

/-! P2009: round every point there is a circle of small radius such that every connected compact set over the circle has a small image under
a univalent map which is known off a thin set (`short_level`). The bound does not depend on the maps. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real
namespace CriticalFK.P2009
open ST3 IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N74_1Area IGBlueprint.Lib.N74_1Sph

theorem ring_null (ζ : ℂ) {Z : Set ℝ} (hZ : MeasurableSet Z) (h0 : volume Z = 0) : volume {z : ℂ | ‖z - ζ‖ ∈ Z} = 0 := by
  have hm : MeasurableSet {z : ℂ | ‖z - ζ‖ ∈ Z} := hZ.preimage (by fun_prop)
  rw [← lintegral_indicator_one hm, ← lintegral_add_left_eq_self _ ζ, ← Complex.lintegral_comp_polarCoord_symm]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have h1 : volume (Z ×ˢ (univ : Set ℝ)) = 0 := by rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]
  filter_upwards [ae_restrict_mem (by exact polarCoord.open_target.measurableSet), ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h1)] with p hp hp'
  have h2 : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos]
    exact hp.1
  have h3 : ζ + Complex.polarCoord.symm p ∉ {z : ℂ | ‖z - ζ‖ ∈ Z} := fun h => by
    change ‖ζ + Complex.polarCoord.symm p - ζ‖ ∈ Z at h
    rw [add_sub_cancel_left, h2] at h
    exact hp' ⟨h, mem_univ _⟩
  simp only [indicator_of_notMem h3, smul_zero]

theorem inv_cont {X : Type*} [TopologicalSpace X] [Nonempty X] {S : Set X} {a : X → ℂ} (hS : IsCompact S) (ha : ContinuousOn a S) (hi : InjOn a S) :
    ContinuousOn (Function.invFunOn a S) (a '' S) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨a '' (S ∩ t), ((hS.inter_right ht).image_of_continuousOn (ha.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem h2, h1⟩, Function.invFunOn_eq h2⟩, h2⟩
  · rintro ⟨⟨p, ⟨h1, h2⟩, rfl⟩, h3⟩
    refine ⟨?_, h3⟩
    have := hi (Function.invFunOn_mem h3) h1 (Function.invFunOn_eq h3)
    change _ ∈ t
    rwa [this]

/-- A radius which is good for the length and for the thin set. -/
theorem radius {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ → ∀ (G : ℂ → ℂ) (U U' E : Set ℂ), IsOpen U → DifferentiableOn ℂ G U →
    IsOpen U' → DifferentiableOn ℂ (bar G) U' → InjOn G (U ∪ U') → Thin E → ∀ ζ : ℂ, ∃ r ∈ Ioo (ρ ^ 2) ρ,
      L2 G U U' ζ r ≤ ENNReal.ofReal ε ∧ (E ∩ sphere ζ r).Countable := by
  obtain ⟨ρ₀, h0, h1, H⟩ := exists_good_radius' (ε := ε / 2) (by positivity)
  refine ⟨ρ₀, h0, h1, fun ρ hρ hρ' G U U' E hU hG hU' hG' hi hE ζ => ?_⟩
  set Z := toMeasurable volume {r | ¬ (E ∩ sphere ζ r).Countable}
  have hZ : volume Z = 0 := by rw [measure_toMeasurable]; exact hE ζ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hAm : MeasurableSet {z : ℂ | ‖z - ζ‖ ∈ Z} := hZm.preimage (by fun_prop)
  have hw : Measurable (wt G U) := measurable_wt hU hG
  have hw' : Measurable (wt (bar G) U') := measurable_wt hU' hG'
  let g₀ : ℂ → ℝ≥0∞ := fun z => 2⁻¹ * (wt G U z + wt (bar G) U' z)
  have hg₀ : Measurable g₀ := (hw.add hw').const_mul _
  let g : ℂ → ℝ≥0∞ := fun z => g₀ z + {z : ℂ | ‖z - ζ‖ ∈ Z}.indicator (fun _ => ⊤) z
  have hg : Measurable g := hg₀.add (measurable_const.indicator hAm)
  have hsq : ∀ x y : ℝ≥0∞, (2⁻¹ * (x + y)) ^ 2 ≤ 2⁻¹ * (x ^ 2 + y ^ 2) := fun x y => by
    rcases eq_or_ne x ⊤ with rfl | hx
    · simp
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    lift x to NNReal using hx
    lift y to NNReal using hy
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : NNReal) : ℝ≥0∞) by simp]
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((x : ℝ) - y)]
  have hi' : InjOn (bar G) U' := fun x hx y hy h => hi (.inr hx) (.inr hy) (star_injective h)
  have hgM : ∫⁻ z, g z ^ 2 ≤ Msph := by
    calc ∫⁻ z, g z ^ 2 ≤ ∫⁻ z, 2⁻¹ * (wt G U z ^ 2 + wt (bar G) U' z ^ 2) := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ring_null ζ hZm hZ)] with z hz
          have h2 : g z = g₀ z := by
            change _ + _ = _
            rw [indicator_of_notMem (show z ∉ {z : ℂ | ‖z - ζ‖ ∈ Z} from hz), add_zero]
          rw [h2]; exact hsq _ _
      _ = 2⁻¹ * (∫⁻ z, wt G U z ^ 2) + 2⁻¹ * ∫⁻ z, wt (bar G) U' z ^ 2 := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hw.pow_const 2), mul_add]
      _ ≤ 2⁻¹ * Msph + 2⁻¹ * Msph := add_le_add (mul_le_mul_right (lintegral_sq_le hU hG (hi.mono subset_union_left)) _)
          (mul_le_mul_right (lintegral_sq_le hU' hG' hi') _)
      _ = Msph := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  obtain ⟨r, hr, hr'⟩ := H ρ hρ hρ' g hg hgM ζ
  have hr0 : 0 < r := (pow_pos hρ 2).trans hr.1
  refine ⟨r, hr, ?_, ?_⟩
  · have h2 : 2⁻¹ * L2 G U U' ζ r ≤ ell g ζ r := by
      have hm : ∀ w : ℂ → ℝ≥0∞, Measurable w → Measurable fun θ => w (pz ζ r θ) * ENNReal.ofReal r := fun w hw =>
        (hw.comp (continuous_pz' ζ r).measurable).mul_const _
      unfold L2 ell
      rw [← lintegral_add_left (hm _ hw), ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun θ => ?_
      simp only [Pi.add_apply]
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_left le_self_add _
    have h3 := h2.trans hr'
    calc L2 G U U' ζ r = 2 * (2⁻¹ * L2 G U U' ζ r) := by rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 2 * ENNReal.ofReal (ε / 2) := mul_le_mul_right h3 _
      _ = ENNReal.ofReal ε := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  by_contra hcon
  have hrZ : r ∈ Z := subset_toMeasurable _ _ hcon
  have htop : ell g ζ r = ⊤ := by
    unfold ell
    have : ∀ θ, g (pz ζ r θ) * ENNReal.ofReal r = ⊤ := fun θ => by
      have h2 : pz ζ r θ ∈ {z : ℂ | ‖z - ζ‖ ∈ Z} := by change ‖_ - ζ‖ ∈ Z; rw [pz_sphere ζ hr0.le]; exact hrZ
      simp only [g, indicator_of_mem h2, add_top]
      exact ENNReal.top_mul (ENNReal.ofReal_pos.2 hr0).ne'
    simp only [this, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.top_mul (ENNReal.ofReal_pos.2 (by linarith [Real.pi_pos])).ne'
  rw [htop, top_le_iff] at hr'
  exact ENNReal.ofReal_ne_top hr'

/-- One arc. -/
theorem one_arc {G : ℂ → ℂ} {U U' E T : Set ℂ} (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hU' : IsOpen U')
    (hG' : DifferentiableOn ℂ (bar G) U') {ζ : ℂ} {r ε : ℝ} (hε : 0 ≤ ε) (hr : 0 < r)
    (hell : L2 G U U' ζ r ≤ ENNReal.ofReal ε) (hc : (E ∩ sphere ζ r).Countable) (hT : T ⊆ U ∪ U' ∪ E) {F : ℂ → Sph} (hF : ContinuousOn F T)
    (hFG : ∀ w ∈ T, w ∈ U ∪ U' → F w = pt (G w)) {a b : ℝ} (hab : a ≤ b) (ha : -π ≤ a) (hb : b ≤ π) (hin : ∀ θ ∈ Icc a b, pz ζ r θ ∈ T) :
    dist (F (pz ζ r a)) (F (pz ζ r b)) ≤ 16 * ε := by
  have hs : ({θ | θ ∈ Ioc (-π) π ∧ pz ζ r θ ∈ E} ∪ {a, b, -π}).Countable := by
    refine Countable.union ?_ (Set.toFinite _).countable
    refine MapsTo.countable_of_injOn (f := pz ζ r) (t := E ∩ sphere ζ r) (fun θ hθ => ⟨hθ.2, ?_⟩) ((pz_inj ζ hr).mono fun θ hθ => hθ.1) hc
    rw [mem_sphere, dist_eq_norm]; exact pz_sphere ζ hr.le θ
  have h := arc_short (f := fun θ => F (pz ζ r θ)) hU hG hU' hG' hr.le hab (Icc_subset_Icc ha hb) (hF.comp (continuous_pz' ζ r).continuousOn hin) hs
    (fun θ h1 h2 => by
      simp only [mem_union, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or, not_and] at h2
      obtain ⟨h3, h4, h5, h6⟩ := h2
      refine ⟨⟨lt_of_le_of_ne h1.1 (Ne.symm h4), lt_of_le_of_ne h1.2 h5⟩, (hT (hin θ h1)).resolve_right (h3 ⟨?_, h1.2.trans hb⟩)⟩
      exact lt_of_le_of_ne (ha.trans h1.1) (Ne.symm h6)) (fun θ h1 h2 => hFG _ (hin θ h1) h2) (hell.trans_lt ENNReal.ofReal_lt_top)
  have h2 : 2 * sarg (F (pz ζ r b)) (F (pz ζ r a)) ≤ 8 * ε := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (p := 8) (by norm_num)]
    refine h.trans ((mul_le_mul_right hell 8).trans_eq ?_)
    norm_num
  rw [dist_comm]
  have h3 : dist (F (pz ζ r b)) (F (pz ζ r a)) ≤ π * sarg (F (pz ζ r b)) (F (pz ζ r a)) := sdist_le_pi_mul _ _
  nlinarith [Real.pi_lt_four, sarg_nonneg (F (pz ζ r b)) (F (pz ζ r a))]

/-- **A circle with short image.** -/
theorem short_level {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ → ∀ (G : ℂ → ℂ) (U U' E : Set ℂ), IsOpen U → DifferentiableOn ℂ G U →
    IsOpen U' → DifferentiableOn ℂ (bar G) U' → InjOn G (U ∪ U') → Thin E → ∀ ζ : ℂ, ∃ r ∈ Ioo (ρ ^ 2) ρ, ∀ (X : Type) [TopologicalSpace X] (S : Set X) (a : X → ℂ) (B : X → Sph),
      IsCompact S → IsPreconnected S → ContinuousOn a S → InjOn a S → ContinuousOn B S → (∀ p ∈ S, ‖a p - ζ‖ = r) → (∀ p ∈ S, a p ∈ U ∪ U' ∪ E) →
      (∀ p ∈ S, a p ∈ U ∪ U' → B p = pt (G (a p))) → ∀ p ∈ S, ∀ q ∈ S, dist (B p) (B q) ≤ ε := by
  obtain ⟨ρ₀, h0, h1, H⟩ := radius (ε := ε / 32) (by positivity)
  refine ⟨ρ₀, h0, h1, fun ρ hρ hρ' G U U' E hU hG hU' hG' hi hE ζ => ?_⟩
  obtain ⟨r, hr, hell, hc⟩ := H ρ hρ hρ' G U U' E hU hG hU' hG' hi hE ζ
  have hr0 : 0 < r := (pow_pos hρ 2).trans hr.1
  refine ⟨r, hr, fun X _ S a B hS hSp ha hai hB hSr hSU hBG p hp q hq => ?_⟩
  have : Nonempty X := ⟨p⟩
  set F : ℂ → Sph := fun w => B (Function.invFunOn a S w)
  have hFa : ∀ p ∈ S, F (a p) = B p := fun p hp => by
    have h3 : a p ∈ a '' S := mem_image_of_mem a hp
    exact congrArg B (hai (Function.invFunOn_mem h3) hp (Function.invFunOn_eq h3))
  have hF : ContinuousOn F (a '' S) := hB.comp (inv_cont hS ha hai) fun w hw => Function.invFunOn_mem hw
  have hFG : ∀ w ∈ a '' S, w ∈ U ∪ U' → F w = pt (G w) := by rintro w ⟨p, hp, rfl⟩ hw; rw [hFa p hp]; exact hBG p hp hw
  have hT : a '' S ⊆ U ∪ U' ∪ E := by rintro w ⟨p, hp, rfl⟩; exact hSU p hp
  have hTr : ∀ w ∈ a '' S, ‖w - ζ‖ = r := by rintro w ⟨p, hp, rfl⟩; exact hSr p hp
  have arc := fun {a b : ℝ} => one_arc (a := a) (b := b) hU hG hU' hG' (ε := ε / 32) (by positivity) hr0 hell hc hT hF hFG
  have main : ∀ p ∈ S, ∀ q ∈ S, ∀ x ∈ Ioc (-π) π, ∀ y ∈ Ioc (-π) π, pz ζ r x = a p → pz ζ r y = a q → x ≤ y → dist (B p) (B q) ≤ ε := by
    intro p hp q hq x hx y hy ex ey hxy
    rw [← hFa p hp, ← hFa q hq, ← ex, ← ey]
    rcases arc_or (hSp.image a ha) hr0 hTr hx.1 hxy hy.2 (ex ▸ mem_image_of_mem a hp) (ey ▸ mem_image_of_mem a hq) with h | ⟨h, h'⟩
    · exact (arc hxy hx.1.le hy.2 h).trans (by linarith)
    · have h3 := arc hx.1.le le_rfl hx.2 h
      have h4 := arc hy.2 hy.1.le le_rfl h'
      rw [pz_period, dist_comm] at h3
      rw [dist_comm] at h4
      exact (dist_triangle_right _ _ _).trans (by rw [dist_comm] at h4; rw [dist_comm (F (pz ζ r y))]; linarith [h3, h4, dist_comm (F (pz ζ r y)) (F (pz ζ r π))])
  obtain ⟨x, hx, ex⟩ := exists_angle (hSr p hp)
  obtain ⟨y, hy, ey⟩ := exists_angle (hSr q hq)
  rcases le_total x y with h | h
  · exact main p hp q hq x hx y hy ex ey h
  · rw [dist_comm]; exact main q hq p hp y hy x hx ey ex h

end CriticalFK.P2009
#print axioms CriticalFK.P2009.short_level
