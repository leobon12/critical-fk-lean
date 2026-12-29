import CriticalFK.P619Base
import CriticalFK.P619Side

/-! P619: the lateral length is positive and finite at every height. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

theorem drift_two : drift 2 = 0 := by norm_num [drift]

/-- The two extremes are attained on the span. -/
theorem extreme_mem {ω : ShapeSample} (hω : Starts ω) {w : ℝ} (hw : 0 ≤ w) (t : ℝ) (b : Bool) :
    ∃ s ∈ Icc (t - w) (t + w), radialDeficit 0 ω s = radialExtreme b 2 t w ω := by
  have hc : IsCompact (radialDeficit 0 ω '' Icc (t - w) (t + w)) := isCompact_Icc.image (P44.radial_continuous hω 0).1
  have hn : (radialDeficit 0 ω '' Icc (t - w) (t + w)).Nonempty := (nonempty_Icc.2 (by linarith)).image _
  unfold radialExtreme
  rw [drift_two]
  cases b
  · exact hc.sInf_mem hn
  · exact hc.sSup_mem hn

theorem extreme_bounds {ω : ShapeSample} (hω : Starts ω) (t w : ℝ) :
    ∀ s ∈ Icc (t - w) (t + w), radialExtreme false 2 t w ω ≤ radialDeficit 0 ω s ∧ radialDeficit 0 ω s ≤ radialExtreme true 2 t w ω := by
  have hc : IsCompact (radialDeficit 0 ω '' Icc (t - w) (t + w)) := isCompact_Icc.image (P44.radial_continuous hω 0).1
  intro s hs
  unfold radialExtreme
  rw [drift_two]
  exact ⟨csInf_le hc.bddBelow (mem_image_of_mem _ hs), le_csSup hc.bddAbove (mem_image_of_mem _ hs)⟩

theorem lat_pos {a : ChainShape} (ha : Good a) {t m : ℝ} {ω : ShapeSample} (hω : Starts ω) (h : 0 < ell t a (twoEndedAt (m, ω)) ∧ ell t a (twoEndedAt (m, ω)) < ⊤) :
    0 < ell t a (Lat ω) ∧ ell t a (Lat ω) < ⊤ := by
  obtain ⟨φ, hφ⟩ := good_closed ha
  obtain ⟨h1, h2⟩ := hφ.bounds t m hω (extreme_bounds hω t a.2.1)
  constructor
  · rw [pos_iff_ne_zero]; intro h0
    rw [h0, mul_zero] at h2; exact absurd h.1 (not_lt.2 h2)
  · rw [lt_top_iff_ne_top]; intro h0
    rw [h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at h1
    exact absurd h.2 (not_lt.2 h1)

theorem ell_mv {a : ChainShape} (ha : Good a) (t : ℝ) (ω : ShapeSample) : ell t a (Lat ω) = ell 0 a (Lat (mv t ω)) := by
  obtain ⟨φ, hφ⟩ := good_closed ha
  rw [ell, ell, ← chg_mv (hφ.conf 0) t ω]
  congr 2
  funext u
  simp [S49.seamChart]

theorem mp_shift [IsProbabilityMeasure (chainShapeLaw whole)] (t : ℝ) : MeasurePreserving (fun x : Smp => (mv t x.1, x.2)) plaw plaw :=
  (mp_mv t).prod (MeasurePreserving.id (chainShapeLaw whole))

/-- `1` where the length is 0 or infinite. -/
def bad (G : Set ChainShape) (p : CField × ℝ × ChainShape) : ℝ≥0∞ := if gEll G p = 0 ∨ gEll G p = ⊤ then 1 else 0

variable {G : Set ChainShape}

theorem measurable_bad (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) : Measurable (bad G) := by
  have m := measurable_gEll mG hG
  exact Measurable.ite ((m (measurableSet_singleton 0)).union (m (measurableSet_singleton ⊤))) measurable_const measurable_const

theorem bad_zero {p : CField × ℝ × ChainShape} : bad G p = 0 ↔ 0 < gEll G p ∧ gEll G p < ⊤ := by
  unfold bad
  split_ifs with h
  · simp only [one_ne_zero, false_iff, not_and_or, not_lt, nonpos_iff_eq_zero, top_le_iff]; exact h
  · simp only [true_iff]; rw [not_or] at h; exact ⟨pos_iff_ne_zero.2 h.1, lt_top_iff_ne_top.2 h.2⟩

section
attribute [local irreducible] bad

theorem bad_cut {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hF : InsideFree J) (hC : E4_chain) (mG : MeasurableSet G)
    (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) : ∫⁻ r, bad G (readCut r.1) ∂J = 0 := by
  refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
  filter_upwards [hJ.valid, ae_core hJ hF, ae_read hJ hC mG hG1] with r hr ht hg
  have he : gEll G (readCut r.1) = perim 2 r.core.1 := by
    rw [core_perim hr ht]; exact gEll_eq (h := r.1.1.1) (t := logRadius r.1.2) hg
  refine bad_zero.2 ?_
  rw [he]
  exact ⟨hr.finite.1.1, hr.finite.1.2.1⟩

theorem bad_some {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hF : InsideFree J) (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a)
    (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) :
    ∃ t₁ : ℝ, ∫⁻ x, bad G (twoEndedAt (x.1, x.2.1), t₁, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod (palmShapeInput whole) = 0 := by
  have := hC.1
  have mf := measurable_bad mG hG
  have h1 := (link_lintegral hJ hC mf).symm.trans (bad_cut hJ hF hC mG hG1)
  have h2 := (mul_eq_zero.1 h1).resolve_left (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have m3 : Measurable fun y : ℝ × ℝ × Smp => bad G (twoEndedAt (y.2.1, y.2.2.1), y.1, y.2.2.2) :=
    mf.comp ((P602.measurable_twoEndedAt.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk (measurable_fst.prodMk measurable_snd.snd.snd))
  exact ((lintegral_eq_zero_iff m3.lintegral_prod_right').1 h2).exists

theorem lat_some {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hF : InsideFree J) (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a)
    (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) : ∃ t₁ : ℝ, ∀ᵐ x : Smp ∂plaw, 0 < ell t₁ x.2 (Lat x.1) ∧ ell t₁ x.2 (Lat x.1) < ⊤ := by
  have := hC.1
  have mf := measurable_bad mG hG
  obtain ⟨t₁, h5⟩ := bad_some hJ hF hC mG hG hG1
  refine ⟨t₁, ?_⟩
  have h5' := (prod_symm mf t₁).symm.trans h5
  have m6 : Measurable fun x : Smp => ∫⁻ m, bad G (twoEndedAt (m, x.1), t₁, x.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)) :=
    (mf.comp (measurable_at t₁)).lintegral_prod_left'
  filter_upwards [(lintegral_eq_zero_iff m6).1 h5', ae_shape hG1, ae_starts] with x hx hg hω
  have hx' : ∫⁻ m, bad G (twoEndedAt (m, x.1), t₁, x.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)) = 0 := hx
  rw [lintegral_smul_measure, smul_eq_mul] at hx'
  have hx2 := (mul_eq_zero.1 hx').resolve_left two_ne_zero
  have m8 : Measurable fun m : ℝ => bad G (twoEndedAt (m, x.1), t₁, x.2) :=
    mf.comp ((P602.measurable_twoEndedAt.comp (measurable_id.prodMk measurable_const)).prodMk measurable_const)
  obtain ⟨m, hm⟩ := ((lintegral_eq_zero_iff m8).1 hx2).exists
  have hm' := bad_zero.1 (show bad G (twoEndedAt (m, x.1), t₁, x.2) = 0 from hm)
  rw [gEll_eq hg] at hm'
  exact lat_pos (hG _ hg) hω hm'

/-- The lateral length is positive and finite at every height. -/
theorem ae_lat (hE : E3_transfer) (hC : E4_chain) (t : ℝ) : ∀ᵐ x : Smp ∂plaw, 0 < ell t x.2 (Lat x.1) ∧ ell t x.2 (Lat x.1) < ⊤ := by
  have := hC.1
  obtain ⟨G, mG, hG, hG1⟩ := exists_good hE hC
  obtain ⟨J, hJ, hF⟩ := hE
  obtain ⟨t₁, h7⟩ := lat_some hJ hF hC mG hG hG1
  have mp : Measurable fun x : Smp => bad G (Lat x.1, 0, x.2) :=
    (measurable_bad mG hG).comp ((measurable_Lat.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have h8 : ∫⁻ x : Smp, bad G (Lat x.1, 0, x.2) ∂plaw = 0 := by
    rw [← (mp_shift t₁).lintegral_comp mp]
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [h7, ae_shape hG1] with x hx hg
    refine bad_zero.2 ?_
    rw [gEll_eq hg, ← ell_mv (hG _ hg)]; exact hx
  rw [← (mp_shift t).lintegral_comp mp] at h8
  filter_upwards [(lintegral_eq_zero_iff (mp.comp (mp_shift t).measurable)).1 h8, ae_shape hG1] with x hx hg
  have hx' := bad_zero.1 (show bad G (Lat (mv t x.1), 0, x.2) = 0 from hx)
  rw [gEll_eq hg, ← ell_mv (hG _ hg)] at hx'
  exact hx'
end

end CriticalFK.P619
