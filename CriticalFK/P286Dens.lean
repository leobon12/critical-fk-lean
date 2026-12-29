import CriticalFK.P286Scaling

/-! P286, 18: the density of the common length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (NearBelow disksLaw rate beadWeight)
open MoT.POIA (nexp nexp_le_one measurable_nexp nexp_ofReal)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {G : Set Curve} {c : ℝ≥0∞}

/-- What is used of the set `G` of curves. -/
structure Setup (c : ℝ≥0∞) (γ : ℝ) (G : Set Curve) : Prop where
  near : NearBelow γ
  c0 : 0 < c
  c1 : c ≠ ⊤
  meas : MeasurableSet G
  geom : ∀ c ∈ G, S12G.ChordGeom (γ ^ 2) (wsT γ) c
  geo : ∀ᵐ r ∂disksLaw γ, Geo c γ G r

/-- The part up to `u`. -/
def Up (γ : ℝ) (G : Set Curve) (u : ℝ) (r : RawChain (Dec hWin 1)) : DD γ := SS γ G (Sk04.upTo u r)

variable (H : Setup c γ G)
include H

theorem Setup.walk : Walk (disksLaw γ) (ell c γ) (SS γ G) (Up γ G) (fun u r => SS γ G (Sk04.after u r)) :=
  walk_disks H.near H.c1 H.meas H.geom H.geo

theorem Setup.pos : ∀ᵐ r ∂disksLaw γ, 0 < ell c γ (Up γ G 1 r) := H.geo.mono fun _ h => h.up_pos H.geom H.c0 one_pos

/-- Almost every label and chain. -/
theorem Setup.ae_two {p : ℝ → RawChain (Dec hWin 1) → Prop} (hp : ∀ r, Geo c γ G r → ∀ u, 0 < u → p u r) :
    ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ r ∂disksLaw γ, p u r :=
  (ae_restrict_mem measurableSet_Ioi).mono fun u hu => H.geo.mono fun r hr => hp r hr u hu

theorem Setup.II_congr {g g' : ℝ≥0∞ → ℝ≥0∞} (h : ∀ y, 0 < y → y ≠ ⊤ → g y = g' y) : II c γ G g = II c γ G g' :=
  lintegral_congr_ae ((H.ae_two (p := fun u r => 0 < ell c γ (SS γ G (Sk04.upTo u r)) ∧ ell c γ (SS γ G (Sk04.upTo u r)) ≠ ⊤)
    fun _ hr _ hu => ⟨hr.up_pos H.geom H.c0 hu, hr.fin H.geom H.c1 _⟩).mono fun u hu => lintegral_congr_ae (hu.mono fun r hr => h _ hr.1 hr.2))

theorem Setup.II_mono {g g' : ℝ≥0∞ → ℝ≥0∞} (h : ∀ y, 0 < y → y ≠ ⊤ → g y ≤ g' y) : II c γ G g ≤ II c γ G g' :=
  lintegral_mono_ae ((H.ae_two (p := fun u r => 0 < ell c γ (SS γ G (Sk04.upTo u r)) ∧ ell c γ (SS γ G (Sk04.upTo u r)) ≠ ⊤)
    fun _ hr _ hu => ⟨hr.up_pos H.geom H.c0 hu, hr.fin H.geom H.c1 _⟩).mono fun u hu => lintegral_mono_ae (hu.mono fun r hr => h _ hr.1 hr.2))

theorem Setup.meas_two : Measurable fun q : ℝ × RawChain (Dec hWin 1) => ell c γ (SS γ G (Sk04.upTo q.1 q.2)) :=
  (meas_ell c γ).comp ((meas_SS H.meas H.geom).comp meas_upTo₂)

/-- Scaling by a number. -/
theorem Setup.scale {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) {x : ℝ} (hx : 0 < x) :
    II c γ G (fun y => g (ENNReal.ofReal x * y)) = ENNReal.ofReal (x ^ (-rate γ 2)) * II c γ G g := by
  have h0 : 0 < γ := (CriticalFK.P286.near H.near).1.1
  have h1 := II_scale (c := c) H.near H.meas H.geom hg (2 / γ * Real.log x)
  have e1 : Real.exp (γ / 2 * (2 / γ * Real.log x)) = x := by
    rw [show γ / 2 * (2 / γ * Real.log x) = Real.log x by field_simp, Real.exp_log hx]
  have e2 : (Real.exp (wedgeDrift γ 2 * (2 / γ * Real.log x)))⁻¹ = x ^ (-rate γ 2) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_neg]; congr 1; unfold rate; ring
  rw [e1, e2] at h1
  exact h1

/-- The mass of the lengths at most 1. -/
def mass1 (c : ℝ≥0∞) (γ : ℝ) (G : Set Curve) : ℝ≥0∞ := II c γ G (fun y => if y.toReal ≤ 1 then 1 else 0)

omit H in
theorem Setup.green_eq : II c γ G nexp = green (disksLaw γ) (ell c γ) (Up γ G) := rfl

theorem Setup.mass_fin : mass1 c γ G ≠ ⊤ := by
  have h1 : mass1 c γ G ≤ II c γ G (fun y => (ENNReal.ofReal (Real.exp (-1)))⁻¹ * nexp y) := H.II_mono fun y _ hy => by
    split_ifs with h
    · rw [← ENNReal.ofReal_toReal hy, nexp_ofReal ENNReal.toReal_nonneg, mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top), one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
    · exact zero_le
  have h2 : II c γ G (fun y => (ENNReal.ofReal (Real.exp (-1)))⁻¹ * nexp y) = (ENNReal.ofReal (Real.exp (-1)))⁻¹ * II c γ G nexp := by
    have m1 := H.meas_two
    have m2 : Measurable fun q : ℝ × RawChain (Dec hWin 1) => nexp (ell c γ (SS γ G (Sk04.upTo q.1 q.2))) := measurable_nexp.comp m1
    have := H.walk.prob
    unfold II
    rw [← lintegral_const_mul _ m2.lintegral_prod_right']
    refine lintegral_congr fun u => ?_
    exact lintegral_const_mul _ (m2.comp (measurable_const.prodMk measurable_id))
  rw [h2, Setup.green_eq] at h1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (H.walk.green_lt H.pos).ne) h1

theorem Setup.mass_le {t : ℝ} (ht : 0 < t) : II c γ G (fun y => if y.toReal ≤ t then 1 else 0) = ENNReal.ofReal (t ^ rate γ 2) * mass1 c γ G := by
  have hg : Measurable fun y : ℝ≥0∞ => if y.toReal ≤ t then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_le ENNReal.measurable_toReal measurable_const) measurable_const measurable_const
  have h := H.scale hg ht
  have e : (fun y : ℝ≥0∞ => if (ENNReal.ofReal t * y).toReal ≤ t then (1 : ℝ≥0∞) else 0) = fun y => if y.toReal ≤ 1 then 1 else 0 := by
    funext y
    refine if_congr ?_ rfl rfl
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
    exact ⟨fun h => le_of_mul_le_mul_left (by linarith) ht, fun h => by nlinarith⟩
  rw [e] at h
  unfold mass1
  have hp : 0 < t ^ rate γ 2 := Real.rpow_pos_of_pos ht _
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

theorem Setup.rate_pos : 0 < rate γ 2 := by
  have := drift_two (CriticalFK.P286.near H.near).1
  have := (CriticalFK.P286.near H.near).1.1
  unfold rate; positivity

/-- **The common length has the density `T^(a-1)`.** -/
theorem Setup.density {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) : II c γ G g =
    mass1 c γ G * ENNReal.ofReal (rate γ 2) * ∫⁻ T in Ioi 0, g (ENNReal.ofReal T) * ENNReal.ofReal (T ^ (rate γ 2 - 1)) := by
  have ha := H.rate_pos
  have := H.walk.prob
  set a := rate γ 2
  set K := mass1 c γ G * ENNReal.ofReal a with hK
  let φ : ℝ × RawChain (Dec hWin 1) → ℝ := fun q => (ell c γ (SS γ G (Sk04.upTo q.1 q.2))).toReal
  have mφ : Measurable φ := H.meas_two.ennreal_toReal
  let m := ((volume.restrict (Ioi (0 : ℝ))).prod (disksLaw γ)).map φ
  have hm : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ t, g t ∂m = II c γ G fun y => g y.toReal := fun g hg => by
    show ∫⁻ t, g t ∂(Measure.map φ _) = _
    rw [lintegral_map hg mφ]
    exact lintegral_prod (fun q => g (φ q)) (hg.comp mφ).aemeasurable
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity fun T => K * ENNReal.ofReal (T ^ (a - 1))
  have md : Measurable fun T : ℝ => K * ENNReal.ofReal (T ^ (a - 1)) := by fun_prop
  have h1 : ∀ t : ℝ, m (Iic t) = ν (Iic t) ∧ m (Iic t) ≠ ⊤ := fun t => by
    have e1 : m (Iic t) = II c γ G fun y => if y.toReal ≤ t then 1 else 0 := by
      rw [← lintegral_indicator_one measurableSet_Iic, hm _ (measurable_one.indicator measurableSet_Iic)]
      rfl
    have e2 : ν (Iic t) = K * ∫⁻ T in Ioc 0 t, ENNReal.ofReal (T ^ (a - 1)) := by
      show (Measure.withDensity _ _) _ = _
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, lintegral_const_mul _ (by fun_prop)]
    rcases le_or_gt t 0 with ht | ht
    · have e3 : m (Iic t) = 0 := by
        rw [e1, H.II_congr (g' := fun _ => 0) fun y h0 h1 => ite_eq_right fun h => absurd (ENNReal.toReal_pos h0.ne' h1) (not_lt.2 (h.trans ht))]
        simp [II]
      rw [e3, e2, Ioc_eq_empty (not_lt.2 ht)]
      simp
    · have e3 : m (Iic t) = ENNReal.ofReal (t ^ a) * mass1 c γ G := e1.trans (H.mass_le ht)
      refine ⟨?_, e3 ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top H.mass_fin⟩
      rw [e3, e2, P287.lint_head ha ht.le, hK, mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ _ ha.ne', mul_comm]
  have h2 : m = ν := by
    have hd : ∀ (ρ : Measure ℝ) {s t : ℝ}, s < t → ρ (Iic s) ≠ ⊤ → ρ (Ioc s t) = ρ (Iic t) - ρ (Iic s) := fun ρ s t hst hf => by
      rw [← measure_sdiff (Iic_subset_Iic.2 hst.le) measurableSet_Iic.nullMeasurableSet hf]
      congr 1; ext x; simp [and_comm]
    refine Measure.ext_of_Ioc' m ν (fun s t hst => ne_top_of_le_ne_top (h1 t).2 (measure_mono Ioc_subset_Iic_self)) fun s t hst => ?_
    rw [hd m hst (h1 s).2, hd ν hst ((h1 s).1 ▸ (h1 s).2), (h1 s).1, (h1 t).1]
  have mg : Measurable fun T : ℝ => g (ENNReal.ofReal T) := hg.comp ENNReal.measurable_ofReal
  have e4 : II c γ G g = ∫⁻ t, g (ENNReal.ofReal t) ∂m := by
    rw [hm _ mg]
    exact H.II_congr fun y _ hy => by rw [ENNReal.ofReal_toReal hy]
  rw [e4, h2]
  show ∫⁻ t, _ ∂(Measure.withDensity _ _) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ md mg, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun T => ?_
  simp only [Pi.mul_apply]
  ring

end CriticalFK.P286
