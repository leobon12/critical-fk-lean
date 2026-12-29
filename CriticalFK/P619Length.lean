import CriticalFK.P619Pos

/-! P619: stationarity and independence of the lateral length, and its comparison with the length on the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

variable {G : Set ChainShape}

/-- The lateral length, as a Borel function. -/
def latB (G : Set ChainShape) (t : ℝ) (y : PlaneField × ChainShape) : ℝ :=
  (gEll G (chargedCylinder 2 (restrictField deletedPlane y.1), t, y.2)).toReal

theorem measurable_latB (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) (t : ℝ) : Measurable (latB G t) :=
  ((measurable_gEll mG hG).comp ((((P47.measurable_chargedCylinder 2).comp (Lib.N2_3R.measurable_restrictField le_top)).comp measurable_fst).prodMk
    (measurable_const.prodMk measurable_snd))).ennreal_toReal

theorem latB_eq (t : ℝ) {x : Smp} (h : x.2 ∈ G) : lateralLen t x = latB G t (x.1.2.2, x.2) := by
  show (ell t x.2 (Lat x.1)).toReal = _
  rw [← gEll_eq h]; rfl

theorem lateralLen_mv (t : ℝ) {x : Smp} (h : Good x.2) : lateralLen t x = lateralLen 0 (mv t x.1, x.2) :=
  congrArg ENNReal.toReal (ell_mv h t x.1)

theorem lateral_ae (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) (t : ℝ) :
    AEMeasurable (lateralLen t) plaw := by
  have := hC.1
  exact ⟨fun x => latB G t (x.1.2.2, x.2), (measurable_latB mG hG t).comp (measurable_fst.snd.snd.prodMk measurable_snd), (ae_shape hG1).mono fun x hx => latB_eq t hx⟩

theorem seam_ae (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) (t : ℝ) :
    AEMeasurable (seamLen t) plaw := by
  have := hC.1
  have mt : Measurable fun ω => criticalTotal ω := measurable_cylS MeasurableSet.univ
  have m1 : Measurable fun x : Smp => -Real.log (criticalTotal x.1).toReal / 2 :=
    ((Real.measurable_log.comp (mt.comp measurable_fst).ennreal_toReal).neg).div_const 2
  exact ⟨_, ((measurable_gEll mG hG).comp ((measurable_at t).comp (m1.prodMk measurable_id))).ennreal_toReal, (ae_shape hG1).mono fun x hx => seamLen_eq t x hx⟩

/-- Stationarity. -/
theorem lateral_stat (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) (t : ℝ) :
    plaw.map (fun x => (lateralLen t x, x.2.2.1)) = plaw.map (fun x => (lateralLen 0 x, x.2.2.1)) := by
  have := hC.1
  have h0 : AEMeasurable (fun x : Smp => (lateralLen 0 x, x.2.2.1)) plaw := (lateral_ae hC mG hG hG1 0).prodMk measurable_snd.snd.fst.aemeasurable
  have h1 : (fun x : Smp => (lateralLen t x, x.2.2.1)) =ᵐ[plaw] (fun x : Smp => (lateralLen 0 x, x.2.2.1)) ∘ fun x => (mv t x.1, x.2) := by
    filter_upwards [ae_shape hG1] with x hx
    show (lateralLen t x, x.2.2.1) = (lateralLen 0 (mv t x.1, x.2), x.2.2.1)
    rw [lateralLen_mv t (hG _ hx)]
  have hm := mp_shift t
  rw [Measure.map_congr h1, ← AEMeasurable.map_map_of_aemeasurable (by rw [hm.map_eq]; exact h0) hm.measurable.aemeasurable, hm.map_eq]

/-- Independence of the radial part. -/
theorem lateral_indep (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) (t : ℝ) :
    IndepFun (fun x : Smp => (lateralLen t x, x.2.2.1)) (fun x : Smp => (x.1.1, x.1.2.1)) plaw := by
  have := hC.1
  set θ : Smp → (PlaneField × ChainShape) × (S01.VectorPath × S01.VectorPath) := fun x => ((x.1.2.2, x.2), (x.1.1, x.1.2.1))
  have hθ : MeasurePreserving θ plaw ((lateralLaw.prod (chainShapeLaw whole)).prod (vectorWiener.prod vectorWiener)) := by
    have e1 := (measurePreserving_prodAssoc vectorWiener vectorWiener lateralLaw).symm
    have e2 := e1.prod (MeasurePreserving.id (chainShapeLaw whole))
    have e3 := measurePreserving_prodAssoc (vectorWiener.prod vectorWiener) lateralLaw (chainShapeLaw whole)
    exact (Measure.measurePreserving_swap.comp e3).comp e2
  set X : PlaneField × ChainShape → ℝ × ℝ := fun y => (latB G t y, y.2.2.1)
  have mX : Measurable X := (measurable_latB mG hG t).prodMk measurable_snd.snd.fst
  have h1 : IndepFun (fun x : Smp => X (x.1.2.2, x.2)) (fun x : Smp => (x.1.1, x.1.2.1)) plaw := by
    have mA : Measurable fun x : Smp => X (x.1.2.2, x.2) := mX.comp (measurable_fst.comp hθ.measurable)
    have mB : Measurable fun x : Smp => (x.1.1, x.1.2.1) := measurable_snd.comp hθ.measurable
    rw [indepFun_iff_map_prod_eq_prod_map_map mA.aemeasurable mB.aemeasurable]
    have q1 : plaw.map (fun x : Smp => X (x.1.2.2, x.2)) = (lateralLaw.prod (chainShapeLaw whole)).map X := by
      have := (measurePreserving_fst (μ := lateralLaw.prod (chainShapeLaw whole)) (ν := vectorWiener.prod vectorWiener)).comp hθ
      rw [← this.map_eq, Measure.map_map mX this.measurable]; rfl
    have q2 : plaw.map (fun x : Smp => (x.1.1, x.1.2.1)) = vectorWiener.prod vectorWiener :=
      ((measurePreserving_snd (μ := lateralLaw.prod (chainShapeLaw whole)) (ν := vectorWiener.prod vectorWiener)).comp hθ).map_eq
    rw [q1, q2]
    have q3 := Measure.map_prod_map (lateralLaw.prod (chainShapeLaw whole)) (vectorWiener.prod vectorWiener) mX measurable_id
    rw [Measure.map_id] at q3
    rw [q3, ← hθ.map_eq, Measure.map_map (mX.prodMap measurable_id) hθ.measurable]; rfl
  refine h1.congr ?_ (ae_eq_refl _)
  filter_upwards [ae_shape hG1] with x hx
  show X (x.1.2.2, x.2) = _
  rw [latB_eq t hx]

theorem lateral_nonneg (t : ℝ) (x : Smp) : 0 ≤ lateralLen t x := ENNReal.toReal_nonneg
theorem seam_nonneg (t : ℝ) (x : Smp) : 0 ≤ seamLen t x := ENNReal.toReal_nonneg

theorem total_eq (ω : ShapeSample) : totalCylinderArea 2 ω = (criticalTotal ω).toReal := by
  unfold totalCylinderArea; rw [ite_eq_left rfl]

/-- **Comparison** of the two lengths. -/
theorem length_compare (hE : E3_transfer) (hC : E4_chain) (t : ℝ) : ∀ᵐ x ∂plaw,
    lateralLen t x * totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-radialExtreme true 2 t x.2.2.1 x.1) ≤ seamLen t x ∧
    seamLen t x ≤ lateralLen t x * totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-radialExtreme false 2 t x.2.2.1 x.1) := by
  have := hC.1
  have hA : ∀ᵐ x : Smp ∂plaw, 0 < criticalTotal x.1 ∧ criticalTotal x.1 < ⊤ :=
    (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).quasiMeasurePreserving.ae ae_total
  filter_upwards [ae_shape (ae_good hE hC), ae_starts, hA, ae_lat hE hC t] with x hg hω hAx hl
  obtain ⟨φ, hφ⟩ := good_closed hg
  obtain ⟨h1, h2⟩ := hφ.bounds t (-Real.log (criticalTotal x.1).toReal / 2) hω (extreme_bounds hω t x.2.2.1)
  have hs : seamLen t x = (ell t x.2 (twoEndedAt (-Real.log (criticalTotal x.1).toReal / 2, x.1))).toReal := rfl
  have hL : lateralLen t x = (ell t x.2 (Lat x.1)).toReal := rfl
  have hp : 0 < (criticalTotal x.1).toReal := ENNReal.toReal_pos hAx.1.ne' hAx.2.ne
  have key : ∀ y : ℝ, lateralLen t x * totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-y) =
      (ENNReal.ofReal (Real.exp (-Real.log (criticalTotal x.1).toReal / 2 - y)) * ell t x.2 (Lat x.1)).toReal := fun y => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hL, total_eq, Real.rpow_def_of_pos hp, mul_assoc, ← Real.exp_add, mul_comm]
    congr 2; ring
  have ht : ∀ z : ℝ, ENNReal.ofReal (Real.exp z) * ell t x.2 (Lat x.1) ≠ ⊤ := fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl.2.ne
  rw [key, key, hs]
  exact ⟨ENNReal.toReal_mono (h2.trans_lt (lt_top_iff_ne_top.2 (ht _))).ne h1, ENNReal.toReal_mono (ht _) h2⟩

end CriticalFK.P619
