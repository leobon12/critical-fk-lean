import CriticalFK.P604Defs
import CriticalFK.P603Disk
import MoT.S04L1

/-! P604, assembly: the law of `E1_below` on the sample space of the disk at 2. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P604
open S49

theorem Q_two : Q 2 = 2 := by unfold MoT.Q QuantumZipper.Qc; norm_num
theorem dr_two : dr 2 = 0 := by unfold dr; rw [Q_two]; ring

theorem dr_pos {γ : ℝ} (h : S04.Subcritical γ) : 0 < dr γ := by
  have h0 : 0 < γ := (Real.sqrt_nonneg _).trans_lt h.1
  have e : dr γ = (2 - γ) * (2 + γ) / (2 * γ) := by unfold dr MoT.Q QuantumZipper.Qc; field_simp; ring
  rw [e]
  exact div_pos (mul_pos (by linarith [h.2]) (by linarith)) (by linarith)

/-- At 2 this is the disk of S49. -/
theorem below_two (l : ℝ) : below 2 l = polarDisk l := by
  funext p
  unfold below polarDisk edgeValue deficit lastTime endT dfc
  rw [dr_two, Q_two]
  norm_num
  rfl

theorem map_wd {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞}
    (hg : Measurable g) : (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_map hs hg hf, Measure.map_apply hf hs, withDensity_apply _ (hf hs)]
  rfl

/-- The deficits are continuous. -/
theorem cont_rad (h : S01.U2_2_Coupling) : ∀ᵐ w ∂twoLaw, ∀ a, Continuous (dfc a w) := by
  have h1 := h.2.2.1
  have hp : MeasurePreserving (fun ω : S01.ShapeSample => (ω.1, ω.2.1)) S01.shapeLaw twoLaw :=
    (MeasurePreserving.id S01.vectorWiener).prod measurePreserving_fst
  have hs : ∀ᵐ x ∂(S01.vectorWiener.prod S01.vectorWiener).prod S01.lateralLaw,
      ∀ a, Continuous (S01.radialDeficit a (x.1.1, x.1.2, x.2)) :=
    (measurePreserving_prodAssoc S01.vectorWiener S01.vectorWiener S01.lateralLaw).quasiMeasurePreserving.ae (h1.mono fun ω H a => (H a).1)
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with w hw a
  obtain ⟨y, hy⟩ := hw.exists
  exact hy a

/-- `((w, M), G) ↦ (w, (G, M))`. -/
def swp (x : (Two × ℝ) × PField) : PolarSample := (x.1.1, x.2, x.1.2)
theorem measurable_swp : Measurable swp := by unfold swp; fun_prop

theorem polar_swp : polarLaw = ((twoLaw.prod (volume.restrict (Ioi (0 : ℝ)))).prod halfLat).map swp := by
  have h1 := measurePreserving_prodAssoc twoLaw (volume.restrict (Ioi (0 : ℝ))) halfLat
  have h2 : MeasurePreserving (Prod.map id Prod.swap : Two × (ℝ × PField) → Two × (PField × ℝ))
      (twoLaw.prod ((volume.restrict (Ioi (0 : ℝ))).prod halfLat)) (twoLaw.prod (halfLat.prod (volume.restrict (Ioi (0 : ℝ))))) :=
    (MeasurePreserving.id twoLaw).prod Measure.measurePreserving_swap
  exact (h2.comp h1).map_eq.symm

variable {γ l : ℝ}

theorem polar_path {q : Two × ℝ} (hc : Continuous (dfc (dr γ) q.1)) (G : PField) :
    polarBelow γ l (maxPath (dr γ) q, G) = below γ l (swp (q, G)) := by
  unfold polarBelow below swp
  dsimp only
  congr 1
  refine S03S2.reg_congr fun u hu => ?_
  have h1 : 0 < ‖u‖ ∧ ‖u‖ < 1 := by
    exact P603.mem_p.1 hu
  have h2 : 0 ≤ -Real.log ‖u‖ := by linarith [Real.log_neg h1.1 h1.2]
  have h3 : maxPath (dr γ) q (-Real.log ‖u‖).toNNReal =
      dr γ * -Real.log ‖u‖ + q.2 - dfc (dr γ) q.1 (endT (dr γ) q.1 q.2 - -Real.log ‖u‖) := by
    unfold maxPath
    rw [S04L1.toC_apply (by fun_prop), Real.coe_toNNReal _ h2]
  rw [h3, show endT (dr γ) q.1 q.2 - -Real.log ‖u‖ = Real.log ‖u‖ + endT (dr γ) q.1 q.2 by ring]
  unfold dr
  ring

/-- **The law below 2 on the common sample space.** -/
theorem spun_below (hU : S01.U2_2_Coupling) (hγ : S04.Subcritical γ) {C : ℝ} (hC : 0 < C)
    (hW : AEMeasurable (fun G : PField => perim γ G) halfLat) (hb : AEMeasurable (below γ l) polarLaw)
    (hB : AEMeasurable (polarBelow γ l) (MoT.wiener.prod halfLat))
    (h : spunLaw γ l = ENNReal.ofReal (C * l ^ 2) • ((MoT.wiener.prod halfLat).withDensity fun p =>
      ENNReal.ofReal ((perim γ p.2).toReal ^ (2 / γ * (Q γ - γ)))).map (polarBelow γ l))
    (h1 : AEMeasurable (maxPath (dr γ)) (twoLaw.prod (volume.restrict (Ioi (0 : ℝ)))) ∧
      MoT.wiener = ((twoLaw.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity fun q =>
        ENNReal.ofReal (2 * dr γ * Real.exp (-(2 * dr γ * q.2)))).map (maxPath (dr γ))) :
    spunLaw γ l = ENNReal.ofReal (C * l ^ 2 * (2 * dr γ)) • belowLaw γ l := by
  have ha := dr_pos hγ
  set a := dr γ with hadef
  set R := twoLaw.prod (volume.restrict (Ioi (0 : ℝ))) with hR
  obtain ⟨hm, hw⟩ := h1
  have hWm : AEMeasurable (fun G : PField => ENNReal.ofReal (wgt γ G)) halfLat := (hW.ennreal_toReal.pow_const _).ennreal_ofReal
  let W : PField → ℝ≥0∞ := hWm.mk _
  have mW : Measurable W := hWm.measurable_mk
  have eW : (fun G : PField => ENNReal.ofReal (wgt γ G)) =ᵐ[halfLat] W := hWm.ae_eq_mk
  let e : Two × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-(2 * a * q.2)))
  have me : Measurable e := by fun_prop
  let Ψ := hm.mk (maxPath a)
  have mΨ : Measurable Ψ := hm.measurable_mk
  have eΨ : maxPath a =ᵐ[R] Ψ := hm.ae_eq_mk
  let H := halfLat.withDensity W
  let X := (R.withDensity e).prod H
  have acX : X ≪ R.prod halfLat := (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
  -- the Brownian motion
  have w1 : MoT.wiener = ENNReal.ofReal (2 * a) • (R.withDensity e).map Ψ := by
    rw [← Measure.map_smul, ← withDensity_smul _ me]
    refine hw.trans ((Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_eq eΨ)).trans ?_)
    congr 2
    funext q
    exact ENNReal.ofReal_mul (by positivity)
    exact mΨ.aemeasurable
  have l1 : (MoT.wiener.prod halfLat).withDensity (fun p => ENNReal.ofReal ((perim γ p.2).toReal ^ (2 / γ * (Q γ - γ)))) =
      ENNReal.ofReal (2 * a) • X.map (Prod.map Ψ id) := by
    have e1 : (fun p : MoT.HalfPath × PField => ENNReal.ofReal ((perim γ p.2).toReal ^ (2 / γ * (Q γ - γ))))
        =ᵐ[MoT.wiener.prod halfLat] fun p => W p.2 := Measure.quasiMeasurePreserving_snd.ae_eq_comp eW
    rw [withDensity_congr_ae e1, ← prod_withDensity_right mW, w1, Measure.prod_smul_left]
    congr 1
    have := Measure.map_prod_map (R.withDensity e) H mΨ measurable_id
    rw [Measure.map_id] at this
    exact this
  -- the common sample space
  have r1 : polarLaw.withDensity (fun p => ENNReal.ofReal (Real.exp (-(2 * a * p.2.2))) * ENNReal.ofReal (wgt γ p.2.1)) = X.map swp := by
    have q1 : Measure.QuasiMeasurePreserving (fun p : PolarSample => p.2.1) polarLaw halfLat :=
      Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
    have e1 : (fun p : PolarSample => ENNReal.ofReal (Real.exp (-(2 * a * p.2.2))) * ENNReal.ofReal (wgt γ p.2.1))
        =ᵐ[polarLaw] fun p => ENNReal.ofReal (Real.exp (-(2 * a * p.2.2))) * W p.2.1 :=
      (q1.ae_eq_comp eW).mono fun p hp => congrArg (_ * ·) hp
    have mD : Measurable fun p : PolarSample => ENNReal.ofReal (Real.exp (-(2 * a * p.2.2))) * W p.2.1 :=
      (by fun_prop : Measurable fun p : PolarSample => ENNReal.ofReal (Real.exp (-(2 * a * p.2.2)))).mul
        (mW.comp (measurable_fst.comp measurable_snd))
    rw [withDensity_congr_ae e1, polar_swp, map_wd measurable_swp mD]
    congr 1
    exact (prod_withDensity me mW).symm
  have acP : X.map swp ≪ polarLaw := by rw [polar_swp]; exact acX.map measurable_swp
  have acB : X.map (Prod.map Ψ id) ≪ MoT.wiener.prod halfLat := by
    have h2 : (X.map (Prod.map Ψ id)) ≪ ENNReal.ofReal (2 * a) • X.map (Prod.map Ψ id) :=
      Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine h2.trans ?_
    rw [← l1]
    exact withDensity_absolutelyContinuous _ _
  have key : polarBelow γ l ∘ Prod.map Ψ id =ᵐ[X] below γ l ∘ swp := by
    refine acX.ae_eq ?_
    have h2 : ∀ᵐ q ∂(R), Ψ q = maxPath a q ∧ Continuous (dfc a q.1) := by
      filter_upwards [eΨ, Measure.quasiMeasurePreserving_fst.ae (cont_rad hU)] with q h3 h4
      exact ⟨h3.symm, h4 a⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2] with x hx
    show polarBelow γ l (Ψ x.1, x.2) = _
    rw [hx.1]
    exact polar_path hx.2 x.2
  unfold belowLaw
  rw [h, l1, Measure.map_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity), r1,
    AEMeasurable.map_map_of_aemeasurable (hB.mono_ac acB) (mΨ.prodMap measurable_id).aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (hb.mono_ac acP) measurable_swp.aemeasurable, Measure.map_congr key]
  exact hB.mono_ac acB

end CriticalFK.P604
