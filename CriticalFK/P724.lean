import CriticalFK.P724Step
import CriticalFK.P616Path
import MoT.S05M6
import CriticalFK.P626Good
import CriticalFK.P626Hole

/-! P724: `P626.Gap6`, the lengths from the two sides of a loop of the disk are the same measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3 P626

/-- The bad pairs of the punctured disk. -/
def B1 : Set (PField × LoopCollection) := Bad pWin (S43.disk 1)
theorem b1_stable : Stable B1 := bad_stable (disk_p le_rfl)

theorem polar_cont {l : ℝ} {p : PolarSample} (hp : Continuous (deficit p.1)) :
    ContinuousOn (fun u : ℂ => edgeValue l p.2.1 + p.2.2 - deficit p.1 (Real.log ‖u‖ + lastTime p.1 p.2.2) -
      2 * Real.log ‖u‖) (points pWin) :=
  (continuousOn_const.sub (hp.comp_continuousOn (P603.cont_logp.add continuousOn_const))).sub
    (continuousOn_const.mul P603.cont_logp)

/-- A null event for `(f x, y)`, from the one for `(x', y)`. -/
theorem qmp_prod {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} [SFinite ρ] {f : X → Y} (hf : Measure.QuasiMeasurePreserving f μ ν) {p : Y × Z → Prop}
    (h : ∀ᵐ x ∂ν.prod ρ, p x) : ∀ᵐ x ∂μ.prod ρ, p (f x.1, x.2) := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hm : Measurable (Prod.map f (id : Z → Z)) := hf.measurable.prodMap measurable_id
  refine measure_mono_null (t := Prod.map f (id : Z → Z) ⁻¹' N) (fun x hx => hN hx) ?_
  exact (Measure.measure_prod_null (hm mN)).2 (hf.ae ((Measure.measure_prod_null mN).1 h0))

theorem turn_family (γ : ℝ) :
    Measurable fun p : PField × ℝ => chg γ pWin (fun u => Complex.exp (p.2 * Complex.I) * u) p.1 :=
  S05M6.measurable_chg_family (U := pWin) (V := pWin) γ
    (F := fun (θ : ℝ) u => Complex.exp (θ * Complex.I) * u)
    (fun θ => P612.rotation_conf (Complex.norm_exp_ofReal_mul_I θ)) fun z _ => by
      have : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) * z := by fun_prop
      exact this.measurable

theorem turnBy_meas (γ : ℝ) : Measurable fun p : ℝ × PField => turnBy γ p.1 p.2 :=
  Measurable.comp (g := fun p : PField × ℝ => chg γ pWin (fun u => Complex.exp (p.2 * Complex.I) * u) p.1)
    (f := Prod.swap) (turn_family γ) measurable_swap

/-- The law of the two vector paths. -/
def pathsLaw : Measure P616.Paths := S01.vectorWiener.prod S01.vectorWiener
instance : IsProbabilityMeasure pathsLaw := by unfold pathsLaw; infer_instance

theorem ae_deficit_cont : ∀ᵐ w ∂pathsLaw, Continuous (deficit w) := by
  have h0 : ∀ᵐ w ∂S01.vectorWiener, ∀ i, w i 0 = 0 := by
    refine ae_all_iff.2 fun i => ?_
    have h : ∀ᵐ b ∂wiener, b 0 = 0 := by
      rw [S04L1.wiener_eq]; exact S04L1.ae_wiener_zero
    exact (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae h
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h0,
    measurePreserving_snd.quasiMeasurePreserving.ae h0] with w h1 h2
  exact P616.deficit_cont h1 h2

/-- From the lateral field to the disk of length `l`, turned by a uniform angle. -/
theorem spun_null (hE : S49.E1_polar) (H : halfLat.prod nest B1 = 0) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ x ∂(spunLaw 2 l).prod nest, x ∉ B1 := by
  obtain ⟨hm, he⟩ := hE l hl
  haveI : SFinite polarLaw := by unfold polarLaw; infer_instance
  have H' : ∀ᵐ x ∂halfLat.prod nest, x ∉ B1 := by simpa [ae_iff] using H
  have q1 : Measure.QuasiMeasurePreserving (fun p : PolarSample => p.2.1) polarLaw halfLat :=
    (Measure.quasiMeasurePreserving_fst (μ := halfLat) (ν := volume.restrict (Ioi (0 : ℝ)))).comp
      (Measure.quasiMeasurePreserving_snd (μ := pathsLaw))
  have h1 : ∀ᵐ x ∂polarLaw.prod nest, (x.1.2.1, x.2) ∉ B1 :=
    qmp_prod q1 H'
  have h2 : ∀ᵐ x ∂polarLaw.prod nest, Continuous (deficit x.1.1) :=
    have hq : ∀ᵐ p ∂polarLaw, Continuous (deficit p.1) :=
      (Measure.quasiMeasurePreserving_fst (μ := pathsLaw)
        (ν := halfLat.prod (volume.restrict (Ioi (0 : ℝ))))).ae ae_deficit_cont
    Measure.quasiMeasurePreserving_fst.ae hq
  rw [he, Measure.prod_smul_left]
  refine Measure.ae_smul_measure ?_ _
  rw [map_left hm]
  haveI : StandardBorelSpace S01.VectorPath := inferInstanceAs (StandardBorelSpace (Fin 3 → MoT.HalfPath))
  refine S15O3.ae_map_law (aem_left hm) ?_
  filter_upwards [h1, h2] with x a b c
  exact a ((b1_stable _ _ _ (polar_cont b)).1 c)

theorem turn_back {θ : ℝ} {h : PField} {Γ : LoopCollection} (H : (h, turnL θ Γ) ∈ B1) : (turnBy 2 θ h, Γ) ∈ B1 := by
  set c := turnC θ with hc
  have c0 := turnC_ne θ
  have cn := turnC_norm θ
  have cn' : ‖c⁻¹‖ = 1 := by rw [norm_inv, cn, inv_one]
  set f := (P723.mulS c c0).symm with hf
  have hfz (z : ℂ) : f (pt z) = pt (c⁻¹ * z) := by
    rw [hf, Homeomorph.symm_apply_eq, P723.mulS_pt, mul_inv_cancel_left₀ c0]
  have r1 := P612.rotation_conf cn
  have r2 := P612.rotation_conf cn'
  refine bad_push r2 f ?_ (by rw [hfz, mul_zero]) (fun z _ => hfz z) (disk_p le_rfl) ?_ (Γ := Γ)
    (Δ := turnL θ Γ) (into_symm f Γ) ?_
  · rw [hf, Homeomorph.symm_apply_eq]; exact P723.mulS_pole.symm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨c⁻¹ * z, mem_ball_zero_iff.2 ?_, (hfz z).symm⟩
    rw [norm_mul, cn', one_mul]; exact mem_ball_zero_iff.1 hz
  · have e : chg 2 pWin (fun z => c⁻¹ * z) (turnBy 2 θ h) = h := by
      rw [turnBy_eq, chg_comp 2 r1 r2]
      have e1 : ((fun u => turnC θ * u) ∘ fun z => c⁻¹ * z) = id := funext fun z => mul_inv_cancel_left₀ c0 z
      rw [e1, S03S2.chg_incl 2 le_rfl, P202.restrict_self]
    rw [e]; exact H

/-- The root of the disk is chosen again. -/
theorem disc_null (hN : S43.NestedDisk) {l : ℝ} (H : ∀ᵐ x ∂(spunLaw 2 l).prod nest, x ∉ B1) :
    ∀ᵐ x ∂(discLaw 2 l).prod nest, x ∉ B1 := by
  haveI := markedDisk_sfinite l
  haveI : SFinite (discLaw 2 l) := by unfold discLaw; infer_instance
  haveI : SFinite angleLaw := by unfold angleLaw; infer_instance
  have hm : AEMeasurable (fun p : ℝ × PField => turnBy 2 p.1 p.2) (angleLaw.prod (discLaw 2 l)) := (turnBy_meas 2).aemeasurable
  rw [spunLaw, map_left hm] at H
  have h1 := ae_of_ae_map (aem_left hm) H
  have h2 : ∀ᵐ x ∂angleLaw.prod ((discLaw 2 l).prod nest), (turnBy 2 x.1 x.2.1, x.2.2) ∉ B1 :=
    (measurePreserving_prodAssoc angleLaw (discLaw 2 l) nest).symm.quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  have ha : angleLaw ≠ 0 := by
    unfold angleLaw
    rw [Ne, Measure.ennreal_smul_eq_zero, not_or]
    refine ⟨ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top, ?_⟩
    rw [Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero, not_le]
    positivity
  haveI : (ae angleLaw).NeBot := ae_neBot.2 ha
  obtain ⟨θ, hθ⟩ := h3.exists
  have hT := (MeasurePreserving.id (discLaw 2 l)).prod (turnL_law hN θ)
  rw [← hT.map_eq]
  exact S15O3.ae_map_law hT.measurable.aemeasurable (hθ.mono fun x hx hb => hx (turn_back hb))

/-- **`P626.Gap6`.** -/
theorem Gap6_of (hU : S43.U6_1a) (hE : S49.E1_polar) : P626.Gap6 := by
  intro hl h1 h2 h3 l hl0
  have h4 : dirP.prod nest B1 = 0 := by
    have := badM_zero hU hl h1 h2 h3
    unfold badM at this
    rwa [min_self] at this
  have h5 : halfLat.prod nest B1 = 0 := by rw [half_free b1_stable, ← dir_free b1_stable, h4]
  filter_upwards [disc_null (P38.NestedDisk_of hU) (spun_null hE h5 hl0)] with x hx i hs hsub h0
  have hd : (occurrenceLoop i).trace ⊆ S43.disk 1 := hsub.trans (image_mono fun z hz =>
    mem_ball_zero_iff.2 (P603.mem_p.1 hz).2)
  have M : Match x.1 (occurrenceLoop i) := by
    by_contra hn
    exact hx ⟨i, hs, hd, h0, hn⟩
  exact M.disk (disk_inside_subset hs hsub)

end CriticalFK.P724

#print axioms CriticalFK.P724.Gap6_of
