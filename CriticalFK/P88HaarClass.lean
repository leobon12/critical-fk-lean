import CriticalFK.P88Haar

/-! P88, part B: translations and inversion keep the class of `automorphismLaw`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical ComplexConjugate

namespace CriticalFK.P88
open S04

/-! ### Translations -/

theorem measurable_autM : Measurable fun p : DiskAut × DiskAut => autM p.1 p.2 := by
  have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  have a1 : Measurable fun p : DiskAut × DiskAut => p.1.1.1 := measurable_fst.subtype_val.fst
  have a2 : Measurable fun p : DiskAut × DiskAut => p.1.1.2 := measurable_fst.subtype_val.snd
  have b1 : Measurable fun p : DiskAut × DiskAut => p.2.1.1 := measurable_snd.subtype_val.fst
  have b2 : Measurable fun p : DiskAut × DiskAut => p.2.1.2 := measurable_snd.subtype_val.snd
  refine Measurable.subtype_mk (Measurable.prodMk ?_ ?_)
  · unfold autInv
    exact ((a1.div b2).add b1).div (measurable_const.add ((hc.comp b1).mul (a1.div b2)))
  · exact (a2.mul b2).mul ((measurable_const.add (a1.mul (hc.comp (b2.mul b1)))).div
      (measurable_const.add ((hc.comp a1).mul (b2.mul b1))))

theorem measurable_autM_right (h : DiskAut) : Measurable fun g => autM g h :=
  Measurable.comp (g := fun p : DiskAut × DiskAut => autM p.1 p.2) (f := fun g => (g, h)) measurable_autM
    (measurable_id.prodMk measurable_const)

theorem measurable_autM_left (g : DiskAut) : Measurable fun h => autM g h :=
  Measurable.comp (g := fun p : DiskAut × DiskAut => autM p.1 p.2) (f := fun h => (g, h)) measurable_autM
    (measurable_const.prodMk measurable_id)

theorem measurable_autI : Measurable autI := by
  have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  have a1 : Measurable fun p : DiskAut => p.1.1 := measurable_subtype_coe.fst
  have a2 : Measurable fun p : DiskAut => p.1.2 := measurable_subtype_coe.snd
  exact Measurable.subtype_mk ((a2.mul a1).neg.prodMk (hc.comp a2))

theorem qmp_right (h : DiskAut) : Measure.QuasiMeasurePreserving (fun g => autM g h) automorphismLaw automorphismLaw := by
  have hm : Measurable fun g => autM g h := measurable_autM_right h
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply hm hS]
  have h1 := (ae_aut_iff hS.compl).1 (measure_eq_zero_iff_ae_notMem.1 h0)
  refine measure_eq_zero_iff_ae_notMem.2 ((ae_aut_iff (hm hS).compl).2 ?_)
  have h2 := ae_ball (φ := autInv h) (ψ := autMap h) h1 (fun a ha => by rw [autInv_eq]; exact autMap_lt _ ha)
    (autMap_diff h) (fun a ha => autMap_autInv h ha.le)
  have h3 : ∀ᵐ a ∂lamB, ‖a‖ < 1 := (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun a ha => by simpa using ha
  filter_upwards [h2, h3] with a h4 ha
  have hb : ‖autInv h a‖ < 1 := by rw [autInv_eq]; exact autMap_lt _ ha
  have h5 := ae_rot (p := fun u => ∀ hu : ‖u‖ = 1, (⟨(autInv h a, u), hb, hu⟩ : DiskAut) ∈ Sᶜ)
    (h4.mono fun t ht hu => by rwa [autParameter_eq hb] at ht)
    (r := h.1.2 * ((1 + a * conj (h.1.2 * h.1.1)) / (1 + conj a * (h.1.2 * h.1.1))))
    (by have := (autM ⟨(a, 1), ha, norm_one⟩ h).2.2
        simpa [autM] using this)
  filter_upwards [h5] with t ht
  rw [mem_compl_iff, mem_preimage, autParameter_eq ha]
  have hu := (autM ⟨(a, cis' t), ha, cis'_norm t⟩ h).2.2
  have h6 := ht (by simpa [autM, mul_assoc] using hu)
  convert h6 using 2
  exact Subtype.ext (Prod.ext rfl (mul_assoc _ _ _))

theorem qmp_inv : Measure.QuasiMeasurePreserving autI automorphismLaw automorphismLaw := by
  have hm := measurable_autI
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply hm hS]
  have h1 := (ae_aut_iff hS.compl).1 (measure_eq_zero_iff_ae_notMem.1 h0)
  refine measure_eq_zero_iff_ae_notMem.2 ((ae_aut_iff (hm hS).compl).2 ?_)
  have hS' : MeasurableSet {p : ℂ × ℝ | autParameter p ∈ Sᶜ} := measurable_autParameter hS.compl
  have hS'' : MeasurableSet {p : ℂ × ℝ | autParameter p ∈ (autI ⁻¹' S)ᶜ} := measurable_autParameter (hm hS).compl
  have h2 : ∀ᵐ t ∂lamT, ∀ᵐ a ∂lamB, autParameter (a, t) ∈ Sᶜ := (Measure.ae_ae_comm hS').1 h1
  refine (Measure.ae_ae_comm hS'').2 ?_
  have hb : ∀ᵐ a ∂lamB, ‖a‖ < 1 := (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun a ha => by simpa using ha
  have h3 := ae_conj (p := fun u => ∀ hu : ‖u‖ = 1, ∀ᵐ a ∂lamB, ∀ ha : ‖a‖ < 1, (⟨(a, u), ha, hu⟩ : DiskAut) ∈ Sᶜ)
    (h2.mono fun t ht hu => ht.mono fun a h4 ha => by rwa [autParameter_eq ha] at h4)
  filter_upwards [h3] with t ht
  have hc : ‖conj (cis' t)‖ = 1 := by rw [RCLike.norm_conj]; exact cis'_norm t
  have h4 := ae_ball (φ := fun a => -(cis' t * a)) (ψ := fun a => -(conj (cis' t) * a)) (ht hc)
    (fun a ha => by rw [norm_neg, norm_mul, cis'_norm, one_mul]; exact ha) (by fun_prop)
    (fun a _ => by have := unit_mul_conj (cis'_norm t); linear_combination a * this)
  filter_upwards [h4, hb] with a h5 ha
  rw [mem_compl_iff, mem_preimage, autParameter_eq ha]
  exact h5 (by rw [norm_neg, norm_mul, cis'_norm, one_mul]; exact ha)

theorem qmp_left (g : DiskAut) : Measure.QuasiMeasurePreserving (fun h => autM g h) automorphismLaw automorphismLaw := by
  have h1 := (qmp_inv.comp (qmp_right (autI g))).comp qmp_inv
  refine ⟨measurable_autM_left g, ?_⟩
  convert h1.2 using 2
  funext h
  exact autM_inv g h

theorem haar_class : HaarClass automorphismLaw := by
  refine ⟨prob_aut, fun g => ?_⟩
  have e1 : autComp g = fun h => autM g h := funext fun h => autComp_eq g h
  have e2 : (fun h => autComp h g) = fun h => autM h g := funext fun h => autComp_eq h g
  rw [e1, e2]
  refine ⟨(qmp_left g).2, ?_, (qmp_right g).2, ?_⟩
  · have h1 := (qmp_left (autI g)).2.map (qmp_left g).1
    rw [Measure.map_map (qmp_left g).1 (qmp_left (autI g)).1] at h1
    have e : (fun h => autM g h) ∘ (fun h => autM (autI g) h) = id := funext fun h => autM_cancel g h
    rwa [e, Measure.map_id] at h1
  · have h1 := (qmp_right (autI g)).2.map (qmp_right g).1
    rw [Measure.map_map (qmp_right g).1 (qmp_right (autI g)).1] at h1
    have e : (fun h => autM h g) ∘ (fun h => autM h (autI g)) = id := funext fun h => autM_cancel_right g h
    rwa [e, Measure.map_id] at h1

theorem aut_product (g h : DiskAut) : ∀ z ∈ Metric.closedBall (0:ℂ) 1, autMap (autComp g h) z = autMap g (autMap h z) := by
  intro z hz
  rw [autComp_eq]
  exact autM_map g h (by simpa using hz)

end CriticalFK.P88
