import CriticalFK.P35FieldNull

/-! P35: null sets of the slab sampler (bridge inside, two tails below the barrier), read on the paths. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S24_N7

/-- The noise in the order of the gluing. -/
def slabPath (K : ℝ) (T : ℝ≥0) (q : (ℝ × ℝ) × S16.SlabNoise) : C(ℝ, ℝ) :=
  glued K T (brid (2 * T) q.1.1 q.1.2 q.2.1, (q.2.2.1, q.2.2.2.1))

theorem measurable_slabPath (K : ℝ) (T : ℝ≥0) : Measurable (slabPath K T) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × S16.SlabNoise => ((q.1.1, q.2.1), q.1.2) :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_fst.snd
  have h2 := (measurable_brid (2 * T)).comp h1
  have h3 : Measurable fun q : (ℝ × ℝ) × S16.SlabNoise => (q.2.2.1, q.2.2.2.1) :=
    measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst
  have h4 := (measurable_glued K T).comp (h2.prodMk h3)
  exact h4

theorem tailHeight_eq (K x : ℝ) (w : S01.VectorPath) (t : ℝ≥0) : S16.tailHeight K x w t = tail K x w t := by
  change _ = K - MoT.Pf.S01_E2.nrm fun i => axis (K - x) i + w i t
  rw [MoT.Pf.S01_E2.nrm_eq]
  simp [S16.tailHeight, axis]

/-- For paths from zero and end points below the barrier the radial part of the slab field is the glued path. -/
theorem slabRadial_eq {K : ℝ} {T : ℝ≥0} (hT : 0 < T) {xy : ℝ × ℝ} (h1 : xy.1 < K) (h2 : xy.2 < K) {w : S16.SlabNoise}
    (w0 : w.1 0 = 0) (w1 : ∀ i, w.2.1 i 0 = 0) (w2 : ∀ i, w.2.2.1 i 0 = 0) (t : ℝ) :
    S16.slabRadial T K xy w t = slabPath K T (xy, w) t := by
  have hT2 : 0 < 2 * T := by positivity
  have b0 : brid (2 * T) xy.1 xy.2 w.1 0 = xy.1 := brid_zero _ _ _ w0
  have b1 : brid (2 * T) xy.1 xy.2 w.1 (2 * T) = xy.2 := brid_end hT2 _ _ _
  unfold S16.slabRadial slabPath glued
  simp only [b0, b1]
  split_ifs with h h'
  · rw [glue_left T _ (by simp only [b0]; exact tail_zero h1.le w1) h, tailHeight_eq]
  · rw [glue_right T _ (by simp only [b1]; exact tail_zero h2.le w2) h', tailHeight_eq]
  · have h3 := not_lt.1 h
    have h4 := not_lt.1 h'
    rw [glue_mid T _ h3 h4]
    have h5 : 0 ≤ t + T := by linarith
    change (1 - (t + T) / (2 * T)) * xy.1 + (t + T) / (2 * T) * xy.2 + w.1 (t + T).toNNReal - (t + T) / (2 * T) * w.1 (2 * (T : ℝ)).toNNReal =
      (1 - ((t + T).toNNReal : ℝ) / ((2 * T : ℝ≥0) : ℝ)) * xy.1 + ((t + T).toNNReal : ℝ) / ((2 * T : ℝ≥0) : ℝ) * xy.2 +
        w.1 (t + T).toNNReal - ((t + T).toNNReal : ℝ) / ((2 * T : ℝ≥0) : ℝ) * w.1 (2 * T)
    have e2 : (2 * (T : ℝ)).toNNReal = 2 * T := by
      apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; push_cast; ring
    rw [Real.coe_toNNReal _ h5, e2]
    push_cast
    ring

theorem ae_noise_zero : ∀ᵐ w ∂S16.slabNoiseLaw, w.1 0 = 0 ∧ (∀ i, w.2.1 i 0 = 0) ∧ ∀ i, w.2.2.1 i 0 = 0 := by
  have h0 : ∀ᵐ b ∂S01.vectorWiener, ∀ i, b i (0 : ℝ≥0) = 0 := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae zero_ae
  have a1 : ∀ᵐ w ∂S16.slabNoiseLaw, w.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae zero_ae
  have a2 : ∀ᵐ w ∂S16.slabNoiseLaw, ∀ i, w.2.1 i 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h0)
  have a3 : ∀ᵐ w ∂S16.slabNoiseLaw, ∀ i, w.2.2.1 i 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h0))
  filter_upwards [a1, a2, a3] with w b1 b2 b3 using ⟨b1, b2, b3⟩

instance : IsProbabilityMeasure S16.slabNoiseLaw := by unfold S16.slabNoiseLaw; infer_instance

theorem measurable_slabMap (K : ℝ) (T : ℝ≥0) :
    Measurable fun s : (ℝ × ℝ) × S16.SlabNoise => P50.fieldOf (slabPath K T s) s.2.2.2.2 := by
  have g1 : Measurable fun s : (ℝ × ℝ) × S16.SlabNoise => s.2 := measurable_snd
  have g2 := g1.snd.snd.snd
  have h := P50.measurable_fieldOf.comp ((measurable_slabPath K T).prodMk g2)
  exact h

/-- Fubini for null sets in the order of the slab noise. -/
theorem ae_noise {α β β' γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β'] [MeasurableSpace γ]
    [MeasurableSpace δ] (e : Measure γ) (μ : Measure α) (ν : Measure β) (ν' : Measure β') (π : Measure δ)
    [SFinite e] [SFinite μ] [SFinite ν] [SFinite ν'] [SFinite π] {A : Set (γ × (α × (β × (β' × δ))))} (hA : MeasurableSet A) :
    (∀ᵐ q ∂e.prod (μ.prod (ν.prod (ν'.prod π))), q ∈ A) ↔
      ∀ᵐ c ∂e, ∀ᵐ w ∂μ, ∀ᵐ z ∂ν.prod ν', ∀ᵐ y ∂π, (c, (w, (z.1, (z.2, y)))) ∈ A := by
  rw [Measure.ae_prod_iff_ae_ae (p := fun q => q ∈ A) hA]
  refine eventually_congr (ae_of_all _ fun c => ?_)
  have hc : MeasurableSet {q : α × (β × (β' × δ)) | (c, q) ∈ A} := measurable_prodMk_left hA
  rw [Measure.ae_prod_iff_ae_ae (p := fun q => (c, q) ∈ A) hc]
  refine eventually_congr (ae_of_all _ fun w => ?_)
  have hw : MeasurableSet {q : β × (β' × δ) | (c, (w, q)) ∈ A} := measurable_prodMk_left hc
  have hassoc := measurePreserving_prodAssoc ν ν' π
  have h1 := ae_map_iff (μ := (ν.prod ν').prod π) (p := fun q => (c, (w, q)) ∈ A) hassoc.measurable.aemeasurable hw
  rw [hassoc.map_eq] at h1
  rw [h1]
  have h3 : MeasurableSet {q : (β × β') × δ | (c, (w, MeasurableEquiv.prodAssoc q)) ∈ A} := hassoc.measurable hw
  exact Measure.ae_prod_iff_ae_ae (p := fun q : (β × β') × δ => (c, (w, MeasurableEquiv.prodAssoc q)) ∈ A) h3

/-- The slab field of the glued path. -/
def slabMap (K : ℝ) (T : ℝ≥0) (s : (ℝ × ℝ) × S16.SlabNoise) : S01.CylinderField := P50.fieldOf (slabPath K T s) s.2.2.2.2

theorem slabMap_good (K : ℝ) (T : ℝ≥0) (N : Set S01.CylinderField) (p : ℝ × ℝ) (w : MoT.HalfPath) :
    (∀ᵐ z ∂V3.prod V3, ∀ᵐ Y ∂S01.lateralLaw, slabMap K T (p, (w, (z.1, (z.2, Y)))) ∉ N) ↔
      brid (2 * T) p.1 p.2 w ∈ Good K T (pathNull N) := by
  have e (z : (Fin 3 → MoT.HalfPath) × (Fin 3 → MoT.HalfPath)) :
      (∀ᵐ Y ∂S01.lateralLaw, slabMap K T (p, (w, (z.1, (z.2, Y)))) ∉ N) ↔ glued K T (brid (2 * T) p.1 p.2 w, z) ∉ pathNull N :=
    (notMem_pathNull (N := N) (X := glued K T (brid (2 * T) p.1 p.2 w, z))).symm
  exact eventually_congr (ae_of_all _ e)

theorem noise_null (K : ℝ) (T : ℝ≥0) (ends : Measure (ℝ × ℝ)) [SFinite ends] {N : Set S01.CylinderField} (hN : MeasurableSet N) :
    (∀ᵐ q ∂ends.prod S16.slabNoiseLaw, P50.fieldOf (slabPath K T q) q.2.2.2.2 ∉ N) ↔
      ∀ᵐ p ∂ends, ∀ᵐ w ∂MoT.wiener, brid (2 * T) p.1 p.2 w ∈ Good K T (pathNull N) := by
  have mS : Measurable (slabMap K T) := measurable_slabMap K T
  have h2 := ae_noise ends MoT.wiener V3 V3 S01.lateralLaw (A := slabMap K T ⁻¹' Nᶜ) (mS hN.compl)
  have h3 : (∀ᵐ c ∂ends, ∀ᵐ w ∂MoT.wiener, ∀ᵐ z ∂V3.prod V3, ∀ᵐ y ∂S01.lateralLaw,
      (c, (w, (z.1, (z.2, y)))) ∈ slabMap K T ⁻¹' Nᶜ) ↔
      ∀ᵐ p ∂ends, ∀ᵐ w ∂MoT.wiener, brid (2 * T) p.1 p.2 w ∈ Good K T (pathNull N) :=
    eventually_congr (ae_of_all _ fun p => eventually_congr (ae_of_all _ fun w => slabMap_good K T N p w))
  exact h2.trans h3

section
variable {K : ℝ} {T : ℝ≥0} (hT : 0 < T) {ends : Measure (ℝ × ℝ)} [IsProbabilityMeasure ends]
  (he : S14.SameFieldClass ends (volume.restrict (Iio K ×ˢ Iio K)))
include hT he

omit [IsProbabilityMeasure ends] in
theorem slabField_ae : (fun s : (ℝ × ℝ) × S16.SlabNoise => S16.slabField T K s.1 s.2) =ᵐ[ends.prod S16.slabNoiseLaw]
    fun s => P50.fieldOf (slabPath K T s) s.2.2.2.2 := by
  have h1 : ∀ᵐ xy ∂ends, xy ∈ Iio K ×ˢ Iio K :=
    (ae_congr_class he).2 (ae_restrict_mem (measurableSet_Iio.prod measurableSet_Iio))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae ae_noise_zero] with s hs hw
  unfold S16.slabField P50.fieldOf S03F3.radFld
  congr 2
  funext z
  exact slabRadial_eq hT hs.1 hs.2 hw.1 hw.2.1 hw.2.2 _

theorem prob_slab : IsProbabilityMeasure (S16.slabSampler T K ends) := by
  have hm : AEMeasurable (fun s : (ℝ × ℝ) × S16.SlabNoise => S16.slabField T K s.1 s.2) (ends.prod S16.slabNoiseLaw) :=
    ⟨_, measurable_slabMap K T, slabField_ae hT he⟩
  exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance

/-- **The null sets of the slab sampler.** -/
theorem slab_null {N : Set S01.CylinderField} (hN : MeasurableSet N) :
    S16.slabSampler T K ends N = 0 ↔
      ∀ᵐ p : ℝ × ℝ, p.1 < K → p.2 < K → ∀ᵐ w ∂MoT.wiener, brid (2 * T) p.1 p.2 w ∈ Good K T (pathNull N) := by
  have mS : Measurable (slabMap K T) := measurable_slabMap K T
  have h1 : S16.slabSampler T K ends = (ends.prod S16.slabNoiseLaw).map (slabMap K T) := Measure.map_congr (slabField_ae hT he)
  have h2 := noise_null K T ends hN
  have h3 : (∀ᵐ q ∂ends.prod S16.slabNoiseLaw, slabMap K T q ∉ N) ↔
      ∀ᵐ p ∂ends, ∀ᵐ w ∂MoT.wiener, brid (2 * T) p.1 p.2 w ∈ Good K T (pathNull N) := h2
  rw [h1, ae_not_mem_map mS hN, h3, ae_congr_class he, ae_restrict_iff' (measurableSet_Iio.prod measurableSet_Iio)]
  exact eventually_congr (ae_of_all _ fun p => and_imp)

end

end CriticalFK.P35
