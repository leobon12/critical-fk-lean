import CriticalFK.P1433Sample

/-! P1433: `Keeps` for the field with marks 0, 1, ∞ off 0. The third mark is a sample of the area. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1433
open S01 MoT.S03S2 P54

theorem vol_inv {p : ℂ → Prop} (h : ∀ᵐ v : ℂ, p v) : ∀ᵐ v : ℂ, p v⁻¹ := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : volume ((fun v : ℂ => v⁻¹) '' (N \ {0})) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun v hv => ?_)
      (measure_mono_null sdiff_subset h0)
    have := (differentiableAt_inv (𝕜 := ℂ) (show v ≠ 0 from hv.2)).restrictScalars ℝ
    exact this.differentiableWithinAt
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, Measure.ae_ne volume (0 : ℂ)] with v hv hv0
  by_contra hp
  exact hv ⟨v⁻¹, ⟨hN hp, inv_ne_zero hv0⟩, inv_inv v⟩

/-- For a fixed point z the quotient z / v runs through almost all places. -/
theorem vol_div {p : ℂ → Prop} {z : ℂ} (hz : z ≠ 0) : (∀ᵐ u : ℂ, p u) ↔ ∀ᵐ v : ℂ, p (v⁻¹ * z) := by
  constructor
  · intro h
    exact vol_inv (p := fun v => p (v * z)) (vol_mul hz h)
  · intro h
    have h1 := vol_mul (inv_ne_zero hz) (vol_inv (p := fun v => p (v⁻¹ * z)) h)
    filter_upwards [h1] with u hu
    simpa [hz] using hu

/-- The reading: null sets of field and place, seen from the rescaled cylinder field with a point of its area. -/
theorem keep_iff {S : Set (CylinderField × ℂ)} (hS : MeasurableSet S) :
    (∀ᵐ u : ℂ, ∀ᵐ k ∂markedLaw, (k, u) ∈ S) ↔
      ∀ᵐ v : ℂ, ∀ᵐ x ∂base, ∀ᵐ z ∂normalizedCylinderArea x.1,
        (shift (normalizedSampleField (x.1, z)) x.2, v⁻¹ * z) ∈ S := by
  let Λ := planeSampleLaw.prod (gaussianReal 0 1)
  let f : (ShapeSample × ℂ) × ℝ → CylinderField := fun p => shift (normalizedSampleField p.1) p.2
  have hf : Measurable f := measurable_marked
  have m1 : MeasurableSet {q : ℂ × ((ShapeSample × ℂ) × ℝ) | (f q.2, q.1) ∈ S} :=
    ((hf.comp measurable_snd).prodMk measurable_fst) hS
  have m2 : MeasurableSet {q : ℂ × ((ShapeSample × ℂ) × ℝ) | (f q.2, q.1⁻¹ * q.2.1.2) ∈ S} :=
    ((hf.comp measurable_snd).prodMk ((measurable_inv.comp measurable_fst).mul measurable_snd.fst.snd)) hS
  have a1 : (∀ᵐ u : ℂ, ∀ᵐ k ∂markedLaw, (k, u) ∈ S) ↔ ∀ᵐ u : ℂ, ∀ᵐ r ∂Λ, (f r, u) ∈ S := by
    refine eventually_congr (ae_of_all _ fun u => ?_)
    exact ae_map_iff hf.aemeasurable (measurable_prodMk_right hS)
  have a2 := Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := Λ) (p := fun u r => (f r, u) ∈ S) m1
  have a3 := Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := Λ) (p := fun v r => (f r, v⁻¹ * r.1.2) ∈ S) m2
  have nz : ∀ᵐ r ∂Λ, r.1.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (planeSampleLaw_nonzero P266.limit_law.1 l22)
  have a4 : (∀ᵐ r ∂Λ, ∀ᵐ u : ℂ, (f r, u) ∈ S) ↔ ∀ᵐ r ∂Λ, ∀ᵐ v : ℂ, (f r, v⁻¹ * r.1.2) ∈ S := by
    refine eventually_congr (nz.mono fun r hr => ?_)
    exact vol_div (p := fun u => (f r, u) ∈ S) hr
  rw [a1, a2, a4, ← a3]
  refine eventually_congr (ae_of_all _ fun v => ?_)
  exact sample_iff (C := {r | (f r, v⁻¹ * r.1.2) ∈ S}) (measurable_prodMk_left m2)

theorem keeps_place : Keeps markedLaw (volume : Measure ℂ) fun u => u := by
  intro g hg S hS h0
  let W : Set (CylinderField × ℂ) := {p | (mulField p, p.2) ∉ S}
  have hW : MeasurableSet W := (measurable_mulField.prodMk measurable_snd) hS.compl
  let B : Set CylinderField := {k | ∀ᵐ u ∂unitChaos k, (k, u) ∈ W}
  have hB : MeasurableSet B := Kernel.measurable_kernel_prodMk_left (κ := unitKernel) hW.compl (measurableSet_singleton 0)
  obtain ⟨C, hC⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  have hC' : ∀ z, |g z| ≤ C := hC
  have good : ∀ᵐ x ∂base, GoodShape x.1 := Measure.quasiMeasurePreserving_fst.ae good_shape
  have goodz : ∀ᵐ x ∂base, ∀ᵐ z ∂normalizedCylinderArea x.1, z ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae ((normalizedCylinderArea_good_of P266.limit_law.1 l22).mono fun ω h =>
      measure_eq_zero_iff_ae_notMem.1 (h.2.1 0))
  have mulk : ∀ {v z : ℂ}, v ≠ 0 → z ≠ 0 → ∀ x : ShapeSample × ℝ,
      mulField (rescaled v x, v⁻¹ * z) = shift (normalizedSampleField (x.1, z)) x.2 := by
    intro v z hv hz x
    have hq : v⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero hv) hz
    change mulField (shift (mulField (criticalCylinderField x.1, v)) x.2, _) = shift (mulField (_, z)) _
    rw [mul_shift _ _ hq, mul_mul _ hv hq, mul_inv_cancel_left₀ hv]
  have sec : ∀ k, MeasurableSet {u | (k, u) ∈ W} := fun k => measurable_prodMk_left hW
  have h1 := (keep_iff hS.compl).1 h0
  have h2 : ∀ᵐ v : ℂ, ∀ᵐ x ∂base, rescaled v x ∈ B := by
    filter_upwards [h1, Measure.ae_ne volume (0 : ℂ)] with v hv v0
    filter_upwards [hv, good, goodz] with x hx hgx hz
    obtain ⟨-, r2, -, r4⟩ := good_rescaled hgx v0 x.2
    change ∀ᵐ u ∂unitChaos (rescaled v x), (rescaled v x, u) ∈ W
    refine (unit_ae r2).2 ((r4 (fun u => (rescaled v x, u) ∈ W) (sec _)).2 ?_)
    filter_upwards [hx, hz] with z h3 z0
    change (mulField (rescaled v x, v⁻¹ * z), v⁻¹ * z) ∉ S
    rw [mulk v0 z0]; exact h3
  have h3 := shift_all hB hg.1 hg.2.1 hg.2.2 h2
  have hreg : Measurable fun u : ℂ => addq g u := measurable_reg (Γ := fun u w => g (u * w))
    (hg.1.continuous.measurable.comp (measurable_fst.mul measurable_snd)) fun u => loc_mul hg.1.continuous u
  have hS2 : MeasurableSet {p : CylinderField × ℂ | (p.1 + addq g p.2, p.2) ∉ S} :=
    ((meas_add measurable_fst (hreg.comp measurable_snd)).prodMk measurable_snd) hS.compl
  refine (keep_iff hS2).2 ?_
  filter_upwards [h3, Measure.ae_ne volume (0 : ℂ)] with v hv v0
  filter_upwards [hv, good, goodz] with x hx hgx hz
  obtain ⟨r1, r2, r3, r4⟩ := good_rescaled hgx v0 x.2
  obtain ⟨c1, -, c3⟩ := chaos_add r1 hg.1.continuous hC' r2 r3
  let k' := rescaled v x + regular deletedPlane g
  have h4 : ∀ᵐ u ∂chaosOf (rescaled v x), (k', u) ∈ W := (c3 _).1 ((unit_ae c1).1 hx)
  filter_upwards [(r4 (fun u => (k', u) ∈ W) (sec _)).1 h4, hz] with z h5 z0
  have hq : v⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero v0) z0
  have h6 : (mulField (rescaled v x + regular deletedPlane g, v⁻¹ * z), v⁻¹ * z) ∉ S := h5
  rw [mul_add _ hg.1.continuous hq, mulk v0 z0] at h6
  exact h6

end CriticalFK.P1433
