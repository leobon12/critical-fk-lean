import CriticalFK.P1433Algebra

/-! P1433: the shift of the randomly rescaled cylinder field. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1433
open S01 MoT.S03S2 P54

/-- The randomly rescaled cylinder field with a height. -/
def rescaled (v : ℂ) (x : ShapeSample × ℝ) : CylinderField := shift (mulField (criticalCylinderField x.1, v)) x.2

theorem measurable_rescaled : Measurable fun p : ℂ × (ShapeSample × ℝ) => rescaled p.1 p.2 :=
  measurable_shift2 (measurable_mulField.comp ((measurable_criticalField.comp measurable_snd.fst).prodMk measurable_fst))
    measurable_snd.snd

abbrev base : Measure (ShapeSample × ℝ) := shapeLaw.prod (gaussianReal 0 1)

/-- One rescaling, with a random translation of the cylinder. -/
theorem shift_one {B : Set CylinderField} (hB : MeasurableSet B) {g : ℂ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) g)
    (h2 : HasCompactSupport g) (h3 : tsupport g ⊆ points deletedPlane) {v : ℂ} (hv : v ≠ 0)
    (h : ∀ᵐ s ∂gaussianReal 0 1, ∀ᵐ x ∂base, rescaled (v * (Real.exp (-s) : ℂ)) x ∈ B) :
    ∀ᵐ s ∂gaussianReal 0 1, ∀ᵐ x ∂base, rescaled (v * (Real.exp (-s) : ℂ)) x + regular deletedPlane g ∈ B := by
  let f : ℂ → ℝ := fun w => g (v⁻¹ * w)
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ v⁻¹ (inv_ne_zero hv)
  have f1 : ContDiff ℝ (⊤ : ℕ∞) f := h1.comp (contDiff_const.mul contDiff_id)
  have f2 : HasCompactSupport f := h2.comp_homeomorph e
  have f3 : tsupport f ⊆ points deletedPlane := by
    have e1 : tsupport f = e ⁻¹' tsupport g := tsupport_comp_eq_preimage g e
    intro w hw
    rw [e1] at hw
    have := (P50.mem_deleted _).1 (h3 hw)
    exact (P50.mem_deleted w).2 fun h0 => this (by simp [e, h0])
  have hfg : (fun w => f (v * w)) = g := by funext w; simp [f, hv]
  obtain ⟨U, u1, u2, u3⟩ := dirichlet_of f1 f2 f3
  have hac := P355.max_shift gauss_class gauss_class u1 u2 u3
  let a : ShapeSample → ℝ := fun ω => -Real.log (criticalTotal ω).toReal / 2
  let M : (ShapeSample × ℝ) × ℝ → CylinderField := fun s => translateCylinder s.2 (shift (cylinderShape 0 s.1.1) s.1.2)
  have hM : Measurable M := P35.measurable_sampler
  have key : ∀ s ω c, rescaled (v * (Real.exp (-s) : ℂ)) (ω, c) = mulField (M ((ω, c + a ω), s), v) := by
    intro s ω c
    have hs : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
    change shift (mulField (shift (cylinderShape 0 ω) (a ω), _)) c = mulField (translateCylinder s _, v)
    rw [translate_mul, mul_mul _ hs hv, ← mul_shift _ _ (mul_ne_zero hv hs), shift_shift, add_comm c, mul_comm v]
  let Bv : Set CylinderField := (fun k => mulField (k, v)) ⁻¹' B
  have hBv : MeasurableSet Bv := (measurable_mulField.comp measurable_prodMk_right) hB
  -- the two readings of a null set of the maximum sampler
  have iff1 : ∀ C : Set CylinderField, MeasurableSet C →
      ((∀ᵐ k ∂S16.maximumSampler (gaussianReal 0 1) (gaussianReal 0 1), k ∈ C) ↔
        ∀ᵐ s ∂gaussianReal 0 1, ∀ᵐ x ∂base, M ((x.1, x.2 + a x.1), s) ∈ C) := by
    intro C hC
    have m0 : MeasurableSet {p : (ShapeSample × ℝ) × ℝ | M p ∈ C} := hM hC
    have sw : ∀ s, (∀ᵐ x ∂base, M ((x.1, x.2 + a x.1), s) ∈ C) ↔ ∀ᵐ x ∂base, M (x, s) ∈ C := by
      intro s
      have ma : Measurable a := by
        exact ((Real.measurable_log.comp (P47.measurable_criticalTotal P51.measurable_lateralCritical).ennreal_toReal).neg.div_const 2)
      have m1 : MeasurableSet {x : ShapeSample × ℝ | M (x, s) ∈ C} := measurable_prodMk_right m0
      have m2 : MeasurableSet {x : ShapeSample × ℝ | M ((x.1, x.2 + a x.1), s) ∈ C} :=
        (measurable_fst.prodMk (measurable_snd.add (ma.comp measurable_fst))) m1
      rw [Measure.ae_prod_iff_ae_ae m1, Measure.ae_prod_iff_ae_ae m2]
      refine eventually_congr (ae_of_all _ fun ω => ⟨fun h => ?_, fun h => gauss_translate (a ω) h⟩)
      have := gauss_translate (-a ω) h
      simpa using this
    simp only [sw]
    refine (ae_map_iff hM.aemeasurable hC).trans ((Measure.ae_prod_iff_ae_ae m0).trans ?_)
    exact Measure.ae_ae_comm m0
  have h5 : ∀ᵐ k ∂S16.maximumSampler (gaussianReal 0 1) (gaussianReal 0 1), k ∈ Bv := by
    refine (iff1 Bv hBv).2 ?_
    filter_upwards [h] with s hs
    filter_upwards [hs] with x hx
    rw [show x = (x.1, x.2) from rfl, key] at hx
    exact hx
  have h6 := ae_of_ae_map (P355.measurable_shift f).aemeasurable (hac.ae_le h5)
  have h7 := (iff1 (S16.addCylinder f ⁻¹' Bv) (P355.measurable_shift f hBv)).1 h6
  filter_upwards [h7] with s hs
  filter_upwards [hs] with x hx
  rw [show x = (x.1, x.2) from rfl, key]
  have : mulField (S16.addCylinder f (M ((x.1, x.2 + a x.1), s)), v) ∈ B := hx
  rw [S16.addCylinder, mul_add _ f1.continuous hv, hfg] at this
  exact this

/-- Averages over all rescalings: v and v exp(-s) have the same null sets. -/
theorem dilate_iff {C : Set (ℂ × (ShapeSample × ℝ))} (hC : MeasurableSet C) :
    (∀ᵐ v : ℂ, ∀ᵐ x ∂base, (v, x) ∈ C) ↔
      ∀ᵐ v : ℂ, ∀ᵐ s ∂gaussianReal 0 1, ∀ᵐ x ∂base, (v * (Real.exp (-s) : ℂ), x) ∈ C := by
  have hn : ∀ s : ℝ, (Real.exp (-s) : ℂ) ≠ 0 := fun s => Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  have hβ : SFinite base := inferInstance
  generalize base = β at *
  have h0 : MeasurableSet {v : ℂ | ∀ᵐ x ∂β, (v, x) ∈ C} := measurableSet_ae β hC
  have hf : Measurable fun p : ℂ × ℝ => p.1 * (Real.exp (-p.2) : ℂ) := by fun_prop
  have h1 : MeasurableSet {p : ℂ × ℝ | p.1 * (Real.exp (-p.2) : ℂ) ∈ {v : ℂ | ∀ᵐ x ∂β, (v, x) ∈ C}} := hf h0
  have h2 := Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := gaussianReal 0 1)
    (p := fun v s => v * (Real.exp (-s) : ℂ) ∈ {v : ℂ | ∀ᵐ x ∂β, (v, x) ∈ C}) h1
  constructor
  · intro h
    exact h2.2 (ae_of_all _ fun s => vol_mul (p := fun v => v ∈ {v : ℂ | ∀ᵐ x ∂β, (v, x) ∈ C}) (hn s) h)
  · intro h
    obtain ⟨s, a3⟩ := (h2.1 h).exists
    have := vol_mul (p := fun v => v * (Real.exp (-s) : ℂ) ∈ {v : ℂ | ∀ᵐ x ∂β, (v, x) ∈ C}) (inv_ne_zero (hn s)) a3
    filter_upwards [this] with v hv
    rwa [mul_assoc, inv_mul_cancel₀ (hn s), mul_one] at hv

theorem shift_all {B : Set CylinderField} (hB : MeasurableSet B) {g : ℂ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) g)
    (h2 : HasCompactSupport g) (h3 : tsupport g ⊆ points deletedPlane)
    (h : ∀ᵐ v : ℂ, ∀ᵐ x ∂base, rescaled v x ∈ B) :
    ∀ᵐ v : ℂ, ∀ᵐ x ∂base, rescaled v x + regular deletedPlane g ∈ B := by
  have hBg : MeasurableSet ((fun k : CylinderField => k + regular deletedPlane g) ⁻¹' B) :=
    (Lib.N25_2.measurable_add_fld _) hB
  have m1 : MeasurableSet {p : ℂ × (ShapeSample × ℝ) | rescaled p.1 p.2 ∈ B} := measurable_rescaled hB
  have m2 : MeasurableSet {p : ℂ × (ShapeSample × ℝ) | rescaled p.1 p.2 + regular deletedPlane g ∈ B} :=
    measurable_rescaled hBg
  have a1 := (dilate_iff m1).1 h
  refine (dilate_iff m2).2 ?_
  filter_upwards [a1, Measure.ae_ne volume 0] with v hv h0
  exact shift_one hB h1 h2 h3 h0 hv

end CriticalFK.P1433
