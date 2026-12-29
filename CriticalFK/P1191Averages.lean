import CriticalFK.P564Along

/-! P1191: separate the uniform tapes from the critical disk fillings. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1191
open I01 P564

def fillingLaw : Option ℕ → Measure S08.Filling
  | none => Measure.dirac ⟨0,S03.pointDisk⟩
  | some n => (S03.criticalDisk n).map (Sigma.mk n)

theorem fillingLaw_probability (o : Option ℕ) : IsProbabilityMeasure (fillingLaw o) := by
  cases o with
  | none => unfold fillingLaw; infer_instance
  | some n =>
    have := criticalDisk_probability n
    exact ⟨by rw [fillingLaw, Measure.map_apply (measurable_of_countable _) .univ,
      preimage_univ]; exact measure_univ⟩

def fillingsLaw (I : Finset ℕ) (o : ℕ → Option ℕ) : Measure (I → S08.Filling) :=
  Measure.pi fun i => fillingLaw (o i)

def entryTapesLaw (I : Finset ℕ) : Measure (I → Seeds) := Measure.pi fun _ => seedsLaw

theorem fillingsLaw_probability (I : Finset ℕ) (o : ℕ → Option ℕ) :
    IsProbabilityMeasure (fillingsLaw I o) := by
  have := fun i : I => fillingLaw_probability (o i)
  unfold fillingsLaw
  infer_instance

theorem entryTapesLaw_probability (I : Finset ℕ) : IsProbabilityMeasure (entryTapesLaw I) := by
  have := seedsLaw_probability
  unfold entryTapesLaw
  infer_instance

theorem freshDisk_eq (o : Option ℕ) : freshDisk o = (fillingLaw o).prod seedsLaw := by
  cases o <;> rfl

/-- The fresh entry law separates into independent fillings and uniform tapes, also for I = ∅. -/
theorem freshDisks_integral (I : Finset ℕ) (o : ℕ → Option ℕ)
    (f : (I → S08.Filling × Seeds) → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ v, |f v| ≤ B) :
    ∫ v, f v ∂freshDisks I o =
      ∫ d, ∫ u, f (fun i => (d i,u i)) ∂entryTapesLaw I ∂fillingsLaw I o := by
  have := seedsLaw_probability
  have := fun i : I => fillingLaw_probability (o i)
  have := fillingsLaw_probability I o
  have := entryTapesLaw_probability I
  let e := MeasurableEquiv.arrowProdEquivProdArrow S08.Filling Seeds I
  have he := (measurePreserving_arrowProdEquivProdArrow S08.Filling Seeds I
    (fun i => fillingLaw (o i)) (fun _ => seedsLaw)).symm e
  have hi : Integrable (fun z : (I → S08.Filling) × (I → Seeds) =>
      f (fun i => (z.1 i,z.2 i)))
      ((fillingsLaw I o).prod (entryTapesLaw I)) := by
    exact .of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B
      (.of_forall fun z => hB _)
  calc
    _ = ∫ z, f (e.symm z) ∂((fillingsLaw I o).prod (entryTapesLaw I)) := by
      simpa only [freshDisks, freshDisk_eq, fillingsLaw, entryTapesLaw] using
        (he.integral_comp' f).symm
    _ = _ := integral_prod _ hi

/-- Average every tape, keeping the header and the nuisance fillings fixed. -/
def tapeMean (c : FiniteChartCode) (I : Finset ℕ)
    (Φ : (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ)
    (e : Header × (I → S08.Filling)) : ℝ :=
  ∫ w, ∫ u, Φ (w,e.1,fun i => (e.2 i,u i)) ∂entryTapesLaw I ∂blockTapesLaw c

theorem tapeMean_measurable (c : FiniteChartCode) (I : Finset ℕ)
    {Φ : (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ}
    (hΦ : Measurable Φ) : Measurable (tapeMean c I Φ) := by
  have := entryTapesLaw_probability I
  have := blockTapesLaw_probability c
  have hm : Measurable fun z : ((Header × (I → S08.Filling)) ×
      (Fin c.blocks → BlockSeeds)) × (I → Seeds) =>
      Φ (z.1.2,z.1.1.1,fun i => (z.1.1.2 i,z.2 i)) := hΦ.comp (by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable

theorem tapeMean_bound (c : FiniteChartCode) (I : Finset ℕ)
    {Φ : (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ}
    {B : ℝ} (hB : ∀ v, |Φ v| ≤ B) (e : Header × (I → S08.Filling)) :
    |tapeMean c I Φ e| ≤ B := by
  have := entryTapesLaw_probability I
  have := blockTapesLaw_probability c
  have hu : ∀ w, |∫ u, Φ (w,e.1,fun i => (e.2 i,u i)) ∂entryTapesLaw I| ≤ B := by
    intro w
    simpa using norm_integral_le_of_norm_le_const (μ := entryTapesLaw I)
      (f := fun u => Φ (w,e.1,fun i => (e.2 i,u i)))
      (C := B) (.of_forall fun u => hB _)
  simpa [tapeMean] using norm_integral_le_of_norm_le_const (μ := blockTapesLaw c)
    (f := fun w => ∫ u, Φ (w,e.1,fun i => (e.2 i,u i)) ∂entryTapesLaw I)
    (C := B) (.of_forall hu)

/-- Resampling the fillings after averaging the tapes gives exactly P564's fresh law. -/
theorem tapeMean_fillings (c : FiniteChartCode) (I : Finset ℕ)
    {Φ : (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ}
    (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ v, |Φ v| ≤ B) (h : Header) :
    ∫ d, tapeMean c I Φ (h,d) ∂fillingsLaw I h.2 =
      ∫ w, ∫ v, Φ (w,h,v) ∂freshDisks I h.2 ∂blockTapesLaw c := by
  have := entryTapesLaw_probability I
  have := blockTapesLaw_probability c
  have := fillingsLaw_probability I h.2
  have hm : Measurable fun z : ((I → S08.Filling) × (Fin c.blocks → BlockSeeds)) ×
      (I → Seeds) => Φ (z.1.2,h,fun i => (z.1.1 i,z.2 i)) := hΦ.comp (by fun_prop)
  have hb : ∀ z : (I → S08.Filling) × (Fin c.blocks → BlockSeeds),
      |∫ u, Φ (z.2,h,fun i => (z.1 i,u i)) ∂entryTapesLaw I| ≤ B := by
    intro z
    simpa using norm_integral_le_of_norm_le_const (μ := entryTapesLaw I)
      (f := fun u => Φ (z.2,h,fun i => (z.1 i,u i)))
      (C := B) (.of_forall fun u => hB _)
  have hi : Integrable (fun z : (I → S08.Filling) × (Fin c.blocks → BlockSeeds) =>
      ∫ u, Φ (z.2,h,fun i => (z.1 i,u i)) ∂entryTapesLaw I)
      ((fillingsLaw I h.2).prod (blockTapesLaw c)) :=
    .of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B (.of_forall hb)
  unfold tapeMean
  rw [integral_integral_swap hi]
  exact integral_congr_ae (.of_forall fun w =>
    (freshDisks_integral I h.2 (fun v => Φ (w,h,v)) (hΦ.comp (by fun_prop))
      (fun v => hB _)).symm)

#print axioms freshDisks_integral
#print axioms tapeMean_fillings
end CriticalFK.P1191
