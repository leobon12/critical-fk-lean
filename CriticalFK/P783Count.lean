import CriticalFK.P783Exchange
import CriticalFK.P783Loops
import CriticalFK.P783Sides
import CriticalFK.P623Plan

/-! P783: the loops which separate two marks, for a fixed state. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P783
open ST3 (LoopCollection Loop loopInterior mapCollection)
open S08

abbrev cle : Measure LoopCollection := (ST3.cle4Law : Measure LoopCollection)

theorem measurable_weight {X : Type*} [MeasurableSpace X] {G : X → Bool → ℝ≥0∞} {ℓ : X → Loop}
    {a c : X → ST3.Sphere} (hG : ∀ b, Measurable (fun x => G x b)) (hℓ : Measurable ℓ)
    (ha : Measurable a) (hc : Measurable c) :
    Measurable (fun x => sepWeight (G x) (ℓ x) (a x) (c x)) := by
  have hm {z : X → ST3.Sphere} (hz : Measurable z) (b : Bool) :
      MeasurableSet {x : X | z x ∈ sideDomain (ℓ x) b} := by
    have h : Measurable (fun x : X => ((ℓ x, b), z x)) := (hℓ.prodMk measurable_const).prodMk hz
    exact h P170.measurableSet_side
  exact (Measurable.ite ((hm ha false).inter (hm hc true)) (hG false) measurable_const).add
    (Measurable.ite ((hm ha true).inter (hm hc false)) (hG true) measurable_const)

theorem measurable_sep {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : ((ST2.State × Marks) × LoopCollection) × Loop =>
      sepWeight (fun b => f (x.1.1.1, x.1.2, x.2, b)) x.2 (x.1.1.2 0) (x.1.1.2 2)) :=
  measurable_weight (G := fun (x : ((ST2.State × Marks) × LoopCollection) × Loop) b =>
      f (x.1.1.1, x.1.2, x.2, b))
    (fun _ => hf.comp (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_snd.prodMk measurable_const)))) measurable_snd
    ((measurable_pi_apply 0).comp measurable_fst.fst.snd)
    ((measurable_pi_apply 2).comp measurable_fst.fst.snd)

theorem measurable_slice {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) (s : ST2.State)
    (y z : ST3.Sphere) : Measurable (fun x : LoopCollection × Loop =>
      sepWeight (fun b => f (s, x.1, x.2, b)) x.2 y z) :=
  measurable_weight (G := fun (x : LoopCollection × Loop) b => f (s, x.1, x.2, b))
    (fun _ => hf.comp (measurable_const.prodMk (measurable_fst.prodMk
      (measurable_snd.prodMk measurable_const)))) measurable_snd measurable_const measurable_const

theorem measurable_state_slice {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) (s : ST2.State) :
    Measurable (fun x : (Marks × LoopCollection) × Loop =>
      sepWeight (fun b => f (s, x.1.2, x.2, b)) x.2 (x.1.1 0) (x.1.1 2)) :=
  measurable_weight (G := fun (x : (Marks × LoopCollection) × Loop) b => f (s, x.1.2, x.2, b))
    (fun _ => hf.comp (measurable_const.prodMk (measurable_fst.snd.prodMk
      (measurable_snd.prodMk measurable_const)))) measurable_snd
    ((measurable_pi_apply 0).comp measurable_fst.fst) ((measurable_pi_apply 2).comp measurable_fst.fst)

/-- The count of the loops which separate the first and the third mark. -/
def sepCount (f : DecoratedPalmPoint → ℝ≥0∞) (x : ST2.State × Marks) : ℝ≥0∞ :=
  ∫⁻ Γ, ∫⁻ L, sepWeight (fun b => f (x.1, Γ, L, b)) L (x.2 0) (x.2 2) ∂loopCounting Γ ∂cle

theorem measurable_sepCount {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    Measurable (sepCount f) := by
  have h1 : Measurable (fun x : (ST2.State × Marks) × LoopCollection =>
      ∫⁻ L, sepWeight (fun b => f (x.1.1, x.2, L, b)) L (x.1.2 0) (x.1.2 2) ∂loopCounting x.2) :=
    (measurable_sep hf).lintegral_kernel_prod_right'
      (κ := P170.countingKernel.comap Prod.snd measurable_snd)
  exact h1.lintegral_prod_right'

/-- For fixed marks: the refreshed count is the separating count of the new state. -/
theorem moved_integral (hW : S43.WholePlane) (hN : S49.LoopNames) (hM : S43.WholePlaneMobius)
    {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) (s : ST2.State) {p : Marks}
    (hp : ST2.DistinctMarks p) :
    ∫⁻ Γ, ∫⁻ L, (if OnePoint.some (0 : ℂ) ∈ loopInterior L then
      f (P623.movedPalm (s, Γ, L, false) p) else 0) ∂loopCounting Γ ∂cle =
      sepCount f (ST2.resampledState s p, oldMarks p) := by
  set g : ST3.Sphere ≃ₜ ST3.Sphere := (ST2.normalizingMap p).symm with hg
  have hinv : cle.map (mapCollection g) = cle :=
    cle_invariant hN hM (P48.isMobius_symm _ (ST2.normalizingMap_spec hp).1)
  let H : LoopCollection × Loop → ℝ≥0∞ := fun x =>
    sepWeight (fun b => f (ST2.resampledState s p, x.1, x.2, b)) x.2
      (oldMarks p 0) (oldMarks p 2)
  have hH : Measurable H := measurable_slice hf (ST2.resampledState s p) _ _
  refine Eq.trans ?_ (count_map hinv hH)
  refine lintegral_congr_ae ?_
  filter_upwards [cle_simple hW hN, cle_avoids hW hN hM OnePoint.infty,
    cle_avoids hW hN hM (g.symm OnePoint.infty)] with Γ h1 h2 h3
  refine lintegral_congr_ae ?_
  filter_upwards [ae_counting (Q := fun L => L.IsSimple) h1.1,
    ae_counting (Q := fun L => OnePoint.infty ∉ L.trace) h2,
    ae_counting (Q := fun L => g.symm OnePoint.infty ∉ L.trace) h3] with L k1 k2 k3
  exact moved_count k1 k2 g k3
    (fun b => f (ST2.resampledState s p, mapCollection g Γ, L.map g, b)) (OnePoint.some 0)

/-- Two of the three marks are independent area samples. -/
theorem marks_pair (μ : Measure ST2.Sphere) [IsProbabilityMeasure μ] {A B : Set ST2.Sphere}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (c : ℝ≥0∞) :
    ∫⁻ q, (if q 0 ∈ A ∧ q 2 ∈ B then c else 0) ∂ST2.threeAreaMarks μ = μ A * μ B * c := by
  have hS : MeasurableSet {q : Marks | q 0 ∈ A ∧ q 2 ∈ B} :=
    (measurable_pi_apply 0 hA).inter (measurable_pi_apply 2 hB)
  have h1 : ∫⁻ q, (if q 0 ∈ A ∧ q 2 ∈ B then c else 0) ∂ST2.threeAreaMarks μ =
      c * ST2.threeAreaMarks μ {q : Marks | q 0 ∈ A ∧ q 2 ∈ B} := by
    rw [← lintegral_indicator_const hS]
    refine lintegral_congr fun q => ?_
    by_cases h : q 0 ∈ A ∧ q 2 ∈ B <;> simp [indicator, h]
  have h2 : (fun p : ST2.Sphere × (ST2.Sphere × ST2.Sphere) => ![p.1, p.2.1, p.2.2]) ⁻¹'
      {q : Marks | q 0 ∈ A ∧ q 2 ∈ B} = A ×ˢ (univ ×ˢ B) := by
    ext p
    simp
  rw [h1, ST2.threeAreaMarks, Measure.map_apply P11.measurable_triple hS, h2,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_comm]

/-- For a fixed state: fresh marks separated by a loop give the weight and the fair side. -/
theorem sep_integral (hW : S43.WholePlane) (hN : S49.LoopNames) (hM : S43.WholePlaneMobius)
    {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) (s : ST2.State) :
    ∫⁻ q, sepCount f (s, q) ∂marksK s = ∫⁻ Γ, ∫⁻ L, ∫⁻ b,
      separationWeight (sideArea (s, L, b)) * f (s, Γ, L, b) ∂fairSide ∂loopCounting Γ ∂cle := by
  have hF := measurable_state_slice hf s
  refine (count_swap (marksK s) cle hF).symm.trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [cle_simple hW hN, cle_avoids hW hN hM OnePoint.infty,
    cle_no_area hW hN hM (s.2 : Measure ST2.Sphere)] with Γ h1 h2 h3
  refine lintegral_congr_ae ?_
  filter_upwards [ae_counting (Q := fun L => L.IsSimple) h1.1,
    ae_counting (Q := fun L => OnePoint.infty ∉ L.trace) h2, h3] with L k1 k2 k3
  have hms (b : Bool) : MeasurableSet (sideDomain L b) :=
    (P495.sideDomain_open k1 k2 b).measurableSet
  have hmi (b c : Bool) (a : ℝ≥0∞) : Measurable (fun q : Marks =>
      if q 0 ∈ sideDomain L b ∧ q 2 ∈ sideDomain L c then a else 0) :=
    Measurable.ite ((measurable_pi_apply 0 (hms b)).inter (measurable_pi_apply 2 (hms c)))
      measurable_const measurable_const
  rw [P170.fairSide_lintegral]
  refine Eq.trans ?_ (weight_eq (side_areas k1 k2 (s.2 : Measure ST2.Sphere) k3)
    (fun b => f (s, Γ, L, b)))
  change ∫⁻ q : Marks, sepWeight (fun b => f (s, Γ, L, b)) L (q 0) (q 2)
    ∂ST2.threeAreaMarks (s.2 : Measure ST2.Sphere) = _
  unfold sepWeight
  rw [lintegral_add_left (hmi false true _), marks_pair _ (hms _) (hms _),
    marks_pair _ (hms _) (hms _)]

#print axioms moved_integral
#print axioms sep_integral
end CriticalFK.P783
