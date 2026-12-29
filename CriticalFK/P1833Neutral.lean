import CriticalFK.P1833Surface
import CriticalFK.P1764Values
import CriticalFK.P1600Family

/-! P1833: readings of the surface with fresh marks. The values in the chart of the sphere are the old ones; the old embedding is drawn
from the tree without looking at one bare map with its new marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704 P1637

/-- e is drawn from f(n) without looking at n; r is drawn, with fresh randomness, from n alone. Then e does not look at r. -/
theorem neutral_fresh {Ω N F E U R : Type} [MeasurableSpace Ω] [MeasurableSpace N] [MeasurableSpace F] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace R] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure U) [IsProbabilityMeasure P]
    {n : Ω → N} (hn : Measurable n) {e : Ω → E} (he : Measurable e) {f : N → F} (hf : Measurable f) (q : Kernel F E) [IsMarkovKernel q]
    (h : μ.map (fun ω => (n ω,e ω)) = (μ.map n) ⊗ₘ q.comap f hf) {r : Ω × U → R} (hr : Measurable r)
    (hb : ∀ B, MeasurableSet B → ∃ β : N → ℝ≥0∞, Measurable β ∧ ∀ ω, P {u | r (ω,u) ∈ B} = β (n ω)) :
    (μ.prod P).map (fun s => ((f (n s.1),r s),e s.1)) =
      ((μ.prod P).map fun s => (f (n s.1),r s)) ⊗ₘ q.comap Prod.fst measurable_fst := by
  have hfr : Measurable fun s : Ω × U => (f (n s.1),r s) := (hf.comp (hn.comp measurable_fst)).prodMk hr
  have hm : Measurable fun s : Ω × U => ((f (n s.1),r s),e s.1) := hfr.prodMk (he.comp measurable_fst)
  have : IsProbabilityMeasure ((μ.prod P).map fun s => ((f (n s.1),r s),e s.1)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map n) := (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).2 inferInstance
  refine Measure.ext_prod₃_iff'.2 fun {A C D} hA hC hD => ?_
  obtain ⟨β,hβ,hβr⟩ := hb C hC
  have hS := (hA.prod hC).prod hD
  let G : N → ℝ≥0∞ := (f ⁻¹' A).indicator β
  have hG : Measurable G := hβ.indicator (hf hA)
  have hq : Measurable fun a : N => q (f a) D := (q.measurable_coe hD).comp hf
  -- the left side
  have e1 : (μ.prod P).map (fun s => ((f (n s.1),r s),e s.1)) ((A ×ˢ C) ×ˢ D) = ∫⁻ ω, G (n ω) * D.indicator 1 (e ω) ∂μ := by
    rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : f (n ω) ∈ A
    · by_cases h2 : e ω ∈ D
      · rw [indicator_of_mem h2, show G (n ω) = β (n ω) from indicator_of_mem (show n ω ∈ f ⁻¹' A from h1) _, Pi.one_apply, mul_one, ← hβr]
        exact congrArg P (Set.ext fun u => ⟨fun a => a.1.2,fun a => ⟨⟨h1,a⟩,h2⟩⟩)
      · rw [indicator_of_notMem h2, mul_zero]
        exact measure_mono_null (t := ∅) (fun u a => h2 a.2) measure_empty
    · rw [show G (n ω) = 0 from indicator_of_notMem (show n ω ∉ f ⁻¹' A from h1) _, zero_mul]
      exact measure_mono_null (t := ∅) (fun u a => h1 a.1.1) measure_empty
  have hH : Measurable fun v : N × E => G v.1 * D.indicator (1 : E → ℝ≥0∞) v.2 :=
    (hG.comp measurable_fst).mul ((measurable_one.indicator hD).comp measurable_snd)
  have e2 : ∫⁻ ω, G (n ω) * D.indicator 1 (e ω) ∂μ = ∫⁻ ω, G (n ω) * q (f (n ω)) D ∂μ := by
    have e3 := lintegral_map (μ := μ) hH (hn.prodMk he)
    refine e3.symm.trans ?_
    rw [h, Measure.lintegral_compProd hH, lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := q.comap f hf) hH) hn]
    refine lintegral_congr fun ω => ?_
    change ∫⁻ b, G (n ω) * D.indicator 1 b ∂(q.comap f hf) (n ω) = _
    rw [lintegral_const_mul _ (measurable_one.indicator hD), lintegral_indicator_one hD, Kernel.comap_apply]
  rw [e1, e2, Measure.compProd_apply_prod (hA.prod hC) hD]
  have hg : Measurable fun v : F × R => q v.1 D := (q.measurable_coe hD).comp measurable_fst
  refine Eq.trans ?_ (setLIntegral_map (hA.prod hC) hg hfr).symm
  have hI : MeasurableSet ((fun s : Ω × U => (f (n s.1),r s)) ⁻¹' A ×ˢ C) := hfr (hA.prod hC)
  have hs : Measurable fun s : Ω × U => q (f (n s.1)) D := hq.comp (hn.comp measurable_fst)
  rw [← lintegral_indicator hI, lintegral_prod _ (hs.indicator hI).aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hCu : MeasurableSet {u | r (ω,u) ∈ C} := (hr.comp measurable_prodMk_left) hC
  by_cases h1 : f (n ω) ∈ A
  · rw [show G (n ω) = β (n ω) from indicator_of_mem (show n ω ∈ f ⁻¹' A from h1) _, ← hβr, mul_comm, ← lintegral_indicator_const hCu]
    refine lintegral_congr fun u => ?_
    by_cases h2 : r (ω,u) ∈ C
    · rw [indicator_of_mem (show u ∈ {u | r (ω,u) ∈ C} from h2)]
      exact (indicator_of_mem (show (ω,u) ∈ (fun s : Ω × U => (f (n s.1),r s)) ⁻¹' A ×ˢ C from ⟨h1,h2⟩)
        fun s : Ω × U => q (f (n s.1)) D).symm
    · rw [indicator_of_notMem (show u ∉ {u | r (ω,u) ∈ C} from h2)]
      exact (indicator_of_notMem (show (ω,u) ∉ (fun s : Ω × U => (f (n s.1),r s)) ⁻¹' A ×ˢ C from fun a => h2 a.2) _).symm
  · rw [show G (n ω) = 0 from indicator_of_notMem (show n ω ∉ f ⁻¹' A from h1) _, zero_mul]
    refine (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u => ?_)).symm
    exact indicator_of_notMem (show (ω,u) ∉ (fun s : Ω × U => (f (n s.1),r s)) ⁻¹' A ×ˢ C from fun a => h1 a.1) _

/-- The mean over the marks reads the map without its marks. -/
def unmarkedMean (g : PalmSample → ℝ≥0∞) (w : UnmarkedSample) : ℝ≥0∞ := meanAt g w.1 (w.2.1.1,(w.2.2,w.2.1.2))

theorem unmarkedMean_measurable {g : PalmSample → ℝ≥0∞} (hg : Measurable g) : Measurable (unmarkedMean g) :=
  P191.measurable_sigma_out _ fun k => (meanAt_measurable hg k).comp
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))

theorem unmarked_mean (g : PalmSample → ℝ≥0∞) (z : PalmSample) : meanMarks g z = unmarkedMean g (forgetMarks z) := rfl

variable {Ω : Type} [MeasurableSpace Ω]

theorem coordinate_unif (p : PrimaryData Ω) (ω : Ω) (j : ℕ)
    (y : ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val) :
    (primaryCoordinate p ω j).symm (P539.unif (p.finite j ω) y) = p.placement ω j y := by
  rw [Homeomorph.symm_apply_eq]
  refine Eq.trans ?_ (P703.primary_spec p ω j _).symm
  exact (P539.unif_eq (p.finite j ω) y).trans (congrArg (ST4.uniformization (ST1.representative (p.finite j ω).2.1.1.1).1
    (p.finite j ω).2.1.1.2) ((p.placement ω j).symm_apply_apply y).symm)

theorem sphere_map (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (z : ST1.Sphere) :
    surfaceMap .sphere x ω j z = (primaryCoordinate x.primary ω j).symm z := by simp [surfaceMap, stageMap, gaugeMap]

section read
variable {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere} {U : CostUnits} (hU : U.Positive)
include hU

theorem fresh_values (j : ℕ) (s : Ω × (Fin 3 → ℝ)) : surfaceValues .sphere (fresh x T) U j s = surfaceValues .sphere x U j s.1 := by
  refine (P1764.values_remark (z := fun j => x.primary.finite j s.1) (m := fun j => newMarks (x.primary.finite j s.1) (points x.primary T j s))
    hU (surfaceMap .sphere (fresh x T) s) j).trans ?_
  refine congrArg (fun f => valuesOf (surfaceStage x s.1) f U j) (funext fun i => ContinuousMap.ext fun z => ?_)
  refine Eq.trans ?_ (sphere_map x s.1 i z).symm
  refine (sphere_map (fresh x T) s i _).trans ?_
  obtain ⟨y,rfl⟩ := (P539.unif (x.primary.finite i s.1)).surjective z
  refine Eq.trans ?_ (coordinate_unif x.primary s.1 i y).symm
  refine Eq.trans ?_ (coordinate_unif (fresh x T).primary s i y)
  exact congrArg (fun y => (primaryCoordinate (fresh x T).primary s i).symm (P539.unif ((fresh x T).primary.finite i s) y))
    ((P539.unif (x.primary.finite i s.1)).symm_apply_apply y)

theorem fresh_profiles (s : Ω × (Fin 3 → ℝ)) : surfaceProfiles .sphere (fresh x T) U s = surfaceProfiles .sphere x U s.1 :=
  P1764.profiles_frames (z := fun j => x.primary.finite j s.1) (m := fun j => newMarks (x.primary.finite j s.1) (points x.primary T j s))
    (K := fun j => x.primary.placement s.1 j) (H := fun j => x.primary.placement s.1 j)
    (fun j y => (sphere_map x s.1 j _).trans (coordinate_unif x.primary s.1 j y))
    (fun j y => (sphere_map (fresh x T) s j _).trans (coordinate_unif (fresh x T).primary s j y)) hU
    fun ε hε => Eventually.of_forall fun j y => by rw [dist_self]; exact hε

theorem values_measurable {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) {y : RawSurfaceData Ω} (j : ℕ) (hr : Measurable (rawStage y j)) :
    Measurable (surfaceValues g y U j) := by
  have h : ∀ a q k, Measurable fun ω => surfaceValues g y U j ω a q k := fun a q k => by
    have h1 := (P1600.measurable_read g hU j a q k).1.comp hr
    have h2 := (P1600.measurable_read g hU j a q k).2.comp hr
    exact h1.prodMk h2
  exact measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun q => measurable_pi_iff.2 fun k => h a q k

omit hU in
theorem raw_measurable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hf : ∀ j, Measurable (y.primary.finite j))
    (hc : HasMeasurableCharts y.primary) (hs : Measurable y.sphere) (hh : Measurable y.height) (j : ℕ) : Measurable (rawStage y j) :=
  (hf j).prodMk (((hc j).1.prodMk (hc j).2).prodMk (hs.prodMk hh))

end read
end CriticalFK.P1833
#print axioms CriticalFK.P1833.neutral_fresh
#print axioms CriticalFK.P1833.fresh_values
#print axioms CriticalFK.P1833.fresh_profiles
#print axioms CriticalFK.P1833.values_measurable
