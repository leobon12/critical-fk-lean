import CriticalFK.P1079Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Finite-kernel transport and exhaustion, independent of the field theory. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1079

def cap (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else 0

theorem measurable_cap : Measurable cap :=
  measurable_id.ite (measurableSet_le measurable_norm measurable_const) measurable_const

theorem norm_cap (z : ℂ) : ‖cap z‖ ≤ 1 := by
  by_cases hz : ‖z‖ ≤ 1 <;> simp [cap, hz]

theorem cap_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : cap z = z := if_pos hz

theorem finite_transport {X Y Z : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {M : Measure X} [IsFiniteMeasure M] {a : X → Y} {b : X → Z}
    (ha : Measurable a) (hb : Measurable b)
    (K : Kernel Y Z) [IsMarkovKernel K]
    (hj : (M.map a).compProd K = M.map (fun x => (a x, b x)))
    {D : Set (Y × Z)} (hD : MeasurableSet D)
    {f g : Y × Z → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ y, ‖f y‖ ≤ 1) (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (he : ∀ᵐ y ∂M.map a,
      (∫ z in {z | (y, z) ∈ D}, f (y, z) ∂K y) =
        ∫ z in {z | (y, z) ∈ D}, g (y, z) ∂K y) :
    (∫ x in (fun x => (a x, b x)) ⁻¹' D, f (a x, b x) ∂M) =
      ∫ x in (fun x => (a x, b x)) ⁻¹' D, g (a x, b x) ∂M := by
  have hm := ha.prodMk hb
  rw [← setIntegral_map hD hf.aestronglyMeasurable hm.aemeasurable,
    ← setIntegral_map hD hg.aestronglyMeasurable hm.aemeasurable, ← hj]
  rw [← integral_indicator hD, ← integral_indicator hD]
  have hi (u : Y × Z → ℂ) (hu : Measurable u) (hu1 : ∀ y, ‖u y‖ ≤ 1) :
      Integrable (D.indicator u) ((M.map a).compProd K) := by
    apply Integrable.of_bound (hu.indicator hD).aestronglyMeasurable 1
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ D <;> simp [hy, hu1 y]
  rw [Measure.integral_compProd (hi f hf hf1),
    Measure.integral_compProd (hi g hg hg1)]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  have hs : MeasurableSet {z | (y, z) ∈ D} := hD.preimage measurable_prodMk_left
  rw [← integral_indicator hs, ← integral_indicator hs] at hy
  have hind (u : Y × Z → ℂ) (z : Z) :
      {z | (y, z) ∈ D}.indicator (fun z => u (y, z)) z = D.indicator u (y, z) := by
    by_cases hz : (y, z) ∈ D <;> simp [hz]
  simpa only [hind] using hy

theorem integral_eq_of_wall_windows {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] {M : Measure X} {a : X → Y} (ha : Measurable a)
    [SigmaFinite (M.map a)] {E : Set X} (hE : MeasurableSet E)
    {f g : X → ℂ} (hf : IntegrableOn f E M) (hg : IntegrableOn g E M)
    (he : ∀ B : Set Y, MeasurableSet B → M (a ⁻¹' B) < ∞ →
      (∫ x in E, f x ∂M.restrict (a ⁻¹' B)) =
        ∫ x in E, g x ∂M.restrict (a ⁻¹' B)) :
    (∫ x in E, f x ∂M) = ∫ x in E, g x ∂M := by
  let A : ℕ → Set X := fun n => E ∩ a ⁻¹' spanningSets (M.map a) n
  have hm : ∀ n, MeasurableSet (A n) :=
    fun n => hE.inter (ha (measurableSet_spanningSets _ n))
  have hmono : Monotone A := fun i j hij =>
    inter_subset_inter_right E (preimage_mono (spanningSets_mono hij))
  have hu : ⋃ n, A n = E := by
    simp only [A, ← inter_iUnion, ← preimage_iUnion, iUnion_spanningSets,
      preimage_univ, inter_univ]
  have hlocal : ∀ n, (∫ x in A n, f x ∂M) = ∫ x in A n, g x ∂M := by
    intro n
    have hfin : M (a ⁻¹' spanningSets (M.map a) n) < ∞ := by
      rw [← Measure.map_apply ha (measurableSet_spanningSets _ n)]
      exact measure_spanningSets_lt_top _ n
    simpa only [Measure.restrict_restrict hE] using
      he _ (measurableSet_spanningSets _ n) hfin
  have hfl := tendsto_setIntegral_of_monotone hm hmono (show IntegrableOn f (⋃ n, A n) M by
    simpa only [hu] using hf)
  have hgl := tendsto_setIntegral_of_monotone hm hmono (show IntegrableOn g (⋃ n, A n) M by
    simpa only [hu] using hg)
  rw [hu] at hfl hgl
  exact tendsto_nhds_unique hfl (hgl.congr fun n => (hlocal n).symm)

theorem ae_of_wall_windows {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {M : Measure X} {a : X → Y} (ha : Measurable a) [SigmaFinite (M.map a)]
    {P : X → Prop} (h : ∀ B : Set Y, MeasurableSet B → M (a ⁻¹' B) < ∞ →
      ∀ᵐ x ∂M.restrict (a ⁻¹' B), P x) : ∀ᵐ x ∂M, P x := by
  have hu : ⋃ n, a ⁻¹' spanningSets (M.map a) n = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  rw [← Measure.restrict_univ (μ := M), ← hu]
  apply (ae_restrict_iUnion_iff _ _).2
  intro n
  apply h _ (measurableSet_spanningSets _ n)
  rw [← Measure.map_apply ha (measurableSet_spanningSets _ n)]
  exact measure_spanningSets_lt_top _ n

end CriticalFK.P1079
