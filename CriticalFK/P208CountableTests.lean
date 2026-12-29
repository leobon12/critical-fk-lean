import CriticalFK.P208CountRigidity
import CriticalFK.P201Dens

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open Lib.N79_1Field Lib.N79_1Lwc
open LQGMetric InteractingSLE.GFF
open scoped Classical Distributions
namespace CriticalFK.P208

/-- The dense tests can be chosen with every constituent block inside
the window. Thus the same countable index also names their ambient tests. -/
theorem exists_tst_inside {D : Window} (φ : Test D) :
    ∃ c : ℕ → Comb,
      (∀ n (i : (c n).1), (block i.1.1 : Set ℂ) ⊆ points D) ∧
      ∀ T : Fld D, Tendsto (fun n => T (tst (c n) D)) atTop (𝓝 (T φ)) := by
  obtain ⟨l, hl, hlD⟩ := exists_block D.isOpen φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ : 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hl h)⟩
  have hψ : TestFunction.ofSupportedIn hlD ψ = φ := by ext; rfl
  have : FirstCountableTopology 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
    (ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ (block l)).firstCountableTopology
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_seq l) ψ)
  choose k hk using hu
  refine ⟨fun n => ⟨{(l, k n)}, fun _ => 1⟩, ?_, fun T => ?_⟩
  · intro n i
    have hi : (i : Index) = (l, k n) := Finset.mem_singleton.1 i.2
    simpa only [hi, points] using hlD
  · have hc : Continuous fun χ : 𝓓^{⊤}_{block l}(ℂ, ℝ) =>
        T (TestFunction.ofSupportedIn hlD χ) :=
      (map_continuous T).comp (TestFunction.ofSupportedInCLM ℝ hlD).continuous
    have h1 := (hc.tendsto ψ).comp hlim
    rw [hψ] at h1
    refine h1.congr fun n => ?_
    show T (TestFunction.ofSupportedIn hlD (u n)) = _
    congr 1
    rw [← hk n]
    unfold tst
    rw [Finset.univ_unique, Finset.sum_singleton]
    have e : ((default : ({(l, k n)} : Finset Index)) : Index) = (l, k n) :=
      Finset.mem_singleton.1 (default : ({(l, k n)} : Finset Index)).2
    have key : ∀ i : Index, i = (l, k n) →
        (if h : (block i.1 : Set ℂ) ⊆ D then
          ((1 : ℚ) : ℝ) • TestFunction.ofSupportedIn h (seq i.1 i.2) else 0) =
          TestFunction.ofSupportedIn hlD (seq l (k n)) := by
      rintro _ rfl
      rw [dite_eq_left hlD, Rat.cast_one, one_smul]
    exact (key _ e).symm

/-- A fitting combination is exactly the inclusion of its smaller-window
test, including on all distributional junk values. -/
theorem testIncl_tst_inside {D U : Window} (hDU : D ≤ U) (c : Comb)
    (hc : ∀ i : c.1, (block i.1.1 : Set ℂ) ⊆ points D) :
    testIncl D U (tst c D) = tst c U := by
  ext z
  rw [coe_testIncl hDU]
  unfold tst
  simp only [FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hiD : (block i.1.1 : Set ℂ) ⊆ (D : Set ℂ) := hc i
  have hiU : (block i.1.1 : Set ℂ) ⊆ (U : Set ℂ) := (hc i).trans hDU
  rw [dite_eq_left hiD, dite_eq_left hiU]
  rfl

/-- Pointwise convergence against every distribution passes through a
finite measure's characteristic integrals. -/
theorem field_character_tendsto {D : Window} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Fld D} (hf : Measurable f)
    {ψ : ℕ → Test D} {φ : Test D}
    (hlim : ∀ T : Fld D, Tendsto (fun n => T (ψ n)) atTop (𝓝 (T φ))) :
    Tendsto (fun n => ∫ x, cis (f x (ψ n)) ∂μ) atTop
      (𝓝 (∫ x, cis (f x φ) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (P201.cis_meas.comp ((measurable_distOn_apply _).comp hf)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun x => (P201.norm_cis _).le
  · exact ae_of_all _ fun x => (P201.cis_cont.tendsto _).comp (hlim (f x))

/-- Only countably many fitting tests are needed to identify a joint
field law. This permits a common conull set before the domain is selected. -/
theorem field_mark_product_of_countable_char {D : Window}
    {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (Fld D × Z)} [IsFiniteMeasure μ]
    {κ : Measure (Fld D)} [IsFiniteMeasure κ]
    (hchar : ∀ (c : Comb), (∀ i : c.1, (block i.1.1 : Set ℂ) ⊆ points D) →
      ∀ (S : Set Z), MeasurableSet S →
        (∫ x in Prod.snd ⁻¹' S, cis (x.1 (tst c D)) ∂μ) =
          (∫ T, cis (T (tst c D)) ∂κ) * (μ (Prod.snd ⁻¹' S)).toReal) :
    μ = κ.prod μ.snd := by
  apply field_mark_product_of_char
  intro φ S hS
  obtain ⟨c, hc, hlim⟩ := exists_tst_inside φ
  have hl := field_character_tendsto (μ.restrict (Prod.snd ⁻¹' S)) measurable_fst hlim
  have hr := (field_character_tendsto κ measurable_id hlim).mul_const
    ((μ (Prod.snd ⁻¹' S)).toReal : ℂ)
  exact tendsto_nhds_unique hl (hr.congr fun n => (hchar (c n) (hc n) S hS).symm)

end CriticalFK.P208
