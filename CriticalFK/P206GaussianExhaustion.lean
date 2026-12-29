import CriticalFK.P206GaussianMean
import Mathlib.Probability.Kernel.CondDistrib

/-! Gaussian exhaustion in a probability window. The conditioning sigma
algebras may be arbitrary; only the target distribution space is standard
Borel. No moment hypothesis on the original field is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal
namespace CriticalFK.P206
open LQGMetric Lib.N21_2

/-- A separate type lets the same sample carry a smaller sigma algebra. -/
def ObservedSpace (Ω : Type) (_ : MeasurableSpace Ω) := Ω

instance {Ω : Type} (G : MeasurableSpace Ω) : MeasurableSpace (ObservedSpace Ω G) := G

def observe {Ω : Type} (G : MeasurableSpace Ω) (x : Ω) : ObservedSpace Ω G := x

theorem measurable_observe {Ω : Type} [mΩ : MeasurableSpace Ω]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) :
    @Measurable Ω (ObservedSpace Ω G) mΩ G (observe G) := by
  intro s hs
  exact hG s hs

/-- Scalar Gaussian conditional laws on decreasing sigma algebras produce
a single distributional mean measurable from the limiting sigma algebra. -/
theorem reverse_gaussian_distribution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {F : Ω → Fld U} (hF : AEMeasurable F P)
    {G : ℕ → MeasurableSpace Ω} (hle : ∀ n, G n ≤ mΩ) (hanti : Antitone G)
    {Z : ℕ → Ω → Fld U} (hZ : ∀ n, AEMeasurable (Z n) P)
    {v : ℕ → Test U → Ω → ℝ} {w : Test U → Ω → ℝ}
    (hv : ∀ n φ, AEMeasurable (v n φ) P)
    (hv0 : ∀ n φ x, 0 ≤ v n φ x)
    (hw : ∀ φ, ∀ᵐ x ∂P, Tendsto (fun n => v n φ x) atTop (𝓝 (w φ x)))
    (hstep : ∀ φ : Test U, ∀ c : ℝ, ∀ n,
      (P[fun x => cis (c * F x φ) | G n]) =ᵐ[P]
        fun x => charGaussian (c * Z n x φ) (c ^ 2 * v n φ x)) :
    ∃ M : Ω → Fld U, Measurable[⨅ n, G n] M ∧
      (∀ φ : Test U, ∀ᵐ x ∂P,
        Tendsto (fun n => Z n x φ) atTop (𝓝 (M x φ))) ∧
      ∀ φ : Test U, (P[fun x => cis (F x φ) | ⨅ n, G n]) =ᵐ[P]
        fun x => charGaussian (M x φ) (w φ x) := by
  let I : MeasurableSpace Ω := ⨅ n, G n
  letI : MeasurableSpace Ω := mΩ
  have hI : I ≤ mΩ := (iInf_le _ 0).trans (hle 0)
  let H := observe I
  have hH : Measurable H := measurable_observe hI
  letI := standardBorelSpace_distOn U
  letI : Nonempty (Fld U) := ⟨0⟩
  let K₀ : Kernel (ObservedSpace Ω I) (Fld U) := condDistrib F H P
  let K : Kernel Ω (Fld U) := K₀.comap H hH
  have hK : ∀ (φ : Test U) (c : ℝ),
      (P[fun x => cis (c * F x φ) | I]) =ᵐ[P]
        fun x => ∫ T, cis (c * T φ) ∂K x := by
    intro φ c
    have hm : StronglyMeasurable (fun T : Fld U => cis (c * T φ)) :=
      ((by unfold cis; fun_prop : Continuous cis).measurable.comp
        ((measurable_distOn_apply φ).const_mul c)).stronglyMeasurable
    have hi : Integrable (fun x => cis (c * F x φ)) P :=
      Integrable.of_bound (hm.measurable.comp_aemeasurable hF).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        unfold cis; rw [Complex.norm_exp_ofReal_mul_I])
    have ht := condExp_ae_eq_integral_condDistrib hH hF hm hi
    change (P[fun x => cis (c * F x φ) | MeasurableSpace.comap id I]) =ᵐ[P]
      fun x => ∫ T, cis (c * T φ) ∂K₀ (H x) at ht
    rw [MeasurableSpace.comap_id] at ht
    exact ht
  have hg : ∀ φ : Test U, ∀ᵐ x ∂P, ∃ a,
      Tendsto (fun n => Z n x φ) atTop (𝓝 a) ∧
      (K x).map (fun T => T φ) = gaussianReal a (w φ x).toNNReal := by
    intro φ
    exact reverse_gaussian_limit hle hanti K (measurable_distOn_apply φ) hF
      (fun n => (measurable_distOn_apply φ).comp_aemeasurable (hZ n))
      (fun n => hv n φ) (fun n x => hv0 n φ x) (hw φ) (hK φ) (hstep φ)
  have hgauss : ∀ φ : Test U, ∀ᵐ x ∂P,
      ∃ a b, (K x).map (fun T => T φ) = gaussianReal a b := by
    intro φ
    filter_upwards [hg φ] with x hx
    obtain ⟨a, -, ha⟩ := hx
    exact ⟨a, (w φ x).toNNReal, ha⟩
  let M : Ω → Fld U := fun x => kernelMean U K₀ (H x)
  have hM : Measurable[I] M :=
    (measurable_kernelMean U K₀).comp (measurable_observe (mΩ := I) le_rfl)
  have he : ∀ x, M x = kernelMean U K x := fun x => rfl
  have hlim : ∀ φ : Test U, ∀ᵐ x ∂P,
      Tendsto (fun n => Z n x φ) atTop (𝓝 (M x φ)) ∧
      (K x).map (fun T => T φ) = gaussianReal (M x φ) (w φ x).toNNReal := by
    intro φ
    filter_upwards [hg φ, gaussian_kernel_mean K hgauss φ] with x hx hm
    obtain ⟨a, ht, ha⟩ := hx
    have hm' : M x φ = a := (congrArg (fun T : Fld U => T φ) (he x)).trans
      (hm a (w φ x).toNNReal ha)
    rw [hm']
    exact ⟨ht, ha⟩
  refine ⟨M, hM, fun φ => (hlim φ).mono fun _ hx => hx.1, fun φ => ?_⟩
  filter_upwards [hK φ 1, hlim φ, hw φ] with x hk hx hwx
  simp only [one_mul] at hk
  rw [hk, ← integral_map (measurable_distOn_apply φ).aemeasurable
    (by unfold cis; fun_prop : Continuous cis).aestronglyMeasurable, hx.2]
  have hw0 : 0 ≤ w φ x := ge_of_tendsto hwx (.of_forall fun n => hv0 n φ x)
  have hc := charFun_gaussianReal (μ := M x φ) (v := (w φ x).toNNReal) 1
  rw [charFun_apply_real] at hc
  simpa [cis, charGaussian, mul_comm Complex.I, max_eq_left hw0] using hc

end CriticalFK.P206
