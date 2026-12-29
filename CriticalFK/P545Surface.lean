import CriticalFK.P545Products
import CriticalFK.P545Defs
import CriticalFK.P545Walls
import CriticalFK.P701Transfer
import CriticalFK.P701FieldsLaw
import CriticalFK.P701Measure
import CriticalFK.P544Constant

/-! P545: on the surface, equal kernels of full inputs over a coupling of fields give equal kernels of the fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

section
variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ}

namespace Carrier

/-- Law of the two fields of the surface. -/
def nu (c : Carrier x ξ i) : Measure Fields := c.law.map c.fields

/-- The kernel of the tests in K given the two fields. -/
def ker (c : Carrier x ξ i) [IsFiniteMeasure c.law] (K : Set ℂ) : Kernel Fields (ℕ → ℝ≥0∞ × ℝ≥0∞) :=
  condDistrib (fun s => readK K (passOf (c.profiles s))) c.fields c.law

instance (c : Carrier x ξ i) [IsFiniteMeasure c.law] (K : Set ℂ) : IsMarkovKernel (c.ker K) := by
  unfold ker; infer_instance

theorem nu_eq (c : Carrier x ξ i) (hi : FieldInputMeasurable) :
    c.nu = (fieldInputLaw .marks c.surface).map (inputFields .marks) :=
  (AEMeasurable.map_map_of_aemeasurable
    (P589.inputFields_measurable P589.gaugeTarget_measurable _).aemeasurable (c.input_aem hi)).symm

/-- The kernel given the full input, as in `profileExperiment`, is the kernel given its fields. -/
theorem ker_full (c : Carrier x ξ i) (h : P8_7_actual) (hi : FieldInputMeasurable) [IsFiniteMeasure c.law]
    {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    ∀ᵐ v ∂fieldInputLaw .marks c.surface, c.ker K (inputFields .marks v) =
      ((profileExperiment .marks c.surface c.units K U).fullKernel 0 v).map fun w j => (w j).1 := by
  have hfs : IsFiniteMeasure (surfaceLaw .marks c.surface) := ‹IsFiniteMeasure c.law›
  have hX := c.input_aem hi
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have hZ : Measurable fun s => restrictProfiles K (c.profiles s) :=
    (P704.restrictProfiles_measurable K).comp c.profiles_measurable
  have hg : Measurable fun w : LocalProfiles => fun j => (w j).1 := by fun_prop
  have h0 : Measurable fun z : FieldInput × (ℕ → LocalProfiles) => (z.1,z.2 0) := by fun_prop
  have hfin : IsFiniteMeasure (profileExperiment .marks c.surface c.units K U).joint := by
    unfold profileExperiment; infer_instance
  have e : (profileExperiment .marks c.surface c.units K U).fullKernel 0 =
      condDistrib (fun s => restrictProfiles K (c.profiles s) 0) c.input c.law := by
    rw [S14.ProfileExperiment.fullKernel_of_finite]
    exact P701.condDistrib_eq (AEMeasurable.map_map_of_aemeasurable h0.aemeasurable (hX.prodMk hZ.aemeasurable))
  have h1 := condDistrib_comp hX ((measurable_pi_apply 0).comp hZ).aemeasurable hg
  have h2 := c.free h hi hK costOf_measurable
  have hm : MeasurableSet {v : FieldInput | condDistrib (fun s => costOf (restrictProfiles K (c.profiles s))) c.input
      c.law v = c.ker K (inputFields .marks v)} :=
    P705.measurableSet_kernel_eq (Kernel.measurable _) ((c.ker K).measurable.comp hF)
  have h3 : ∀ᵐ v ∂c.law.map c.input, condDistrib (fun s => costOf (restrictProfiles K (c.profiles s))) c.input
      c.law v = c.ker K (inputFields .marks v) := (ae_map_iff hX hm).2 h2
  change ∀ᵐ v ∂c.law.map c.input, _
  filter_upwards [h1, h3] with v a b
  rw [← b, e, ← Kernel.map_apply _ hg]
  exact a

/-- Equal kernels over a coupling of inputs. -/
theorem ker_coupling (c : Carrier x ξ i) (h : P8_7_actual) (hi : FieldInputMeasurable) [IsFiniteMeasure c.law]
    {K : Set ℂ} (hK : IsCompact K) (U : Window) {P : Measure (Fields × Fields)} {Q : Measure (FieldInput × FieldInput)}
    (hQ : Q.map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P)
    (h1 : Q.map Prod.fst ≪ fieldInputLaw .marks c.surface) (h2 : Q.map Prod.snd ≪ fieldInputLaw .marks c.surface)
    (he : ∀ᵐ q ∂Q, ∀ a, (profileExperiment .marks c.surface c.units K U).fullKernel a q.1 =
      (profileExperiment .marks c.surface c.units K U).fullKernel a q.2) :
    ∀ᵐ p ∂P, c.ker K p.1 = c.ker K p.2 := by
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have hk := c.ker_full h hi hK U
  rw [← hQ]
  refine (ae_map_iff ((hF.comp measurable_fst).prodMk (hF.comp measurable_snd)).aemeasurable
    (P701.kernel_eq_measurable (c.ker K) (c.ker K))).2 ?_
  filter_upwards [he, ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le hk),
    ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le hk)] with q a b d
  exact b.trans ((congrArg (fun m => Measure.map (fun (w : LocalProfiles) j => (w j).1) m) (a 0)).trans d.symm)

/-- The class of the fields: real field and auxiliary field are independent. -/
theorem nu_class (c : Carrier x ξ i) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (hB : P705.BothColours) :
    P701.Equiv' c.nu (P701.freeRealLaw.prod S10.auxiliaryLaw) := by
  rw [c.nu_eq (fieldInputs hS hU)]
  exact P701.fieldsLaw_class hS hU (fieldInputs hS hU) hB c.isSurface

theorem nu_ac (c : Carrier x ξ i) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) :
    c.nu ≪ P701.freeRealLaw.prod S10.auxiliaryLaw := by
  rw [c.nu_eq (fieldInputs hS hU)]
  exact P701.fieldsLaw_ac hS hU (fieldInputs hS hU) c.isSurface

end Carrier
end
end CriticalFK.P545
