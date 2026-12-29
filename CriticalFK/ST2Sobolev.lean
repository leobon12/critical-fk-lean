import MoT.SrfLaws
import CriticalFK.P10TestLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Statement task ST2: the actual round Sobolev space and its Borel sigma algebra.
The graph closure below is the completion of compactly supported smooth functions in the
stereographic plane for the ROUND, inhomogeneous H¹ norm. A point has zero H¹ capacity in
dimension two, so this is H¹ of the whole sphere, including constants. Its continuous dual
has the operator norm, not the weak distribution topology. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST2

abbrev Sphere := IGBlueprint.Sph
instance : BorelSpace Sphere := ⟨rfl⟩

def ground (z : ℂ) : ℝ := 4 / (1 + ‖z‖ ^ 2) ^ 2

/-- The three entries give exactly ∫ (g φ² + |∇φ|²) d²z. -/
def roundJet (φ : PlaneTest) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (ground z) * φ z,
    fderiv ℝ (fun w => φ w) z 1, fderiv ℝ (fun w => φ w) z Complex.I]

abbrev JetSpace := Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume : Measure ℂ)

/-- Totalization only: `roundJet_memLp` proves the first branch for every test. -/
def jetLp (φ : PlaneTest) : JetSpace :=
  if h : MemLp (roundJet φ) 2 volume then h.toLp (roundJet φ) else 0

def hOneSubmodule : Submodule ℝ JetSpace :=
  (Submodule.span ℝ (Set.range jetLp)).topologicalClosure

abbrev HOne := hOneSubmodule
abbrev HMinusOne := HOne →L[ℝ] ℝ

instance : MeasurableSpace HMinusOne := borel HMinusOne
instance : BorelSpace HMinusOne := ⟨rfl⟩

def hOneTest (φ : PlaneTest) : HOne :=
  ⟨jetLp φ, (Submodule.le_topologicalClosure _)
    (Submodule.subset_span (Set.mem_range_self φ))⟩

/-- A scalar distribution pairs against round volume; a plane distribution against d²z. -/
def dividedTest (φ : PlaneTest) : PlaneTest :=
  asTest ⊤ (fun z => φ z / ground z)

def RepresentsScalar (H : HMinusOne) (h : PlaneField) : Prop :=
  ∀ φ : PlaneTest, h φ = H (hOneTest (dividedTest φ))

def scalarPlane (H : HMinusOne) : PlaneField :=
  Classical.epsilon (RepresentsScalar H)

/-- h = H + (q/2) log g; in particular h = H + log g at charge two. -/
def localField (q : ℝ) (H : HMinusOne) : PlaneField :=
  scalarPlane H + regular ⊤ (fun z => (q / 2) * Real.log (ground z))

def scalarize (q : ℝ) (h : PlaneField) : HMinusOne :=
  Classical.epsilon (fun H => localField q H = h)

abbrev SphereProbability := ProbabilityMeasure Sphere
instance : MeasurableSpace SphereProbability := borel SphereProbability
instance : BorelSpace SphereProbability := ⟨rfl⟩

/-- Product of the operator-norm topology and the weak probability-measure topology. -/
abbrev State := HMinusOne × SphereProbability
instance : MeasurableSpace State := borel State
instance : BorelSpace State := ⟨rfl⟩
abbrev Law := ProbabilityMeasure State

/-- Used only with an explicit exact-law assertion, never to hide a nonmeasurable map. -/
def probabilityVersion {X : Type} [MeasurableSpace X] [Inhabited X]
    (μ : Measure X) : ProbabilityMeasure X :=
  if h : IsProbabilityMeasure μ then ⟨μ, h⟩ else
    ⟨Measure.dirac default, Measure.dirac.isProbabilityMeasure⟩

def ConvergesInLaw (P : ℝ → Law) (L : Law) : Prop :=
  Tendsto P (𝓝[<] (2 : ℝ)) (𝓝 L)

def Nondegenerate (P : Law) : Prop :=
  ∀ x : State, (P : Measure State) ≠ Measure.dirac x

end CriticalFK.ST2

namespace CriticalFK.P10
open ST2

theorem ground_pos (z : ℂ) : 0 < ground z := by
  unfold ground
  positivity

theorem ground_continuous : Continuous ground := by
  unfold ground
  exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
    (fun z => by positivity)

end CriticalFK.P10

namespace CriticalFK.ST2

theorem roundJet_memLp (φ : PlaneTest) : MemLp (roundJet φ) 2 volume := by
  have hd : Continuous (fderiv ℝ (fun w => φ w)) :=
    φ.contDiff.continuous_fderiv (by simp)
  have hcont : Continuous (roundJet φ) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (Real.continuous_sqrt.comp P10.ground_continuous).mul φ.continuous
    · exact hd.clm_apply continuous_const
    · exact hd.clm_apply continuous_const
  have hsupp : tsupport (roundJet φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro z hz
    by_contra h
    have hφ : φ z = 0 := image_eq_zero_of_notMem_tsupport h
    have hD : fderiv ℝ (fun w => φ w) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => h (tsupport_fderiv_subset ℝ hz))
    apply hz
    ext i
    fin_cases i <;> simp [roundJet, hφ, hD]
  exact hcont.memLp_of_hasCompactSupport
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsupp)

theorem hOneTest_norm (φ : PlaneTest) :
    ‖hOneTest φ‖ ^ 2 = ∫ z : ℂ,
      ground z * φ z ^ 2 + (fderiv ℝ (fun w => φ w) z 1) ^ 2 +
        (fderiv ℝ (fun w => φ w) z Complex.I) ^ 2 := by
  have h := roundJet_memLp φ
  change ‖jetLp φ‖ ^ 2 = _
  rw [jetLp, dite_eq_left h, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with z hz
  rw [hz, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [roundJet, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [mul_pow, Real.sq_sqrt (le_of_lt (P10.ground_pos z))]
  ring

theorem dividedTest_apply (φ : PlaneTest) (z : ℂ) :
    dividedTest φ z = φ z / ground z := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) ground := by
    unfold ground
    exact contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2)
      (fun z => by positivity)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z => φ z / ground z) :=
    φ.contDiff.div hg (fun z => ne_of_gt (P10.ground_pos z))
  have hc : HasCompactSupport (fun z => φ z / ground z) :=
    by
      simp only [div_eq_mul_inv]
      exact φ.hasCompactSupport.mul_right
  exact Classical.epsilon_spec (p := fun ψ : PlaneTest => ∀ w, ψ w = φ w / ground w)
    ⟨⟨_, hd, hc, subset_univ _⟩, fun _ => rfl⟩ z

end CriticalFK.ST2

namespace CriticalFK.P10
open ST2
open scoped Distributions

theorem ground_smooth : ContDiff ℝ (⊤ : ℕ∞) ground := by
  unfold ground
  exact contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2)
    (fun z => by positivity)

def jetInsert (i : Fin 3) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (Pi.single i 1))

def jetTestCLM : PlaneTest →L[ℝ] 𝓓((⊤ : Window), EuclideanSpace ℝ (Fin 3)) :=
  (TestFunction.postcompCLM (jetInsert 0)).comp
      (mulTestCLM (fun z => Real.sqrt (ground z))
        (ground_smooth.sqrt (fun z => ne_of_gt (ground_pos z)))) +
    (TestFunction.postcompCLM (jetInsert 1)).comp (TestFunction.lineDerivCLM ℝ (1 : ℂ)) +
    (TestFunction.postcompCLM (jetInsert 2)).comp (TestFunction.lineDerivCLM ℝ Complex.I)

theorem jetTestCLM_apply (φ : PlaneTest) (z : ℂ) : jetTestCLM φ z = roundJet φ z := by
  ext i
  fin_cases i <;>
    simp [jetTestCLM, jetInsert, TestFunction.postcompCLM_apply,
      TestFunction.lineDerivCLM_apply, DifferentiableAt.lineDeriv_eq_fderiv (φ.contDiff.differentiable (by simp) z), roundJet, mul_comm]

theorem jetLp_eq (φ : PlaneTest) : jetLp φ = testLpCLM (jetTestCLM φ) := by
  rw [jetLp, dite_eq_left (roundJet_memLp φ)]
  apply Lp.ext
  filter_upwards [(roundJet_memLp φ).coeFn_toLp, testLp_coe (jetTestCLM φ)] with z h1 h2
  rw [h1, testLpCLM_apply, h2, jetTestCLM_apply]

def hOneTestCLM : PlaneTest →L[ℝ] HOne :=
  (testLpCLM.comp jetTestCLM).codRestrict hOneSubmodule (fun φ => by
    change testLpCLM (jetTestCLM φ) ∈ hOneSubmodule
    rw [← jetLp_eq]
    exact (hOneTest φ).property)

theorem hOneTestCLM_apply (φ : PlaneTest) : hOneTestCLM φ = hOneTest φ := by
  apply Subtype.ext
  exact (jetLp_eq φ).symm

def dividedTestCLM : PlaneTest →L[ℝ] PlaneTest :=
  mulTestCLM (fun z => (ground z)⁻¹)
    (ground_smooth.inv (fun z => ne_of_gt (ground_pos z)))

theorem dividedTestCLM_apply (φ : PlaneTest) : dividedTestCLM φ = dividedTest φ := by
  ext z
  simp [dividedTestCLM, dividedTest_apply, div_eq_mul_inv]

end CriticalFK.P10

namespace CriticalFK.ST2

theorem scalarPlane_spec (H : HMinusOne) : RepresentsScalar H (scalarPlane H) := by
  apply Classical.epsilon_spec
  refine ⟨UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ _ (H.comp (P10.hOneTestCLM.comp P10.dividedTestCLM)), ?_⟩
  intro φ
  change H (P10.hOneTestCLM (P10.dividedTestCLM φ)) = _
  rw [P10.hOneTestCLM_apply, P10.dividedTestCLM_apply]

theorem scalarPlane_injective : Function.Injective scalarPlane := by
  intro H K h
  have ht : ∀ φ : PlaneTest, H (hOneTest φ) = K (hOneTest φ) := by
    intro φ
    let ψ := P10.mulTestCLM ground P10.ground_smooth φ
    have hdiv : dividedTest ψ = φ := by
      ext z
      rw [dividedTest_apply]
      change φ z * ground z / ground z = φ z
      exact mul_div_cancel_right₀ _ (ne_of_gt (P10.ground_pos z))
    have hh := congrArg (fun T : PlaneField => T ψ) h
    rw [scalarPlane_spec H ψ, scalarPlane_spec K ψ, hdiv] at hh
    exact hh
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range jetLp))).completeSpace_coe
  let π : JetSpace →L[ℝ] HOne := hOneSubmodule.orthogonalProjectionOnto
  have he : Set.EqOn (H.comp π) (K.comp π) (Set.range jetLp) := by
    rintro _ ⟨φ, rfl⟩
    change H (π (hOneTest φ : JetSpace)) = K (π (hOneTest φ : JetSpace))
    simpa [π] using ht φ
  ext u
  have hu := ContinuousLinearMap.eqOn_closure_span he u.property
  simpa [π] using hu

theorem measurable_scalarPlane : Measurable scalarPlane := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  have he : (fun H => scalarPlane H φ) = (fun H => H (hOneTest (dividedTest φ))) :=
    funext (fun H => scalarPlane_spec H φ)
  rw [he]
  exact (ContinuousLinearMap.apply ℝ ℝ (hOneTest (dividedTest φ))).continuous.measurable

theorem scalarize_spec (q : ℝ) (h : PlaneField)
    (hreg : ∃ H : HMinusOne, localField q H = h) :
    localField q (scalarize q h) = h := by
  exact Classical.epsilon_spec hreg

end CriticalFK.ST2
