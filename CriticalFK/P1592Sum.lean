import CriticalFK.P1592Node
import CriticalFK.P908Rim
import CriticalFK.P149CornerLaw
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! P1592: the limit of root and children, and the law of its area. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

/-- Size of the jump of rank `i`, measurable version. -/
def jump (i : ℕ) (v : S07.CornerPath) : ℝ := S07.jumpSize v (P908.rankM v i)

theorem jump_measurable (i : ℕ) : Measurable (jump i) := by
  have h : Measurable fun z : ℕ × S07.CornerPath => S07.jumpSize z.2 z.1 :=
    measurable_from_prod_countable_right fun n => P156.measurable_jumpSize n
  exact h.comp ((P908.measurable_rankM i).prodMk measurable_id)

/-- Data of the child of rank `i`. -/
def kidData (r : ℝ) (κ : ℕ → S07.CornerPath → EntryMode × EntryExtra) (i : ℕ) (v : S07.CornerPath) : Data := (r * jump i v, κ i v)

theorem kidData_measurable {r : ℝ} {κ : ℕ → S07.CornerPath → EntryMode × EntryExtra} (h : ∀ i, Measurable (κ i)) (i : ℕ) :
    Measurable (kidData r κ i) := ((jump_measurable i).const_mul r).prodMk (h i)

/-- Laws of all children, given the path. -/
def kidsLim (K : Kernel Data Pair) [IsMarkovKernel K] (r : ℝ) {κ : ℕ → S07.CornerPath → EntryMode × EntryExtra} (h : ∀ i, Measurable (κ i)) :
    Kernel S07.CornerPath (ℕ → Pair) :=
  ⟨fun v => Measure.infinitePi fun i => K (kidData r κ i v),
    P316.measurable_infinitePi _ fun i => K.measurable.comp (kidData_measurable h i)⟩

instance kidsLim_markov (K : Kernel Data Pair) [IsMarkovKernel K] (r : ℝ) {κ : ℕ → S07.CornerPath → EntryMode × EntryExtra}
    (h : ∀ i, Measurable (κ i)) : IsMarkovKernel (kidsLim K r h) := ⟨fun v => by
  change IsProbabilityMeasure (Measure.infinitePi fun i => K (kidData r κ i v))
  infer_instance⟩

theorem corner_quadrant {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (u, 1 - u) ∈ F04.positiveQuadrant := ⟨hu.1, sub_pos.2 hu.2⟩

theorem corner_prob {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : IsProbabilityMeasure (S07.cornerLaw (u, 1 - u)) :=
  (P149.L5_1_of.2 _ (corner_quadrant hu)).1.1

/-- **The areas of the children add up to the area of a disk of length `r`.** -/
theorem sum_area (hS : SplitArea) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) (K : Kernel Data Pair) [IsMarkovKernel K]
    {κ : ℕ → S07.CornerPath → EntryMode × EntryExtra} (h : ∀ i, Measurable (κ i))
    (hj : ∀ᵐ v ∂S07.cornerLaw (u, 1 - u), ∀ i, jump i v = S07.jumpSize v (S48.bySize v i))
    (hK : ∀ᵐ v ∂S07.cornerLaw (u, 1 - u), ∀ i, (K (kidData r κ i v)).map Prod.fst = discLaw (r * jump i v)) (g : ℝ≥0∞ →ᵇ ℝ) :
    ∫ z, g (∑' i, (z.2 i).1) ∂(S07.cornerLaw (u, 1 - u) ⊗ₘ kidsLim K r h) = ∫ a, g a ∂discLaw r := by
  have := corner_prob hu
  obtain ⟨mF, hF⟩ := hS u hu
  set C := S07.cornerLaw (u, 1 - u) with hC
  set F := fun q : S07.CornerPath × (ℕ → ℝ≥0∞) => ∑' i, ENNReal.ofReal (S07.jumpSize q.1 (S48.bySize q.1 i) ^ 2) * q.2 i with hFd
  let Λ : Measure (ℕ → ℝ≥0∞) := Measure.infinitePi fun _ : ℕ => areaLaw
  have mg := g.continuous.measurable
  have mS : Measurable fun t : ℕ → ℝ≥0∞ => ∑' i, t i := Measurable.tsum fun i => measurable_pi_apply i
  have ms : Measurable fun z : S07.CornerPath × (ℕ → Pair) => g (∑' i, (z.2 i).1) :=
    mg.comp (Measurable.tsum fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
  have mr : Measurable fun a : ℝ≥0∞ => g (ENNReal.ofReal (r ^ 2) * a) := mg.comp (measurable_id.const_mul _)
  rw [Measure.integral_compProd (Integrable.of_bound ms.aestronglyMeasurable ‖g‖ (.of_forall fun x => g.norm_coe_le_norm _))]
  have e1 : ∫ a, g a ∂discLaw r = ∫ v, ∫ q, g (ENNReal.ofReal (r ^ 2) * F (v, q)) ∂Λ ∂C := by
    unfold discLaw
    rw [im (show Measurable fun a : ℝ≥0∞ => ENNReal.ofReal (r ^ 2) * a by fun_prop) mg, ← hF, integral_map mF mr.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound (mr.comp_aemeasurable mF).aestronglyMeasurable ‖g‖ (.of_forall fun x => g.norm_coe_le_norm _))
  rw [e1]
  refine integral_congr_ae ?_
  filter_upwards [hj, hK] with v h1 h2
  change ∫ t, g (∑' i, (t i).1) ∂Measure.infinitePi (fun i => K (kidData r κ i v)) = _
  let c : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal ((r * jump i v) ^ 2)
  have a1 : (Measure.infinitePi fun i => K (kidData r κ i v)).map (fun t i => (t i).1) = Measure.infinitePi fun i => discLaw (r * jump i v) := by
    rw [Measure.infinitePi_map_pi _ fun i => measurable_fst]
    simp only [h2]
  have a2 : Λ.map (fun q i => c i * q i) = Measure.infinitePi fun i => discLaw (r * jump i v) :=
    Measure.infinitePi_map_pi _ fun i => measurable_id.const_mul (c i)
  have b1 := im (μ := Measure.infinitePi fun i => K (kidData r κ i v)) (f := fun t i => (t i).1)
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)) (mg.comp mS)
  have b2 := im (μ := Λ) (f := fun q i => c i * q i) (show Measurable fun (q : ℕ → ℝ≥0∞) i => c i * q i by fun_prop) (mg.comp mS)
  rw [a1, ← a2] at b1
  refine b1.symm.trans (b2.trans (integral_congr_ae (.of_forall fun q => ?_)))
  change g (∑' i, c i * q i) = g (ENNReal.ofReal (r ^ 2) * ∑' i, _)
  rw [← ENNReal.tsum_mul_left]
  congr 2
  funext i
  simp only [c]
  rw [h1 i, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow]

end CriticalFK.P1592
