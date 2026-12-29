import CriticalFK.P464WeakMeas
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! P464, `Q13_grid`, 3: the Gaussian character of a disjoint union is the product; independent random sets in countably many disjoint pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal
namespace CriticalFK.P464
open P25 (gc norm_gc green_hasSum mean_hasSum green_empty)

variable {ι : Type} [Countable ι]

theorem gc_congr {D : Set ℂ} (hD : IsOpen D) {m m' : ℂ → ℝ} (h : ∀ z ∈ D, m z = m' z) (Φ : HTest) :
    gc D m Φ = gc D m' Φ := by
  unfold gc
  rw [setIntegral_congr_fun hD.measurableSet fun z hz => show m z * Φ z = m' z * Φ z by rw [h z hz]]

theorem gc_empty (m : ℂ → ℝ) (Φ : HTest) : gc ∅ m Φ = 1 := by
  unfold gc
  rw [green_empty]; simp

/-- **The character of a disjoint union.** -/
theorem gc_tend {D : ι → Set ℂ} (ho : ∀ i, IsOpen (D i)) (hH : ∀ i, D i ⊆ H)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) {m : ℂ → ℝ} (Φ : HTest)
    (hi : IntegrableOn (fun z => m z * Φ z) (⋃ i, D i)) :
    Tendsto (fun s : Finset ι => ∏ i ∈ s, gc (D i) m Φ) atTop (𝓝 (gc (⋃ i, D i) m Φ)) := by
  have h1 := mean_hasSum ho hd hi
  have h2 := green_hasSum ho hH hd Φ
  have h3 := ((Complex.hasSum_ofReal.2 h1).mul_left Complex.I).sub (Complex.hasSum_ofReal.2 (h2.mul_left (1 / 2)))
  have h4 := (Complex.continuous_exp.tendsto _).comp h3
  refine h4.congr fun s => ?_
  rw [Function.comp_apply, Complex.exp_sum]
  rfl

theorem gc_union {D E : Set ℂ} (h1 : IsOpen D) (h2 : IsOpen E) (h3 : D ⊆ H) (h4 : E ⊆ H) (hd : Disjoint D E)
    {m : ℂ → ℝ} (Φ : HTest) (hi : IntegrableOn (fun z => m z * Φ z) (D ∪ E)) :
    gc (D ∪ E) m Φ = gc D m Φ * gc E m Φ := by
  let F : Bool → Set ℂ := fun b => bif b then D else E
  have e : ⋃ b, F b = D ∪ E := union_eq_iUnion.symm
  have h := gc_tend (D := F) (Bool.rec h2 h1) (Bool.rec h4 h3) (by
    rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · exact hd.symm
    · exact hd
    · exact absurd rfl hij) Φ (by rw [e]; exact hi)
  rw [e] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (Finset.univ : Finset Bool)] with s hs
  rw [Finset.univ_subset_iff.1 hs, Fintype.prod_bool]
  rfl

variable {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Independent random sets in disjoint pieces**: the mean of the character of the union. -/
theorem forest {E : ∀ i, X i → Set ℂ} {C : ι → Set ℂ} (hC : ∀ i, IsOpen (C i)) (hCH : ∀ i, C i ⊆ H)
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hE : ∀ i x, IsOpen (E i x) ∧ E i x ⊆ C i)
    {m : (∀ i, X i) → ℂ → ℝ} {v : ∀ i, X i → ℂ → ℝ} (hm : ∀ ω i, ∀ z ∈ E i (ω i), m ω z = v i (ω i) z) {m0 : ℂ → ℝ}
    (Φ : HTest) (hi : ∀ᵐ ω ∂Measure.infinitePi μ, IntegrableOn (fun z => m ω z * Φ z) (⋃ i, E i (ω i)))
    (hi0 : IntegrableOn (fun z => m0 z * Φ z) (⋃ i, C i))
    (hid : ∀ i, AEStronglyMeasurable (fun x => gc (E i x) (v i x) Φ) (μ i) ∧
      ∫ x, gc (E i x) (v i x) Φ ∂μ i = gc (C i) m0 Φ) :
    AEStronglyMeasurable (fun ω => gc (⋃ i, E i (ω i)) (m ω) Φ) (Measure.infinitePi μ) ∧
      ∫ ω, gc (⋃ i, E i (ω i)) (m ω) Φ ∂Measure.infinitePi μ = gc (⋃ i, C i) m0 Φ := by
  classical
  have hmp := fun i => measurePreserving_eval_infinitePi μ i
  have hms : ∀ s : Finset ι, AEStronglyMeasurable (fun ω : ∀ i, X i => ∏ i ∈ s, gc (E i (ω i)) (v i (ω i)) Φ)
      (Measure.infinitePi μ) := fun s =>
    Finset.aestronglyMeasurable_fun_prod s fun i _ => (hid i).1.comp_measurePreserving (hmp i)
  have hlim : ∀ᵐ ω ∂Measure.infinitePi μ, Tendsto (fun s : Finset ι => ∏ i ∈ s, gc (E i (ω i)) (v i (ω i)) Φ) atTop
      (𝓝 (gc (⋃ i, E i (ω i)) (m ω) Φ)) := by
    filter_upwards [hi] with ω h
    refine (gc_tend (fun i => (hE i (ω i)).1) (fun i => (hE i (ω i)).2.trans (hCH i)) (fun i j hij =>
      (hd hij).mono (hE i _).2 (hE j _).2) Φ h).congr fun s => Finset.prod_congr rfl fun i _ => ?_
    exact gc_congr (hE i _).1 (hm ω i) Φ
  have hint : ∀ s : Finset ι, ∫ ω, ∏ i ∈ s, gc (E i (ω i)) (v i (ω i)) Φ ∂Measure.infinitePi μ =
      ∏ i ∈ s, gc (C i) m0 Φ := fun s => by
    have h1 : iIndepFun (fun i (ω : ∀ i, X i) => ω i) (Measure.infinitePi μ) := iIndepFun_infinitePi (P := μ) (X := fun _ x => x) fun _ => measurable_id
    let Y : ∀ i, X i → ℂ := fun i => (hid i).1.mk
    have hY : ∀ i, (fun x => gc (E i x) (v i x) Φ) =ᵐ[μ i] Y i := fun i => (hid i).1.ae_eq_mk
    have h2 : iIndepFun (fun i (ω : ∀ i, X i) => Y i (ω i)) (Measure.infinitePi μ) :=
      h1.comp (fun i => Y i) fun i => (hid i).1.stronglyMeasurable_mk.measurable
    have h3 : (fun ω : ∀ i, X i => ∏ i ∈ s, gc (E i (ω i)) (v i (ω i)) Φ) =ᵐ[Measure.infinitePi μ]
        fun ω => ∏ i ∈ s, Y i (ω i) := by
      have h4 : ∀ᵐ ω ∂Measure.infinitePi μ, ∀ i, gc (E i (ω i)) (v i (ω i)) Φ = Y i (ω i) :=
        ae_all_iff.2 fun i => (hmp i).quasiMeasurePreserving.ae (hY i)
      filter_upwards [h4] with ω h using Finset.prod_congr rfl fun i _ => h i
    rw [integral_congr_ae h3]
    have h5 : iIndepFun (fun (i : s) (ω : ∀ i, X i) => Y i (ω i)) (Measure.infinitePi μ) := h2.precomp Subtype.val_injective
    have h6 := h5.integral_fun_prod_eq_prod_integral fun i =>
      ((hid i).1.stronglyMeasurable_mk.comp_measurable (measurable_pi_apply (i : ι))).aestronglyMeasurable
    have e1 : (fun ω : ∀ i, X i => ∏ i ∈ s, Y i (ω i)) = fun ω => ∏ i : s, Y i (ω i) := funext fun ω => (Finset.prod_coe_sort s fun i => Y i (ω i)).symm
    rw [e1, h6, Finset.prod_coe_sort s fun i => ∫ ω : ∀ i, X i, Y i (ω i) ∂Measure.infinitePi μ]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h7 : ∫ ω : ∀ i, X i, Y i (ω i) ∂Measure.infinitePi μ = ∫ x, Y i x ∂μ i := by
      conv_rhs => rw [← (hmp i).map_eq]
      exact (integral_map (hmp i).measurable.aemeasurable
        (by rw [(hmp i).map_eq]; exact (hid i).1.stronglyMeasurable_mk.aestronglyMeasurable)).symm
    rw [h7, ← integral_congr_ae (hY i), (hid i).2]
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ hms hlim, ?_⟩
  have h3 := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) (Eventually.of_forall hms)
    (Eventually.of_forall fun s => ae_of_all _ fun ω => ?_) (integrable_const _) hlim
  · simp only [hint] at h3
    exact tendsto_nhds_unique h3 (gc_tend hC hCH hd Φ hi0)
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_gc (hE i _).1 ((hE i _).2.trans (hCH i)) _ _

end CriticalFK.P464
