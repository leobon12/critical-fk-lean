import CriticalFK.P2126Weak
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! P2126: convergence in law of a sequence of numbers in [0,1] and a coin from the convergence of finitely many of them; independent
numbers without atoms are different and dense. No FK content. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01

variable {ι : Type}

/-- Only the coordinates in S. -/
def cutOff (S : Finset ι) (x : (ι → ℝ) × Bool) : (ι → ℝ) × Bool := (fun e => if e ∈ S then x.1 e else 0,x.2)

/-- A continuous function on the cube depends, up to ε, on finitely many coordinates. -/
theorem finite_coordinates [Countable ι] (f : ((ι → ℝ) × Bool) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ι, ∀ x : (ι → ℝ) × Bool, (∀ e, x.1 e ∈ Icc (0:ℝ) 1) → |f (cutOff S x) - f x| < ε := by
  by_contra hno
  push Not at hno
  obtain ⟨S,hS⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  choose x h1 h2 using fun n => hno (S n)
  have hK : IsCompact ((univ.pi fun _ : ι => Icc (0:ℝ) 1) ×ˢ (univ : Set Bool)) := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  obtain ⟨y,-,φ,hφ,hy⟩ := hK.tendsto_subseq (x := x) fun n => ⟨fun e _ => h1 n e,mem_univ _⟩
  have h3 : Tendsto (fun n => cutOff (S (φ n)) (x (φ n))) atTop (𝓝 y) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun e => ?_) ((continuous_snd.tendsto y).comp hy)
    refine (tendsto_pi_nhds.1 ((continuous_fst.tendsto y).comp hy) e).congr' ?_
    filter_upwards [(hS.comp hφ.tendsto_atTop).eventually_ge_atTop {e}] with n hn
    have : e ∈ S (φ n) := hn (Finset.mem_singleton_self e)
    simp [this]
  have h4 := (((f.continuous.tendsto y).comp h3).sub ((f.continuous.tendsto y).comp hy)).abs
  rw [sub_self, abs_zero] at h4
  obtain ⟨n,hn⟩ := (h4.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.2 (h2 (φ n)))

theorem cutOff_continuous (S : Finset ι) : Continuous (cutOff S) := by
  refine (continuous_pi fun e => ?_).prodMk continuous_snd
  by_cases he : e ∈ S
  · simp only [he, ite_true]; exact (continuous_apply _).comp continuous_fst
  · simp only [he, ite_false]; exact continuous_const

theorem cutOff_near [Countable ι] (f : ((ι → ℝ) × Bool) →ᵇ ℝ) {S : Finset ι} {δ : ℝ} (hS : ∀ x : (ι → ℝ) × Bool, (∀ e, x.1 e ∈ Icc (0:ℝ) 1) → |f (cutOff S x) - f x| < δ)
    {Y : Type*} [MeasurableSpace Y] (κ : Measure Y) [IsProbabilityMeasure κ] {V : Y → (ι → ℝ) × Bool} (hV : Measurable V)
    (hae : ∀ᵐ y ∂κ, ∀ e, (V y).1 e ∈ Icc (0:ℝ) 1) : |∫ y, f (cutOff S (V y)) ∂κ - ∫ y, f (V y) ∂κ| ≤ δ := by
  have h1 : Integrable (fun y => f (cutOff S (V y))) κ :=
    .of_bound ((f.continuous.comp (cutOff_continuous S)).measurable.comp hV).aestronglyMeasurable ‖f‖ (.of_forall fun y => f.norm_coe_le_norm _)
  have h2 : Integrable (fun y => f (V y)) κ := .of_bound (f.continuous.measurable.comp hV).aestronglyMeasurable ‖f‖ (.of_forall fun y => f.norm_coe_le_norm _)
  rw [← integral_sub h1 h2]
  have := norm_integral_le_of_norm_le_const (μ := κ) (f := fun y => f (cutOff S (V y)) - f (V y)) (C := δ) (hae.mono fun y hy => (hS (V y) hy).le)
  simpa using this

variable {μ : ι → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]

def bigLaw (μ : ι → Measure ℝ) : Measure ((ι → ℝ) × Bool) := (Measure.infinitePi μ).prod fairCoin

theorem big_prob : IsProbabilityMeasure (bigLaw μ) := by
  have := fair_prob
  unfold bigLaw; infer_instance

omit [∀ e, IsProbabilityMeasure (μ e)] in
theorem big_ae {A : (ι → ℝ) → Prop} (h : ∀ᵐ w ∂Measure.infinitePi μ, A w) : ∀ᵐ x ∂bigLaw μ, A x.1 := by
  have := fair_prob
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem coordinate_ae (e : ι) {A : ℝ → Prop} (h : ∀ᵐ u ∂μ e, A u) : ∀ᵐ w ∂Measure.infinitePi μ, A (w e) :=
  (measurePreserving_eval_infinitePi μ e).quasiMeasurePreserving.ae h

/-- **Finitely many coordinates are enough.** -/
theorem product_limit [Countable ι] (hμ : ∀ e, μ e (Icc 0 1)ᶜ = 0) {Z : Type*} [MeasurableSpace Z] {ν : ℕ → Measure Z} (hν : ∀ j, IsProbabilityMeasure (ν j))
    {W : ℕ → Z → (ι → ℝ) × Bool} (hW : ∀ j, Measurable (W j)) (h01 : ∀ j z e, (W j z).1 e ∈ Icc (0:ℝ) 1)
    (h : ∀ (S : Finset ι) (f : ((S → ℝ) × Bool) →ᵇ ℝ), Tendsto (fun j => ∫ z, f (fun e => (W j z).1 e,(W j z).2) ∂ν j) atTop
      (𝓝 (∫ y, f y ∂(Measure.pi fun e : S => μ e).prod fairCoin))) (f : ((ι → ℝ) × Bool) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f (W j z) ∂ν j) atTop (𝓝 (∫ x, f x ∂bigLaw μ)) := by
  have := fair_prob
  have hb : IsProbabilityMeasure (bigLaw μ) := big_prob
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨S,hS⟩ := finite_coordinates f (show 0 < δ / 4 by linarith)
  let ext : (S → ℝ) × Bool → (ι → ℝ) × Bool := fun y => (fun e => if he : e ∈ S then y.1 ⟨e,he⟩ else 0,y.2)
  have hext : Continuous ext := by
    refine (continuous_pi fun e => ?_).prodMk continuous_snd
    by_cases he : e ∈ S
    · simp only [he, dite_true]; exact (continuous_apply _).comp continuous_fst
    · simp only [he, dite_false]; exact continuous_const
  let φ : ((S → ℝ) × Bool) →ᵇ ℝ := f.compContinuous ⟨ext,hext⟩
  have hφ : ∀ x : (ι → ℝ) × Bool, φ (fun e => x.1 e,x.2) = f (cutOff S x) := fun x => by
    refine congrArg f (Prod.ext (funext fun e => ?_) rfl)
    by_cases he : e ∈ S <;> simp [ext, cutOff, he]
  have e1 : ∫ x, f (cutOff S x) ∂bigLaw μ = ∫ y, φ y ∂(Measure.pi fun e : S => μ e).prod fairCoin := by
    have hr : Measurable (S.restrict : (ι → ℝ) → S → ℝ) := Finset.measurable_restrict S
    have h2 : (bigLaw μ).map (Prod.map S.restrict id) = (Measure.pi fun e : S => μ e).prod fairCoin := by
      rw [bigLaw, ← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id, Measure.infinitePi_map_restrict]
    rw [← h2, integral_map (hr.prodMap measurable_id).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x => (hφ x).symm)
  have h01' : ∀ᵐ x ∂bigLaw μ, ∀ e, x.1 e ∈ Icc (0:ℝ) 1 := big_ae (ae_all_iff.2 fun e => coordinate_ae e (by
    rw [ae_iff]; exact hμ e))
  have a2 := cutOff_near f hS (bigLaw μ) measurable_id h01'
  filter_upwards [Metric.tendsto_nhds.1 (h S φ) (δ / 4) (by linarith)] with j hj
  have := hν j
  have a1 := cutOff_near f hS (ν j) (hW j) (.of_forall fun z => h01 j z)
  simp only [hφ (W j _), ← e1, Real.dist_eq] at hj
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at a1 a2
  rw [abs_lt] at hj
  simp only [id] at a2
  constructor <;> linarith

/-- Different coordinates are different. -/
theorem big_ne {e e' : ι} (he : e ≠ e') (h0 : ∀ u, μ e' {u} = 0) : ∀ᵐ w ∂Measure.infinitePi μ, w e ≠ w e' := by
  have hi : IndepFun (fun w : ι → ℝ => w e) (fun w => w e') (Measure.infinitePi μ) :=
    (iIndepFun_infinitePi (P := μ) (X := fun _ u => u) fun _ => measurable_id).indepFun he
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply e).aemeasurable (measurable_pi_apply e').aemeasurable).1 hi
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h1
  have hd : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h2 : ((μ e).prod (μ e')) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.prod_apply hd]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    have : Prod.mk u ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {u} := by ext v; simp [eq_comm]
    rw [this, h0]
  rw [← h1, Measure.map_apply ((measurable_pi_apply e).prodMk (measurable_pi_apply e')) hd] at h2
  exact measure_eq_zero_iff_ae_notMem.1 h2

/-- Infinitely many uniform coordinates hit every interval. -/
theorem big_hit {k : ℕ → ι} (hk : Function.Injective k) (h : ∀ n, μ (k n) = seedLaw) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∀ᵐ w ∂Measure.infinitePi μ, ∃ n, w (k n) ∈ Ioo u v := by
  have hq : seedLaw (Ioo u v)ᶜ = ENNReal.ofReal (1 - (v - u)) := by
    have := seed_prob
    have hsub : Ioo u v ⊆ Ico (0:ℝ) 1 := fun x hx => ⟨hu.trans hx.1.le,hx.2.trans_le hv⟩
    rw [prob_compl_eq_one_sub measurableSet_Ioo, seedLaw, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 hsub, Real.volume_Ioo, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_sub _ (by linarith)).symm
  have h1 : ∀ n : ℕ, Measure.infinitePi μ {w | ¬ ∃ n, w (k n) ∈ Ioo u v} ≤ ENNReal.ofReal (1 - (v - u)) ^ n := by
    intro n
    let S := (Finset.range n).image k
    have h2 := Measure.infinitePi_pi (μ := μ) (s := S) (t := fun _ => (Ioo u v)ᶜ) fun _ _ => measurableSet_Ioo.compl
    have h3 : {w : ι → ℝ | ¬ ∃ n, w (k n) ∈ Ioo u v} ⊆ Set.pi S fun _ => (Ioo u v)ᶜ := by
      intro w hw e he hin
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
      exact hw ⟨i,hin⟩
    refine (measure_mono h3).trans (h2.trans ?_).le
    rw [Finset.prod_image fun a _ b _ h => hk h]
    simp [h, hq]
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) h1) zero_le
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)

#print axioms product_limit
#print axioms big_hit
#print axioms big_ne
end CriticalFK.P2126
