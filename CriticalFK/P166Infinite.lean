import CriticalFK.P166Step
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Infinite sequences with prescribed past dependent kernels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166
open S08

/-- If the first map has a point mass as its law, the pair is a product. -/
lemma map_pair_dirac {Ω F G : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace G]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → F} {g : Ω → G} (hf : Measurable f)
    (hg : Measurable g) {b : F} (h : ρ.map f = Measure.dirac b) :
    ρ.map (fun x => (f x, g x)) = (ρ.map g).map (Prod.mk b) := by
  have hp : (Measure.dirac b).prod (ρ.map g) = ρ.map (fun x => (f x, g x)) := by
    refine Measure.prod_eq fun B C hB hC => ?_
    rw [Measure.map_apply (hf.prodMk hg) (hB.prod hC), Measure.map_apply hg hC,
      Measure.dirac_apply' _ hB]
    have hB' : ρ (f ⁻¹' B) = B.indicator 1 b := by
      rw [← Measure.map_apply hf hB, h, Measure.dirac_apply' _ hB]
    have e : (fun x => (f x, g x)) ⁻¹' B ×ˢ C = f ⁻¹' B ∩ g ⁻¹' C := rfl
    rw [e]
    by_cases hb : b ∈ B
    · simp only [hb, indicator_of_mem, Pi.one_apply, one_mul] at hB' ⊢
      have h0 : ρ (f ⁻¹' B)ᶜ = 0 := by rw [prob_compl_eq_zero_iff (hf hB)]; exact hB'
      rw [inter_comm]; exact measure_inter_conull h0
    · simp only [hb, not_false_eq_true, indicator_of_notMem, zero_mul] at hB' ⊢
      exact measure_mono_null inter_subset_left hB'
  rw [← hp, Measure.dirac_prod]

variable {E : Type} [MeasurableSpace E]

/-- Records `0, …, n-1`, stored at the places `1, …, n`. -/
def records (e : E) (n : ℕ) (x : (i : Finset.Iic n) → E) : ℕ → E :=
  fun j => if h : j < n then x ⟨j + 1, Finset.mem_Iic.2 h⟩ else e

lemma measurable_records (e : E) (n : ℕ) : Measurable (records e n) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j < n
  · simp only [records, h, dite_true]; exact measurable_pi_apply _
  · simp only [records, h, dite_false]; exact measurable_const

def shift (x : ℕ → E) : ℕ → E := fun i => x (i + 1)

lemma measurable_shift : Measurable (shift : (ℕ → E) → ℕ → E) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

abbrev cut0 (n : ℕ) (x : ℕ → E) : (i : Finset.Iic n) → E := fun i => x i

lemma measurable_cut0 (n : ℕ) : Measurable (cut0 (E := E) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [MeasurableSpace E] in
lemma trunc_shift (e : E) (i : ℕ) (x : ℕ → E) :
    trunc e i (shift x) = records e i (cut0 i x) := by
  funext j
  by_cases h : j < i <;> simp [trunc, records, h, shift]

lemma traj_split {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (x0 : (i : Finset.Iic 0) → X i) (i : ℕ) :
    ∃ T : ((j : Finset.Iic i) → X j) → Measure ((n : ℕ) → X n), Measurable T ∧
      (∀ a, IsProbabilityMeasure (T a)) ∧
      Kernel.traj κ 0 x0 = ((Kernel.traj κ 0 x0).map fun x (j : Finset.Iic i) => x j).bind T ∧
      (∀ a, (T a).map (fun x (j : Finset.Iic i) => x j) = Measure.dirac a) ∧
      ∀ a, (T a).map (fun x => x (i + 1)) = κ i a := by
  refine ⟨fun a => Kernel.traj κ i a, (Kernel.traj κ i).measurable, fun a => inferInstance,
    ?_, fun a => ?_, fun a => ?_⟩
  · have hr : (Kernel.traj κ 0 x0).map (fun x (j : Finset.Iic i) => x j) =
        Kernel.partialTraj κ 0 i x0 := Kernel.traj_map_frestrictLe_apply 0 i x0
    rw [hr]
    change _ = (Kernel.partialTraj κ 0 i x0).bind (Kernel.traj κ i)
    rw [← Kernel.comp_apply, Kernel.traj_comp_partialTraj (Nat.zero_le i)]
  · have hr : (Kernel.traj κ i a).map (fun x (j : Finset.Iic i) => x j) =
        Kernel.partialTraj κ i i a := Kernel.traj_map_frestrictLe_apply i i a
    rw [hr, Kernel.partialTraj_self, Kernel.id_apply]
  · rw [← Kernel.map_apply _ (measurable_pi_apply _), Kernel.map_traj_succ_self]

/-- Only three facts about trajectories are used. -/
structure Trajectory (e : E) (K : ℕ → (ℕ → E) → Measure E) (ρ : Measure (ℕ → E)) : Prop where
  prob : IsProbabilityMeasure ρ
  split : ∀ i, ∃ T : ((j : Finset.Iic i) → E) → Measure (ℕ → E), Measurable T ∧
    (∀ a, IsProbabilityMeasure (T a)) ∧ ρ = (ρ.map (cut0 i)).bind T ∧
    (∀ a, (T a).map (cut0 i) = Measure.dirac a) ∧
    ∀ a, (T a).map (fun x => x (i + 1)) = K i (records e i a)

def recordKernel (e : E) {K : ℕ → (ℕ → E) → Measure E} (hK : ∀ i, Measurable (K i)) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → E) E :=
  ⟨fun x => K n (records e n x), (hK n).comp (measurable_records e n)⟩

lemma exists_trajectory (e : E) {K : ℕ → (ℕ → E) → Measure E} (hK : ∀ i, Measurable (K i))
    (h1 : ∀ i y, IsProbabilityMeasure (K i y)) : ∃ ρ, Trajectory e K ρ := by
  have hκ : ∀ n, IsMarkovKernel (recordKernel e hK n) := fun n => ⟨fun x => h1 n _⟩
  have H := traj_split (X := fun _ => E) (recordKernel e hK) (fun _ => e)
  exact ⟨Kernel.traj (X := fun _ => E) (recordKernel e hK) 0 (fun _ => e), inferInstance, H⟩

/-- **One law on infinite sequences with all given one-step kernels.** -/
theorem exists_infinite (e : E) {K : ℕ → (ℕ → E) → Measure E} (hK : ∀ i, Measurable (K i))
    (h1 : ∀ i y, IsProbabilityMeasure (K i y)) :
    ∃ μ : Measure (ℕ → E), IsProbabilityMeasure μ ∧
      ∀ i, StepLaw μ (trunc e i) (fun x => x i) (K i) := by
  obtain ⟨ρ, hρ, H⟩ := exists_trajectory e hK h1
  refine ⟨ρ.map shift, inferInstance, fun i => ?_⟩
  obtain ⟨T, hT, hT1, hsplit, hpast, hnext⟩ := H i
  have hrm := measurable_records e i
  have hpair : Measurable fun x : ℕ → E => (trunc e i x, x i) :=
    (measurable_trunc e i).prodMk (measurable_pi_apply i)
  have hG : Measurable fun x : ℕ → E => (trunc e i (shift x), x (i + 1)) :=
    hpair.comp measurable_shift
  have hp : (ρ.map shift).map (trunc e i) = (ρ.map (cut0 i)).map (records e i) := by
    rw [Measure.map_map (measurable_trunc e i) measurable_shift,
      Measure.map_map hrm (measurable_cut0 i)]
    exact congrArg (ρ.map ·) (funext (trunc_shift e i))
  have hone : ∀ a, (T a).map (fun x => (trunc e i (shift x), x (i + 1))) =
      (K i (records e i a)).map (Prod.mk (records e i a)) := by
    intro a
    have := hT1 a
    rw [← hnext a]
    refine map_pair_dirac ((measurable_trunc e i).comp measurable_shift) (measurable_pi_apply _) ?_
    rw [show trunc e i ∘ (shift : (ℕ → E) → ℕ → E) = records e i ∘ cut0 i from
      funext (trunc_shift e i), ← Measure.map_map hrm (measurable_cut0 i), hpast,
      Measure.map_dirac' hrm]
  have hm := measurable_pairK (hK i) fun y => prob_le_one
  unfold StepLaw
  rw [hp, Measure.map_map hpair measurable_shift]
  change ρ.map (fun x => (trunc e i (shift x), x (i + 1))) = _
  ext A hA
  have hmA : Measurable fun a => ((K i a).map (Prod.mk a)) A := (Measure.measurable_coe hA).comp hm
  rw [Measure.map_apply hG hA]
  conv_lhs => rw [hsplit]
  rw [Measure.bind_apply (hG hA) hT.aemeasurable,
    Measure.bind_apply hA hm.aemeasurable, lintegral_map hmA hrm]
  refine lintegral_congr fun a => ?_
  rw [← Measure.map_apply hG hA, hone]

/-- Integrals over a step. -/
lemma StepLaw.lintegral {Ω G F : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace F]
    {μ : Measure Ω} {y : Ω → G} {x : Ω → F} {K : G → Measure F} (h : StepLaw μ y x K)
    (hy : Measurable y) (hx : Measurable x) (hK : Measurable K) (h1 : ∀ a, K a univ ≤ 1)
    {f : G × F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (y ω, x ω) ∂μ = ∫⁻ ω, ∫⁻ b, f (y ω, b) ∂K (y ω) ∂μ := by
  have hm := measurable_pairK hK h1
  have e : ∀ a, ∫⁻ p, f p ∂(K a).map (Prod.mk a) = ∫⁻ b, f (a, b) ∂K a := fun a =>
    lintegral_map hf measurable_prodMk_left
  have hg : Measurable fun a => ∫⁻ b, f (a, b) ∂K a := by
    simp only [← e]; exact (Measure.measurable_lintegral hf).comp hm
  rw [← lintegral_map hf (hy.prodMk hx), h, Measure.lintegral_bind hm.aemeasurable hf.aemeasurable]
  simp only [e]
  rw [lintegral_map hg hy]

/-- The image of a step is a step. -/
lemma StepLaw.image {Ω G F G' F' : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace F] [MeasurableSpace G'] [MeasurableSpace F']
    {μ : Measure Ω} {y : Ω → G} {x : Ω → F} {K : G → Measure F} (h : StepLaw μ y x K)
    (hy : Measurable y) (hx : Measurable x) (hK : Measurable K) (h1 : ∀ a, K a univ ≤ 1)
    {g : G → G'} (hg : Measurable g) {Φ : G × F → F'} (hΦ : Measurable Φ) {K' : G' → Measure F'}
    (hK' : Measurable K') (h1' : ∀ a, K' a univ ≤ 1)
    (H : ∀ a, (K a).map (fun b => Φ (a, b)) = K' (g a)) :
    StepLaw μ (fun ω => g (y ω)) (fun ω => Φ (y ω, x ω)) K' := by
  have hm := measurable_pairK hK' h1'
  have hgy : Measurable fun ω => g (y ω) := hg.comp hy
  have hx' : Measurable fun ω => Φ (y ω, x ω) := hΦ.comp (hy.prodMk hx)
  unfold StepLaw
  ext A hA
  have hmA : Measurable fun a => ((K' a).map (Prod.mk a)) A := (Measure.measurable_coe hA).comp hm
  have hF : Measurable fun p : G × F => (g p.1, Φ p) := (hg.comp measurable_fst).prodMk hΦ
  rw [Measure.bind_apply hA hm.aemeasurable, lintegral_map hmA hgy,
    Measure.map_apply (hgy.prodMk hx') hA, ← lintegral_indicator_one ((hgy.prodMk hx') hA)]
  have := h.lintegral hy hx hK h1 (f := ((fun p : G × F => (g p.1, Φ p)) ⁻¹' A).indicator 1)
    (measurable_one.indicator (hF hA))
  refine this.trans (lintegral_congr fun ω => ?_)
  have hb : Measurable fun b => (y ω, b) := measurable_prodMk_left (α := G) (β := F)
  have hΦy : Measurable fun b => Φ (y ω, b) := hΦ.comp hb
  rw [Measure.map_apply measurable_prodMk_left hA, ← H,
    Measure.map_apply hΦy (measurable_prodMk_left hA),
    ← lintegral_indicator_one (hΦy (measurable_prodMk_left hA))]
  rfl

/-- Convergence of the means gives almost sure convergence along a subsequence. -/
lemma exists_ae_subseq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (h : Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop (𝓝 0)) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => f (ι n) ω) atTop (𝓝 0) := by
  have h2 : ∀ k : ℕ, ∀ᶠ n in atTop, ∫⁻ ω, f n ω ∂μ < (2 : ℝ≥0∞)⁻¹ ^ k := fun k =>
    h.eventually_lt_const (ENNReal.pow_pos (by simp) k)
  obtain ⟨ι, hι, H⟩ := extraction_forall_of_eventually h2
  refine ⟨ι, hι, ?_⟩
  have hsum : ∫⁻ ω, ∑' k, f (ι k) ω ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hf _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (H k).le)
    rw [ENNReal.tsum_geometric]; simp
  filter_upwards [ae_lt_top (Measurable.tsum fun k => hf _) hsum] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end CriticalFK.P166
