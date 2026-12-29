import CriticalFK.P464Kcut
import CriticalFK.P464HeadChar
import CriticalFK.P460Trans

/-! P464, `Q13_grid`, 20: the fields which belong to the splittings: `kfield`. The pair (head, field) has the law of the pair of the trunk and the
field; the old sample and the field do not depend on the finer splitting. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P201
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open scoped ENNReal NNReal
namespace CriticalFK.P464

/-- A finite law on pairs is determined by the weighted characters. -/
theorem pair_ext' {X : Type} [MeasurableSpace X] {μ ν : Measure (X × HField)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (Φ : HTest) (g : X → ℂ), Measurable g → (∀ c, ‖g c‖ ≤ 1) →
      ∫ q, g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂μ =
        ∫ q, g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂ν) : μ = ν := by
  refine Measure.ext_prod (fun {A B} hA hB => ?_)
  have key : (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd = (ν.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb (V := hWin) fun k => ?_
    set Φ := InteractingSLE.Restart.ratComb hWin k
    have h1 := h Φ (A.indicator fun _ => 1) (measurable_const.indicator hA) fun c => by
      by_cases hc : c ∈ A
      · rw [indicator_of_mem hc]; simp
      · rw [indicator_of_notMem hc]; simp
    have e : ∀ ρ : Measure (X × HField), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ))
        ∂(ρ.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
        ∫ q, A.indicator (fun _ => (1 : ℂ)) q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂ρ := fun ρ => by
      rw [integral_map measurable_snd.aemeasurable (P460.meas_exp Φ).aestronglyMeasurable,
        ← integral_indicator (measurable_fst hA)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases hc : q.1 ∈ A
      · simp only [indicator_of_mem (show q ∈ Prod.fst ⁻¹' A from hc), indicator_of_mem hc, one_mul]
      · simp only [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' A from hc), indicator_of_notMem hc, zero_mul]
    exact (e μ).trans (h1.trans (e ν).symm)
  have h2 := congrArg (fun ρ : Measure HField => ρ B) key
  simp only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)] at h2
  rwa [show Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A = A ×ˢ B from by ext q; simp [and_comm]] at h2

/-- A kernel of fields with the characters of the splitting. -/
structure Fk {X ι : Type} [MeasurableSpace X] (A : ι → Set X) (F : ι → X → ℂ → ℂ) (u : ι → ℂ → ℝ) (N : Kernel X HField) : Prop where
  mar : IsMarkovKernel N
  ch : ∀ x (Φ : HTest), ∫ h, Complex.exp (Complex.I * (h Φ : ℂ)) ∂N x = gc (rgn A F x) (val A F u x) Φ

section
variable {X ι : Type} [MeasurableSpace X] {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ}

theorem Cls.field [StandardBorelSpace X] [Countable ι] (h : Cls A F u B) : ∃ N, Fk A F u N := by
  obtain ⟨N, h1, h2⟩ := exists_kernel (D := rgn A F) (m := val A F u) (fun x => ⟨h.op x, h.sub x⟩)
    (fun x => h.mval.comp measurable_prodMk_left) h.val_le h.mgc
  exact ⟨N, h1, h2⟩

/-- The weighted characters of sample and field. -/
theorem Fk.char {N : Kernel X HField} (hN : Fk A F u N) {μ : Measure X} [IsProbabilityMeasure μ] (Φ : HTest) {g : X → ℂ} (hg : Measurable g)
    (hg1 : ∀ c, ‖g c‖ ≤ 1) :
    ∫ q, g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂(μ ⊗ₘ N) = ∫ x, g x * gc (rgn A F x) (val A F u x) Φ ∂μ := by
  have := hN.mar
  have hme : Measurable fun q : X × HField => g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    (hg.comp measurable_fst).mul ((P460.meas_exp Φ).comp measurable_snd)
  have hint : Integrable (fun q : X × HField => g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ))) (μ ⊗ₘ N) :=
    Integrable.of_bound hme.aestronglyMeasurable (1 * 1) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul (hg1 _) (P460.norm_exp1 _) (norm_nonneg _) zero_le_one)
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ h, g x * _ ∂N x = _
  rw [integral_const_mul, hN.ch]
end

section
variable {X ι : Type} {Y : ι → Type} {κ : ι → Type} [MeasurableSpace X] [StandardBorelSpace X] [Countable ι] [∀ i, Countable (κ i)]
  [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
  {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ}
  {A' : ∀ i, κ i → Set (Y i)} {F' : ∀ i, κ i → Y i → ℂ → ℂ} {u' : ∀ i, κ i → ℂ → ℝ} {ν : ∀ i, Measure (Y i)}

/-- **The old sample and the field do not depend on the finer splitting.** -/
theorem glue_law {μ : Measure X} [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)] (h : Cls A F u B)
    (h' : ∀ i, Cut (ν i) (A' i) (F' i) (u' i) (u i) B) {N : Kernel X HField} (hN : Fk A F u N) {N' : Kernel (X × ∀ i, Y i) HField}
    (hN' : Fk (gA A A') (gF F F') (gu u') N') :
    ((μ.prod (Measure.infinitePi ν)) ⊗ₘ N').map (fun q => (q.1.1, q.2)) = μ ⊗ₘ N := by
  have := hN.mar
  have := hN'.mar
  have hg := glue_cls h fun i => (h' i).toCls
  have hm : ∀ x, Measurable (val A F u x) := fun x => h.mval.comp measurable_prodMk_left
  have hm' : ∀ p, Measurable (val (gA A A') (gF F F') (gu u') p) := fun x => hg.mval.comp measurable_prodMk_left
  have hms : Measurable fun q : (X × ∀ i, Y i) × HField => (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine pair_ext' fun Φ g hm1 hm2 => ?_
  have hme : Measurable fun q : X × HField => g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    (hm1.comp measurable_fst).mul ((P460.meas_exp Φ).comp measurable_snd)
  rw [integral_map hms.aemeasurable hme.aestronglyMeasurable, hN.char Φ hm1 hm2]
  refine (hN'.char Φ (g := fun x => g x.1) (hm1.comp measurable_fst) fun x => hm2 _).trans ?_
  have hi : Integrable (fun p : X × ∀ i, Y i => g p.1 * gc (rgn (gA A A') (gF F F') p) (val (gA A A') (gF F F') (gu u') p) Φ)
      (μ.prod (Measure.infinitePi ν)) :=
    Integrable.of_bound ((hm1.comp measurable_fst).mul (hg.mgc Φ)).aestronglyMeasurable (1 * 1) (ae_of_all _ fun p => by
      rw [norm_mul]; exact mul_le_mul (hm2 _) (norm_gc (hg.op p) (hg.sub p) _ _) (norm_nonneg _) zero_le_one)
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ y, g x * _ ∂Measure.infinitePi ν = _
  rw [integral_const_mul, glue_fib h hm h' hm']

end

/-- The character of the base is that of the head. -/
theorem base_gc {T : ℝ≥0} (h0 : 0 < T) {c : Curve} (hG : c ∈ Gc T) (h2 : Nice w1 c)
    (h3 : ∀ z ∈ H \ c.finiteTrace, ∃ i, c ∈ okw w1 i ∧ z ∈ V (kw w1 i c)) (Φ : HTest) :
    gc (rgn (bA T) (bF T) c) (val (bA T) (bF T) bu c) Φ = gCF (offTr (sg w1 T c)) (mc w1 (sg w1 T c)) Φ := by
  have h := base_cls T
  have h1 := base_reg h2.toWhole hG h3
  have h5 := measure_mono_null (head_sub h2.toWhole T) (vol_of_dim h2.dim)
  have h4 : ∀ z ∈ rgn (bA T) (bF T) c, val (bA T) (bF T) bu c z = mc w1 (sg w1 T c) z := fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨y, hy, rfl⟩ := hi.2
    rw [h.val_eq hi, (h.wk i c).iv_co hy, base_val h0 h2 hi.1 hy]
  unfold gCF gc
  rw [← h1]
  have : ∫ z in rgn (bA T) (bF T) c, val (bA T) (bF T) bu c z * Φ z = ∫ z, mc w1 (sg w1 T c) z * Φ z := by
    rw [← integral_indicator (h.op c).measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with z hz
    by_cases hz' : z ∈ rgn (bA T) (bF T) c
    · rw [indicator_of_mem hz', h4 z hz']
    · have h0 : Φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨Φ.tsupport_subset h, by
        by_contra hn
        exact hz' (h1 ▸ ⟨Φ.tsupport_subset h, hn⟩)⟩
      rw [indicator_of_notMem hz', h0, mul_zero]
  rw [this]

/-- **The head and the field.** -/
theorem head_law {T : ℝ≥0} (h0 : 0 < T) (hG : ∀ᵐ c ∂chordal 4 w1, c ∈ Gc T) {N : Kernel Curve HField} (hN : Fk (bA T) (bF T) bu N) :
    ((chordal 4 w1) ⊗ₘ N).map (fun q => (sg w1 T q.1, q.2)) = hdLaw w1 T := by
  have := hN.mar
  have hp : IsProbabilityMeasure (hdLaw w1 T) := hd_prob w1_legal
  refine pair_ext' fun Φ g hm1 hm2 => ?_
  have hme : Measurable fun q : Curve × HField => g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    (hm1.comp measurable_fst).mul ((P460.meas_exp Φ).comp measurable_snd)
  rw [integral_map meas_hd.aemeasurable hme.aestronglyMeasurable]
  refine (hN.char Φ (g := fun c => g (sg w1 T c)) (hm1.comp (meas_sg T)) fun x => hm2 _).trans ?_
  have hint : Integrable (fun q : Curve × HField => g q.1 * Complex.exp (Complex.I * (q.2 Φ : ℂ))) (hdLaw w1 T) :=
    Integrable.of_bound hme.aestronglyMeasurable (1 * 1) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul (hm2 _) (P460.norm_exp1 _) (norm_nonneg _) zero_le_one)
  conv_rhs => rw [← (hdLaw w1 T).disintegrate (hdLaw w1 T).condKernel]
  rw [Measure.integral_compProd (by rw [(hdLaw w1 T).disintegrate (hdLaw w1 T).condKernel]; exact hint)]
  have e : (hdLaw w1 T).fst = (chordal 4 w1).map (sg w1 T) := hd_fst w1_legal
  have hK : AEStronglyMeasurable (fun d => ∫ u, g d * Complex.exp (Complex.I * (u Φ : ℂ)) ∂(hdLaw w1 T).condKernel d) ((chordal 4 w1).map (sg w1 T)) :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := (hdLaw w1 T).condKernel) hme.stronglyMeasurable).aestronglyMeasurable
  rw [e, integral_map (meas_sg T).aemeasurable hK]
  refine integral_congr_ae ?_
  filter_upwards [hG, ae_nice w1_legal, kw_all w1_legal, head_char w1_legal h0] with c a1 a2 a3 a4
  rw [base_gc h0 a1 a2 a3 Φ, integral_const_mul, a4 Φ]

end CriticalFK.P464
