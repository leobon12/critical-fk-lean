import CriticalFK.P191Couple
import InteractingSLE.Foundations.Measure.Tightness
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Stable compactness: a countable family of tight sequences of random elements has one
subsequence along which every sequence converges stably, and the limit is sampled with one
further uniform variable. Nothing is asked of the probability space. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval BoundedContinuousFunction
namespace CriticalFK.P968

/-- Codes of a whole sequence. -/
abbrev Code := ℕ → ℕ → Bool

section
variable {Z : Type} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
  [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] [StandardBorelSpace E]

def code (X : ℕ → Z → E) (z : Z) : Code := fun j => MeasurableSpace.mapNatBool E (X j z)

omit [IsProbabilityMeasure P] [TopologicalSpace E] [BorelSpace E] [T2Space E]
  [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] in
theorem code_measurable {X : ℕ → Z → E} (hX : ∀ j, Measurable (X j)) : Measurable (code X) :=
  Measurable.of_eval fun j => (MeasurableSpace.measurable_mapNatBool E).comp (hX j)

omit [MeasurableSpace Z] [TopologicalSpace E] [BorelSpace E] [T2Space E]
  [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] in
/-- Every member of the sequence is read from the code. -/
theorem read_code [Nonempty E] (X : ℕ → Z → E) (j : ℕ) :
    ∃ g : Code → E, Measurable g ∧ ∀ z, X j z = g (code X z) := by
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool E) :=
    (MeasurableSpace.measurable_mapNatBool E).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool E)
  obtain ⟨g, hg, h⟩ := he.exists_measurable_extend (g := id) measurable_id fun _ => inferInstance
  exact ⟨fun c => g (c j), hg.comp (measurable_pi_apply j), fun z => (congrFun h (X j z)).symm⟩

/-- Stable convergence to a kernel sampled with a uniform variable, tested on L¹. -/
def StableTo (P : Measure Z) (X : ℕ → Z → E) (L : Z × I → E) : Prop :=
  ∀ (g : Z → ℝ) (f : E →ᵇ ℝ), Integrable g P →
    Tendsto (fun j => ∫ z, g z * f (X j z) ∂P) atTop
      (𝓝 (∫ w, g w.1 * f (L w) ∂(P.prod (volume : Measure I))))

theorem integrable_mul_bdd {A : Type} [MeasurableSpace A] {μ : Measure A} {g h : A → ℝ}
    (hg : Integrable g μ) (hh : Measurable h) {C : ℝ} (hC : ∀ a, |h a| ≤ C) :
    Integrable (fun a => g a * h a) μ :=
  hg.mul_bdd (c := C) hh.aestronglyMeasurable (Eventually.of_forall hC)

/-- An integral against a bounded function of the code sees the density only through a
function of the code. -/
theorem reduce_to_code {φ : Z → Code} (hφ : Measurable φ) {g : Z → ℝ} (hg : Integrable g P) :
    ∃ ψ : Code → ℝ, Integrable ψ (P.map φ) ∧ Measurable ψ ∧
      ∀ h : Code → ℝ, Measurable h → (∃ C, ∀ c, |h c| ≤ C) →
        ∫ z, g z * h (φ z) ∂P = ∫ z, ψ (φ z) * h (φ z) ∂P := by
  have hm := hφ.comap_le
  have hs : StronglyMeasurable[MeasurableSpace.comap φ inferInstance] (P[g|MeasurableSpace.comap φ inferInstance]) := stronglyMeasurable_condExp
  obtain ⟨ψ, hψ, he⟩ := hs.exists_eq_measurable_comp
  have he' : P[g|MeasurableSpace.comap φ inferInstance] = fun z => ψ (φ z) := he
  refine ⟨ψ, ?_, hψ.measurable, ?_⟩
  · rw [integrable_map_measure hψ.aestronglyMeasurable hφ.aemeasurable]
    change Integrable (fun z => ψ (φ z)) P
    rw [← he']
    exact integrable_condExp
  · rintro h hh ⟨C, hC⟩
    have h1 : StronglyMeasurable[MeasurableSpace.comap φ inferInstance] (fun z => h (φ z)) :=
      (hh.comp (comap_measurable φ)).stronglyMeasurable
    have h2 : Integrable (fun z => g z * h (φ z)) P :=
      integrable_mul_bdd hg (hh.comp hφ) fun z => hC _
    have h3 := condExp_mul_of_stronglyMeasurable_right (μ := P) (m := MeasurableSpace.comap φ inferInstance) h1 h2 hg
    rw [← integral_condExp hm]
    refine integral_congr_ae ?_
    filter_upwards [h3] with z hz
    have := congrFun he' z
    simp only [Pi.mul_apply] at hz
    exact hz.trans (by rw [this])

def codeLaw (P : Measure Z) [IsProbabilityMeasure P] (X : ℕ → Z → E) (hX : ∀ j, Measurable (X j)) (j : ℕ) :
    ProbabilityMeasure (E × Code) :=
  ⟨P.map fun z => (X j z, code X z), (Measure.isProbabilityMeasure_map_iff
    ((hX _).prodMk (code_measurable hX)).aemeasurable).2 inferInstance⟩

omit [T2Space E] [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] in
/-- Weak convergence of the joint laws with the code gives stable convergence. -/
theorem stable_of_weak [Nonempty E] {X : ℕ → Z → E} (hX : ∀ j, Measurable (X j)) (r : ℕ → ℕ)
    (Q : ProbabilityMeasure (E × Code))
    (hQ : Tendsto (fun j => codeLaw P X hX (r j)) atTop (𝓝 Q)) :
    ∃ L : Z × I → E, Measurable L ∧ StableTo P (fun j => X (r j)) L := by
  let φ := code X
  have hφ : Measurable φ := code_measurable hX
  have hj (j) : Measurable fun z => (X (r j) z, φ z) := (hX _).prodMk hφ
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ
  have hsnd : (Q : Measure (E × Code)).map Prod.snd = P.map φ := by
    have i1 : IsProbabilityMeasure ((Q : Measure (E × Code)).map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    have i2 : IsProbabilityMeasure (P.map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h := hw (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
    have h' (j) : ∫ x, (f.compContinuous ⟨Prod.snd, continuous_snd⟩) x
        ∂(P.map fun z => (X (r j) z, φ z)) = ∫ c, f c ∂(P.map φ) := by
      rw [integral_map (hj j).aemeasurable (BoundedContinuousFunction.continuous _).aestronglyMeasurable,
        integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable]
      rfl
    have h2 := tendsto_nhds_unique (h.congr h') tendsto_const_nhds
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    exact h2
  obtain ⟨k, hk, hkQ⟩ := P191.noise (Q := (Q : Measure (E × Code)))
  rw [hsnd] at hkQ
  let L : Z × I → E := fun w => k (φ w.1) w.2
  have hL : Measurable L := hk.comp ((hφ.comp measurable_fst).prodMk measurable_snd)
  have hbig : (P.prod (volume : Measure I)).map (fun w => (L w, φ w.1)) = Q := by
    have hkm : Measurable fun z : Code × I => (k z.1 z.2, z.1) := hk.prodMk measurable_fst
    have hp : Measurable (Prod.map φ id : Z × I → Code × I) := hφ.prodMap measurable_id
    rw [← hkQ, ← Measure.map_id (μ := (volume : Measure I)),
      Measure.map_prod_map _ _ hφ measurable_id, Measure.map_map hkm hp, Measure.map_id]
    rfl
  refine ⟨L, hL, fun g f hg => ?_⟩
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ e, |f e| ≤ C :=
    ⟨‖f‖ + 1, by positivity, fun e => (f.norm_coe_le_norm e).trans (by linarith)⟩
  obtain ⟨ψ, hψ, hψm, hred⟩ := reduce_to_code hφ hg
  have hleft (j) : ∫ z, g z * f (X (r j) z) ∂P = ∫ z, ψ (φ z) * f (X (r j) z) ∂P := by
    obtain ⟨q, hq, he⟩ := read_code X (r j)
    simpa only [he] using hred (fun c => f (q c)) (f.continuous.measurable.comp hq) ⟨C, fun c => hC _⟩
  have hFm : Measurable fun w : Code × I => f (k w.1 w.2) := f.continuous.measurable.comp hk
  have hin (z : Z) : Integrable (fun u : I => f (k (φ z) u)) volume :=
    Integrable.of_bound (hFm.comp measurable_prodMk_left).aestronglyMeasurable C
      (Eventually.of_forall fun u => hC _)
  have hright : ∫ w, g w.1 * f (L w) ∂(P.prod (volume : Measure I)) =
      ∫ w, ψ (φ w.1) * f (L w) ∂(P.prod (volume : Measure I)) := by
    have hψ' : Integrable (fun z => ψ (φ z)) P := hψ.comp_measurable hφ
    have hLf : Measurable fun w => f (L w) := f.continuous.measurable.comp hL
    rw [integral_prod _ (integrable_mul_bdd (hg.comp_fst _) hLf fun w => hC _),
      integral_prod _ (integrable_mul_bdd (hψ'.comp_fst _) hLf fun w => hC _)]
    simp only [integral_const_mul]
    refine hred (fun c => ∫ u : I, f (k c u)) ?_ ⟨C, fun c => ?_⟩
    · exact (hFm.stronglyMeasurable.integral_prod_right').measurable
    · have := norm_integral_le_of_norm_le_const (μ := (volume : Measure I))
        (f := fun u : I => f (k c u)) (Eventually.of_forall fun u => hC _)
      simpa using this
  simp only [hleft, hright]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have i2 : IsProbabilityMeasure (P.map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  obtain ⟨χ, hχ, hχi⟩ := hψ.exists_boundedContinuous_integral_sub_le (ε := ε / (4 * C)) (by positivity)
  have hdiff : Integrable (fun z => ψ (φ z) - χ (φ z)) P := (hψ.sub hχi).comp_measurable hφ
  have hχ' : ∫ z, |ψ (φ z) - χ (φ z)| ∂P ≤ ε / (4 * C) := by
    rwa [integral_map hφ.aemeasurable (by
      exact (hψm.sub χ.continuous.measurable).norm.aestronglyMeasurable)] at hχ
  let F : (E × Code) →ᵇ ℝ := (χ.compContinuous ⟨Prod.snd, continuous_snd⟩) *
    (f.compContinuous ⟨Prod.fst, continuous_fst⟩)
  have hF := hw F
  have hF1 (j) : ∫ x, F x ∂(P.map fun z => (X (r j) z, φ z)) =
      ∫ z, χ (φ z) * f (X (r j) z) ∂P := by
    rw [integral_map (hj j).aemeasurable F.continuous.aestronglyMeasurable]; rfl
  have hF2 : ∫ x, F x ∂(Q : Measure (E × Code)) =
      ∫ w, χ (φ w.1) * f (L w) ∂(P.prod (volume : Measure I)) := by
    rw [← hbig, integral_map (φ := fun w : Z × I => (L w, φ w.1)) (hL.prodMk (hφ.comp measurable_fst)).aemeasurable
      F.continuous.aestronglyMeasurable]; rfl
  replace hF := hF.congr hF1
  rw [hF2, Metric.tendsto_atTop] at hF
  obtain ⟨N, hN⟩ := hF (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have key {A : Type} [MeasurableSpace A] (μ : Measure A) (a b : A → ℝ) (h : A → ℝ)
      (ha : Integrable a μ) (hb : Integrable b μ) (hh : Measurable h) (hhC : ∀ x, |h x| ≤ C)
      (hab : ∫ x, |a x - b x| ∂μ ≤ ε / (4 * C)) :
      |∫ x, a x * h x ∂μ - ∫ x, b x * h x ∂μ| ≤ ε / 4 := by
    rw [← integral_sub (integrable_mul_bdd ha hh hhC) (integrable_mul_bdd hb hh hhC)]
    calc ‖∫ x, a x * h x - b x * h x ∂μ‖ ≤ ∫ x, |a x - b x| * C ∂μ := by
          refine norm_integral_le_of_norm_le (g := fun x => |a x - b x| * C)
            ((ha.sub hb).abs.mul_const C)
            (Eventually.of_forall fun x => ?_)
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hhC x) (abs_nonneg _)
      _ = (∫ x, |a x - b x| ∂μ) * C := integral_mul_const _ _
      _ ≤ ε / (4 * C) * C := mul_le_mul_of_nonneg_right hab hC0.le
      _ = ε / 4 := by field_simp
  have hψ' : Integrable (fun z => ψ (φ z)) P := hψ.comp_measurable hφ
  have hχi' : Integrable (fun z => χ (φ z)) P := hχi.comp_measurable hφ
  have k1 := key P _ _ (fun z => f (X (r n) z)) hψ' hχi' (f.continuous.measurable.comp (hX _))
    (fun z => hC _) hχ'
  have k2 := key (P.prod (volume : Measure I)) (fun w => ψ (φ w.1)) (fun w => χ (φ w.1))
    (fun w => f (L w)) (hψ'.comp_fst _) (hχi'.comp_fst _) (f.continuous.measurable.comp hL)
    (fun z => hC _) (by
      rw [integral_prod (fun w : Z × I => |ψ (φ w.1) - χ (φ w.1)|)
        ((hψ'.comp_fst _).sub (hχi'.comp_fst _)).abs]
      simpa using hχ')
  have k3 := hN n hn
  rw [Real.dist_eq] at k3 ⊢
  rw [abs_le] at k1 k2
  rw [abs_lt] at k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end

/-- **Stable compactness** of a countable family, one subsequence for all members. -/
theorem stable_diagonal {Z : Type} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
    {ι : Type} [Countable ι] {E : ι → Type} [∀ i, TopologicalSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, T2Space (E i)]
    [∀ i, SecondCountableTopology (E i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (X : ∀ i, ℕ → Z → E i) (hX : ∀ i j, Measurable (X i j))
    (ht : ∀ i, IsTightMeasureSet (range fun j => P.map (X i j))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ i, ∃ L : Z × I → E i, Measurable L ∧
      StableTo P (fun j => X i (r j)) L := by
  let ν (i : ι) (j : ℕ) : ProbabilityMeasure (E i × Code) := codeLaw P (X i) (hX i) j
  have hc : ∀ i, IsCompact (closure (range (ν i))) := by
    intro i
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hb⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (ht i)) ε hε
    refine ⟨K ×ˢ univ, hK.prod isCompact_univ, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine le_trans (le_of_eq ?_) (hb _ ⟨j, rfl⟩)
    have hKm := hK.isClosed.measurableSet
    change (P.map fun z => (X i j z, code (X i) z)) _ = _
    rw [Measure.map_apply ((hX i j).prodMk (code_measurable (hX i)))
      (hKm.prod MeasurableSet.univ).compl, Measure.map_apply (hX i j) hKm.compl]
    congr 1
    ext z
    simp
  have h1 (i : ι) : FirstCountableTopology (ProbabilityMeasure (E i × Code)) := by
    let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (E i × Code))
    infer_instance
  obtain ⟨μ, -, r, hr, hμ⟩ := (isCompact_univ_pi hc).tendsto_subseq
    (x := fun j i => ν i j) (fun j i _ => subset_closure (mem_range_self j))
  exact ⟨r, hr, fun i => stable_of_weak (hX i) r (μ i)
    ((continuous_apply i).continuousAt.tendsto.comp hμ)⟩

end CriticalFK.P968
