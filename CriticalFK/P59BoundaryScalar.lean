import CriticalFK.P59BoundaryLocalized
import CriticalFK.P59BoundaryCriticalIdentity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

lemma localized_critical_limit (hA : S32.C0_Masses)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (f : C(ℝ, ℝ)) (hf : NonnegTest K f)
    {L : Fld (S01.diskWindow z r) → ℝ}
    (hL : TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop L)
    (hzero : TendstoInMeasure (S01.diskLaw z r) (fun T => addMass 0 T f) atTop (fun _ => 0)) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun T => (ceiling K t₀ b).indicator (yMass b 0 T f)) atTop
      ((ceiling K t₀ b).indicator (fun h => 2 * L h)) := by
  have ht := (inMeasure_add (inMeasure_const_mul hL 2) (inMeasure_const_mul hzero (2 * b))).indicator
    (ceiling K t₀ b)
  simp only [mul_zero, add_zero] at ht
  refine TendstoInMeasure.congr' ?_ (ae_of_all _ fun _ => rfl) ht
  filter_upwards [eventually_ge_atTop t₀] with T hT
  filter_upwards [critical_identity hA ha hb hT f hf] with h hh
  by_cases hm : h ∈ ceiling K t₀ b
  · simp only [indicator_of_mem hm]
    exact (hh hm).symm
  · simp only [indicator_of_notMem hm]

lemma localized_joint_limit (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD : S32.D2_BadMass) {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (f : C(ℝ, ℝ)) (hf : NonnegTest K f)
    {L : Fld (S01.diskWindow z r) → ℝ}
    (hL : TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop L)
    (hzero : TendstoInMeasure (S01.diskLaw z r) (fun T => addMass 0 T f) atTop (fun _ => 0)) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => (ceiling K t₀ b).indicator (yMass b p.1 p.2 f)) criticalFilter
      ((ceiling K t₀ b).indicator (fun h => 2 * L h)) := by
  apply inMeasure_of_product (k := (atTop : Filter ℝ))
    (Z := fun T => (ceiling K t₀ b).indicator (yMass b 0 T f))
    ?_ (localized_critical_limit hA ha hb f hf hL hzero)
  have hc := (localized_joint_cauchy hA hC hD ha hb f hf).comp
    (tendsto_fst.prodMk (critical_time_tendsto.comp tendsto_snd))
  simpa only [Function.comp_def, indicator_sub, Pi.sub_apply] using hc

lemma localized_derivative_cauchy (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD : S32.D2_BadMass) {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (f : C(ℝ, ℝ)) (hf : NonnegTest K f)
    (hzero : TendstoInMeasure (S01.diskLaw z r) (fun T => addMass 0 T f) atTop (fun _ => 0)) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => (ceiling K t₀ b).indicator
        (fun h => derivMass p.1 f h - derivMass p.2 f h))
      (atTop ×ˢ atTop) (fun _ => 0) := by
  have hc := (localized_joint_cauchy hA hC hD ha hb f hf).comp
    ((critical_time_tendsto.comp tendsto_fst).prodMk (critical_time_tendsto.comp tendsto_snd))
  have hz := (inMeasure_const_mul (inMeasure_sub (hzero.comp tendsto_fst)
    (hzero.comp tendsto_snd)) (2 * b)).indicator (ceiling K t₀ b)
  have ht := inMeasure_const_mul (inMeasure_sub hc hz) (1 / 2)
  simp only [sub_self, mul_zero, indicator_zero] at ht
  refine TendstoInMeasure.congr' ?_ (ae_of_all _ fun _ => rfl) ht
  filter_upwards [(eventually_ge_atTop t₀).prod_mk (eventually_ge_atTop t₀)] with p hp
  filter_upwards [critical_identity hA ha hb hp.1 f hf,
    critical_identity hA ha hb hp.2 f hf] with h hh1 hh2
  by_cases hm : h ∈ ceiling K t₀ b
  · simp only [Function.comp_def, indicator_of_mem hm]
    rw [hh1 hm, hh2 hm]
    ring
  · simp only [Function.comp_def, indicator_of_notMem hm, sub_zero, mul_zero]

lemma derivative_cauchy (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD1 : S32.D1_Ceilings) (hD2 : S32.D2_BadMass) (hE0 : S32.E0_JointAdditiveZero)
    {z : ℝ} {r : ℝ} (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K)
    (hKD : K ⊆ edgeInterval z r) (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => fun h => derivMass p.1 f h - derivMass p.2 f h)
      (atTop ×ˢ atTop) (fun _ => 0) := by
  letI := diskLaw_probability z r
  obtain ⟨t₀, ha, hceil⟩ := hD1 z r hr K hK hKD
  have hzero := (hE0 z r hr K hK hKD f hf).comp critical_time_tendsto
  apply inMeasure_localize
  intro η hη
  have hcompl : Tendsto (fun b => 1 - S01.diskLaw z r (ceiling K t₀ b)) atTop (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ≥0∞)) atTop (𝓝 1)) hceil
      (Or.inl (by simp))
  obtain ⟨b, hb, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hcompl.eventually (gt_mem_nhds hη))).exists
  refine ⟨ceiling K t₀ b,
    fun p : ℝ × ℝ => (ceiling K t₀ b).indicator
      (fun h => derivMass p.1 f h - derivMass p.2 f h), ?_,
    localized_derivative_cauchy hA hC hD2 ha hb f hf hzero, ?_⟩
  · rw [measure_compl₀ (hA z r K t₀ ha b hb).1 (measure_ne_top _ _), measure_univ]
    exact hsmall.le
  · exact Eventually.of_forall fun p => ae_of_all _ fun h hh => by simp only [indicator_of_mem hh]

end CriticalFK.P59.Boundary
