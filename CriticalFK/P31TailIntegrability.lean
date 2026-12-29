import CriticalFK.P31TailCharacteristic
import CriticalFK.P31TransportBounds
import CriticalFK.P31PoissonFinite

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma poisson_integrable_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {M : Measure JumpSpace} [SigmaFinite M]
    (hN : MoT.Lev.IsPoisson N M P) {A : Set JumpSpace} (hA : MeasurableSet A)
    (hfin : M A ≠ ⊤) {f : JumpSpace → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂P, IntegrableOn f A (N ω) := by
  filter_upwards [poisson_finite_sum hN hA hfin hf.norm.ennreal_ofReal
    (fun _ => ENNReal.ofReal_ne_top)] with ω hω
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact hω.lt_top

lemma poisson_tail_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c ε : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun z : JumpSpace => 1 + |z.2|)
      (Ioc 0 T ×ˢ {x : ℝ | ε < |x|}) (N ω) := by
  apply poisson_integrable_on hN
    (measurableSet_Ioc.prod (measurableSet_lt measurable_const measurable_abs)) _ (by fun_prop)
  rw [intensity, Measure.prod_prod, MoT.Pf.S27_F1.leb_Ioc, levy_tail_mass hc r skew hε]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

lemma levy_abs_level_zero (c r δ : ℝ) (skew : Bool) :
    levyMeasure c r skew {x : ℝ | |x| = δ} = 0 := by
  apply (withDensity_absolutelyContinuous volume (fun x => ENNReal.ofReal (levyDensity c r skew x)))
  apply measure_mono_null (show {x : ℝ | |x| = δ} ⊆ {δ} ∪ {-δ} from ?_)
  · exact measure_union_null (measure_singleton δ) (measure_singleton (-δ))
  · intro x hx
    rcases le_total 0 x with hx0 | hx0
    · left
      simpa only [mem_setOf_eq, mem_singleton_iff, abs_of_nonneg hx0] using hx
    · right
      change x = -δ
      have h : -x = δ := by simpa only [mem_setOf_eq, abs_of_nonpos hx0] using hx
      linarith

lemma poisson_no_abs_level {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c r δ : ℝ} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂N ω, |z.2| ≠ δ := by
  have hz := poisson_zero_on hN hm
    (MeasurableSet.univ.prod (measurableSet_eq_fun measurable_abs measurable_const))
    (show intensity c r skew (univ ×ˢ {x : ℝ | |x| = δ}) = 0 by
      rw [intensity, Measure.prod_prod, levy_abs_level_zero, mul_zero])
  filter_upwards [hz] with ω hω
  rw [ae_iff]
  have he : {z : JumpSpace | |z.2| = δ} = univ ×ˢ {x : ℝ | |x| = δ} := by ext z; simp
  simpa only [not_not, he] using hω

lemma poissonSum_eq_integral {ν : Measure JumpSpace} {f : JumpSpace → ℝ}
    (hf : Integrable f ν) : poissonSum f ν = ∫ z, f z ∂ν :=
  (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm

lemma cutoffSum_eq_tail_poissonSum (ν : Measure JumpSpace) (δ : ℝ) (t : ℝ≥0) :
    cutoffSum ν δ t = poissonSum (fun z => tailMark δ z.2) (ν.restrict (Ioc 0 t ×ˢ univ)) := by
  rw [← tail_poissonSum]
  unfold poissonSum tailMark
  congr 1
  · rw [← lintegral_indicator (measurableSet_Ioc.prod (measurableSet_lt measurable_const measurable_abs)),
      ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    apply congrArg ENNReal.toReal
    apply lintegral_congr
    intro z
    by_cases ht : z.1 ∈ Ioc 0 t <;> by_cases hx : z.2 ∈ {x : ℝ | δ < |x|} <;> simp [ht, hx]
  · rw [← lintegral_indicator (measurableSet_Ioc.prod (measurableSet_lt measurable_const measurable_abs)),
      ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    apply congrArg ENNReal.toReal
    apply lintegral_congr
    intro z
    by_cases ht : z.1 ∈ Ioc 0 t <;> by_cases hx : z.2 ∈ {x : ℝ | δ < |x|} <;> simp [ht, hx]

lemma transported_cutoffSum (ν : Measure JumpSpace) (r : ℝ) (skew : Bool) (δ : ℝ) (t : ℝ≥0) :
    cutoffSum (transportAtoms r skew ν) δ t =
      poissonSum (fun z => tailMark δ (transportSize r skew z.2)) (ν.restrict (Ioc 0 t ×ˢ univ)) := by
  rw [cutoffSum_eq_tail_poissonSum]
  have hφ : Measurable (fun z : JumpSpace => (z.1, transportSize r skew z.2)) :=
    measurable_fst.prodMk ((measurable_transportSize r skew).comp measurable_snd)
  have hs : (fun z : JumpSpace => (z.1, transportSize r skew z.2)) ⁻¹' (Ioc 0 t ×ˢ univ) =
      Ioc 0 t ×ˢ univ := by ext z; simp
  unfold transportAtoms
  rw [Measure.restrict_map hφ (measurableSet_Ioc.prod MeasurableSet.univ), hs]
  unfold poissonSum
  dsimp only
  rw [lintegral_map (show Measurable (fun z : JumpSpace => ENNReal.ofReal (tailMark δ z.2)) from
      ((measurable_tailMark δ).comp measurable_snd).ennreal_ofReal) hφ,
    lintegral_map (show Measurable (fun z : JumpSpace => ENNReal.ofReal (-tailMark δ z.2)) from
      ((measurable_tailMark δ).comp measurable_snd).neg.ennreal_ofReal) hφ]

end CriticalFK.P31
