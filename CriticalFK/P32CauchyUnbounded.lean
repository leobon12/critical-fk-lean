import CriticalFK.P32CauchyScaling

/-! Scale invariance rules out a finite lower bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRegularity
open MoT.Lev MoT.Pf.S27_F3

def boundedBy (a : ℝ) : Set (ℝ≥0 → ℝ) :=
  {x | ∀ n : ℕ, -a ≤ x (TopologicalSpace.denseSeq ℝ≥0 n)}

lemma measurableSet_boundedBy (a : ℝ) : MeasurableSet (boundedBy a) := by
  have he : boundedBy a = ⋂ n : ℕ, {x : ℝ≥0 → ℝ | -a ≤ x (TopologicalSpace.denseSeq ℝ≥0 n)} := by
    ext x
    simp [boundedBy]
  rw [he]
  exact .iInter fun n => measurableSet_le measurable_const (measurable_pi_apply _)

lemma boundedBy_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a : ℝ) :
    x ∈ boundedBy a ↔ ∀ t, -a ≤ x t := by
  refine ⟨fun h t => ?_, fun h n => h _⟩
  by_contra hno
  have ht : x t < -a := not_le.1 hno
  have hh := (hx.isRightContinuous t).tendsto.eventually (gt_mem_nhds ht)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 hh
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 hu)
  exact (not_lt_of_ge (h n)) (hsub hn)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma measure_bounded_scale (hX : IsLevy X P)
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (a : ℝ) {c : ℝ≥0} (hc : 0 < c) :
    P {ω | path X ω ∈ boundedBy a} = P {ω | path X ω ∈ boundedBy (a / c)} := by
  change P (path X ⁻¹' boundedBy a) = P (path X ⁻¹' boundedBy (a / c))
  rw [← (scale_ident hX hLaw hc).measure_mem_eq (measurableSet_boundedBy a)]
  apply measure_congr
  filter_upwards [hX.cadlag] with ω hx
  apply propext
  change (fun t => (c : ℝ) * path X ω (c⁻¹ * t)) ∈ boundedBy a ↔
    path X ω ∈ boundedBy (a / c)
  rw [boundedBy_iff (cadlag_rescale hx c (inv_pos.2 hc)), boundedBy_iff hx]
  constructor
  · intro hh t
    have ht := hh (c * t)
    rw [inv_mul_cancel_left₀ hc.ne'] at ht
    simpa only [neg_div] using
      (div_le_iff₀' (show (0 : ℝ) < c from hc)).2 ht
  · intro hh t
    have ht := mul_le_mul_of_nonneg_left (hh (c⁻¹ * t)) (show (0 : ℝ) ≤ c from c.2)
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp at ht ⊢
    exact ht

lemma measure_bounded_zero (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    {a : ℝ} (ha : 0 < a) : P {ω | path X ω ∈ boundedBy a} = 0 := by
  let E : ℕ → Set Ω := fun n => {ω | path X ω ∈ boundedBy (1 / ((n : ℝ) + 1))}
  have hE : ∀ n, MeasurableSet (E n) :=
    fun n => (Measurable.of_eval hm) (measurableSet_boundedBy _)
  have he : ∀ n, P {ω | path X ω ∈ boundedBy a} = P (E n) := by
    intro n
    let c : ℝ≥0 := ⟨a * ((n : ℝ) + 1), by positivity⟩
    have hc : 0 < c := by change 0 < a * ((n : ℝ) + 1); positivity
    have hh := measure_bounded_scale hX hLaw a hc
    have he : a / (c : ℝ) = 1 / ((n : ℝ) + 1) := by
      change a / (a * ((n : ℝ) + 1)) = _
      field_simp
    rwa [he] at hh
  have hle := le_measure_frequently (E := E) (fun n => (hE n).nullMeasurableSet)
    (fun n => (he n).le)
  have hzero : P (⋂ n : ℕ, ⋃ k ≥ n, E k) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hX.cadlag, ae_falls hX hm hLaw] with ω hx hfall hω
    obtain ⟨t, -, ht⟩ := hfall 1 one_pos
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (neg_pos.2 ht)))
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hω N)
    obtain ⟨hkN, hk⟩ := mem_iUnion.1 hk
    have ht' := (boundedBy_iff hx _).1 hk t
    have hh := hN k hkN
    dsimp only [path] at ht'
    linarith
  exact le_antisymm (hle.trans_eq hzero) zero_le

lemma unbounded_below (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, ¬ BddBelow (range (path X ω)) := by
  have hh : ∀ n : ℕ, ∀ᵐ ω ∂P, path X ω ∉ boundedBy (n + 1) :=
    fun n => measure_eq_zero_iff_ae_notMem.1 (measure_bounded_zero hX hm hLaw (by positivity))
  filter_upwards [ae_all_iff.2 hh] with ω hh ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-C)
  exact hh n fun k => by
    have hv := hC (mem_range_self (f := path X ω) (TopologicalSpace.denseSeq ℝ≥0 k))
    linarith

#print axioms unbounded_below
end CriticalFK.P32.CauchyRegularity
