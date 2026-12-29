import CriticalFK.P25JoWt
import CriticalFK.P25JoKer
import CriticalFK.P25Ker
import CriticalFK.P431Coupling

/-! P25, Jordan cells: the joint law of the first line of the tree and the field is the law of a line
and its field; so the first line is a function of the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open CriticalFK.P431 (trunk trunk_legal trunk_ready)
open scoped ENNReal Classical
namespace CriticalFK.P25

theorem wl0 : wl (0, 0) 0 1 = -1 := by unfold wl; norm_num
theorem wr0 : wr (0, 0) 0 1 = -1 := by unfold wr; norm_num

theorem neg2 : (-2 : ℝ) < -1 := by norm_num

/-- The character of the root splitting. -/
theorem root_char (Φ : HTest) : ∀ᵐ c ∂ln (-1) (-1),
    gc ((std (0, 0) 0 1).reg c) ((std (0, 0) 0 1).M c) Φ = gCF (offTr c) (mn (-1) (-1) c) Φ := by
  filter_upwards [kd_reg neg2 neg2, (mn_spec neg2 neg2).2.1, ln_vol neg2 neg2] with c e hv h0
  have e1 : (std (0, 0) 0 1).reg c = (offTr c : Set ℂ) := by
    have : (std (0, 0) 0 1).reg c = ⋃ i, ⋃ _ : c ∈ oks (-1) (-1) i, V (kd (-1) (-1) i c) := by
      show (⋃ i, ⋃ _ : c ∈ oks (wl (0, 0) 0 1) (wr (0, 0) 0 1) i,
        V (kd (wl (0, 0) 0 1) (wr (0, 0) 0 1) i c)) = _
      rw [wl0, wr0]
    rw [this]; exact e
  have e2 : (std (0, 0) 0 1).M c = fun z => 0 + 1 * mn (-1) (-1) c z := by
    funext z
    show 0 + 1 * mn (wl (0, 0) 0 1) (wr (0, 0) 0 1) c z = _
    rw [wl0, wr0]
  rw [e1, e2]
  set C := max (max |pL (-1) .left| |pL (-1) .right|) (max |pR (-1) .left| |pR (-1) .right|) with hC
  have hb : ∀ t, |pL (-1) t| ≤ C ∧ |pR (-1) t| ≤ C := fun t => by
    rcases t with _ | _
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  rw [gc_affine (offTr_sub c) (C := C) ?_ ((mn_spec neg2 neg2).1 c) (fun z hz => ?_) 0 (Or.inl rfl) Φ]
  · simp
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzH
    exact ⟨hzH, fun h => hz ⟨hzH, h⟩⟩
  · have hz' : z ∈ (⋃ i, ⋃ _ : c ∈ oks (-1) (-1) i, V (kd (-1) (-1) i c)) := by rw [e]; exact hz
    simp only [mem_iUnion] at hz'
    obtain ⟨i, hi, w, hw, rfl⟩ := hz'
    rw [kd_eq hi, hv _ hi.1.1 w hw, abs_le]
    exact two_mem hw (abs_le.1 (hb _).1) (abs_le.1 (hb _).2)

/-- Finite laws of pairs with the same weighted characters agree. -/
theorem pair_ext {μ ν : Measure (Curve × HField)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ S : Set Curve, MeasurableSet S → ∀ Φ : HTest,
      ∫ q in S ×ˢ (univ : Set HField), Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂μ =
        ∫ q in S ×ˢ (univ : Set HField), Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂ν) : μ = ν := by
  refine Measure.ext_prod fun {S K} hS hK => ?_
  have hm : ∀ ρ : Measure (Curve × HField), (ρ.restrict (S ×ˢ univ)).map Prod.snd K = ρ (S ×ˢ K) := fun ρ => by
    rw [Measure.map_apply measurable_snd hK, Measure.restrict_apply (measurable_snd hK)]
    congr 1; ext q; simp [and_comm]
  rw [← hm μ, ← hm ν]
  have hc : ∀ Φ : HTest, Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) := fun Φ =>
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (LQGMetric.measurable_distOn_apply Φ)))
  have e : (μ.restrict (S ×ˢ univ)).map Prod.snd = (ν.restrict (S ×ˢ univ)).map Prod.snd := by
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun k => ?_
    rw [integral_map measurable_snd.aemeasurable (hc _).aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable (hc _).aestronglyMeasurable]
    exact h S hS _
  rw [e]

variable {T : Tr} {B : ℝ} {A : Set Nd}

/-- **The joint law of the first line and the field.** -/
theorem joint (h : T.Ok B) (hA : [] ∈ A) (hS : T.S [] = std (0, 0) 0 1)
    (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0) {D : Om → Set ℂ} {m : Om → ℂ → ℝ}
    (hexp : ∀ ω Φ, Complex.exp (∑' ν, T.term Φ A ω ν) = gc (D ω) (m ω) Φ)
    (N : Kernel Om HField) [IsMarkovKernel N]
    (hN : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω = gc (D ω) (m ω) Φ) :
    (T.P ⊗ₘ N).map (fun q => (q.1 [], q.2)) = paired 4 trunk := by
  have hP := h.prob
  have hw := trunk_ready
  have hpp : IsProbabilityMeasure (paired 4 trunk) := N4_5K.isProb_paired ord4 hw
  have hlaw : (T.S []).law = ln (-1) (-1) := by
    rw [hS]; show ln (wl (0, 0) 0 1) (wr (0, 0) 0 1) = _
    rw [wl0, wr0]
  have hf : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hc : ∀ Φ : HTest, Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) := fun Φ =>
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (LQGMetric.measurable_distOn_apply Φ)))
  have hb : ∀ (Φ : HTest) (u : HField), ‖Complex.exp (Complex.I * (u Φ : ℂ))‖ ≤ 1 := fun Φ u => by
    rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  refine pair_ext fun S hSm Φ => ?_
  have hc1 : Measurable fun q : Curve × HField => Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    (hc Φ).comp measurable_snd
  have hc2 : Measurable fun q : Om × HField => Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    (hc Φ).comp measurable_snd
  set g : Curve → ℂ := S.indicator fun _ => 1 with hg
  have hgm : Measurable g := measurable_const.indicator hSm
  have hg1 : ∀ c, ‖g c‖ ≤ 1 := fun c => by
    by_cases hcS : c ∈ S
    · rw [hg, indicator_of_mem hcS]; simp
    · rw [hg, indicator_of_notMem hcS]; simp
  -- the tree
  have h1 : ∫ q in S ×ˢ (univ : Set HField), Complex.exp (Complex.I * (q.2 Φ : ℂ))
      ∂((T.P ⊗ₘ N).map fun q => (q.1 [], q.2)) =
      ∫ c, g c * gc ((T.S []).reg c) ((T.S []).M c) Φ ∂(T.S []).law := by
    rw [setIntegral_map (hSm.prod MeasurableSet.univ) hc1.aestronglyMeasurable
      hf.aemeasurable, ← h.lim_wt Φ hgm hg1 hA hfull]
    have e : (fun q : Om × HField => (q.1 [], q.2)) ⁻¹' (S ×ˢ univ) =
        ((fun ω : Om => ω []) ⁻¹' S) ×ˢ (univ : Set HField) := by ext q; simp
    rw [e]
    have hS' : MeasurableSet ((fun ω : Om => ω []) ⁻¹' S) := measurable_pi_apply _ hSm
    rw [show (∫ q in ((fun ω : Om => ω []) ⁻¹' S) ×ˢ (univ : Set HField),
        Complex.exp (Complex.I * (((q.1 [], q.2) : Curve × HField).2 Φ : ℂ)) ∂(T.P ⊗ₘ N)) = _ from
      Measure.setIntegral_compProd hS' MeasurableSet.univ
        (Integrable.of_bound hc2.aestronglyMeasurable 1
          (ae_of_all _ fun q => hb Φ q.2)).integrableOn]
    rw [← integral_indicator hS']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show indicator _ _ ω = g (ω []) * Complex.exp (∑' ν, T.term Φ A ω ν)
    by_cases hω : ω [] ∈ S
    · rw [indicator_of_mem (show ω ∈ (fun ω : Om => ω []) ⁻¹' S from hω), hg, indicator_of_mem hω, one_mul,
        hexp, ← hN, Measure.restrict_univ]
    · rw [indicator_of_notMem (show ω ∉ (fun ω : Om => ω []) ⁻¹' S from hω), hg, indicator_of_notMem hω, zero_mul]
  -- the pair
  have hfst : (paired 4 trunk).fst = ln (-1) (-1) := N4_5ZT.paired_fst ord4.1 hw.1
  have hdis := (paired 4 trunk).disintegrate (paired 4 trunk).condKernel
  rw [hfst] at hdis
  have := ln_prob neg2 neg2
  have h2 : ∫ q in S ×ˢ (univ : Set HField), Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂paired 4 trunk =
      ∫ c, g c * gCF (offTr c) (mn (-1) (-1) c) Φ ∂ln (-1) (-1) := by
    conv_lhs => rw [← hdis]
    rw [Measure.setIntegral_compProd hSm MeasurableSet.univ
        (Integrable.of_bound hc1.aestronglyMeasurable 1
          (ae_of_all _ fun q => hb Φ q.2)).integrableOn, ← integral_indicator hSm]
    refine integral_congr_ae ?_
    filter_upwards [ker_char neg2 neg2 Φ] with c h3
    by_cases hcS : c ∈ S
    · rw [indicator_of_mem hcS, hg, indicator_of_mem hcS, one_mul, Measure.restrict_univ]; exact h3
    · rw [indicator_of_notMem hcS, hg, indicator_of_notMem hcS, zero_mul]
  rw [h1, h2, hlaw]
  refine integral_congr_ae ?_
  filter_upwards [root_char Φ] with c h3
  rw [hS, h3]

end CriticalFK.P25
