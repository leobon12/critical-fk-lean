import CriticalFK.P62SelectorBasic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 MoT.S03A2

theorem local_aemeasurable {U : Window} {μ : Measure ℂ} (hμ : μ (points U)ᶜ = 0)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) : AEMeasurable w μ := by
  have hr : μ.restrict (points U) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ)
  rw [← hr]
  exact hw.aemeasurable U.isOpen.measurableSet

theorem weighted_integral {U : Window} {μ : Measure ℂ} (hμ : μ (points U)ᶜ = 0)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) (hw0 : ∀ x, 0 ≤ w x) (f : ℂ → ℝ) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) = ∫ x, w x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (local_aemeasurable hμ hw).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [ENNReal.toReal_ofReal (hw0 x)])

theorem weighted_local {U : Window} {μ : Measure ℂ} (hμ : LocalMeasure U μ)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) :
    LocalMeasure U (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
  refine ⟨withDensity_absolutelyContinuous _ _ hμ.1, fun K hK hKU => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKU)
  rw [withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono measurable_const fun x hx =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.2 K hK hKU)

theorem exp_uniform {U : Window} {w : ℂ → ℝ} (hw : ContinuousOn w (points U))
    {γ : ℕ → ℝ} {c : ℝ} (hγ : Tendsto γ atTop (𝓝 c))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |Real.exp (γ n * w x) - Real.exp (c * w x)| < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun p : ℝ × K => Real.exp (p.1 * w p.2)) :=
    (continuous_fst.mul ((hw.mono hKU).restrict.comp continuous_snd)).rexp
  have ht := Continuous.tendstoUniformly (fun t : ℝ => fun x : K => Real.exp (t * w x)) hc c
  have he := (Metric.tendstoUniformly_iff.1 ht) ε hε
  filter_upwards [hγ.eventually he] with n hn x hx
  simpa only [Real.dist_eq, abs_sub_comm] using hn ⟨x, hx⟩

theorem weighted_test_tendsto {U : Window} {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (H : Vg (points U) m μ) (hm : ∀ n, LocalMeasure U (m n))
    {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) {γ : ℕ → ℝ} {c : ℝ}
    (hγ : Tendsto γ atTop (𝓝 c)) {f : C(ℂ, ℝ)} (hf : TestIn U f) :
    Tendsto (fun n => ∫ x, Real.exp (γ n * w x) * f x ∂m n) atTop
      (𝓝 (∫ x, Real.exp (c * w x) * f x ∂μ)) := by
  have hc (t : ℝ) : ContinuousOn (fun x => Real.exp (t * w x)) (points U) :=
    (continuousOn_const.mul hw).rexp
  have hfc (t : ℝ) : Continuous (fun x => Real.exp (t * w x) * f x) :=
    continuous_mul_supp f.continuous U.isOpen hf.2 (hc t)
  have hfs (t : ℝ) : tsupport (fun x => Real.exp (t * w x) * f x) ⊆ tsupport f :=
    tsupport_mul_subset_right
  have hfi (n : ℕ) (t : ℝ) : Integrable (fun x => Real.exp (t * w x) * f x) (m n) :=
    integrable_cc (hfc t) hf.1.mul_left (hfs t) ((hm n).2 _ hf.1 hf.2)
  have hF := H.2.2 _ (hfc c) hf.1.mul_left ((hfs c).trans hf.2)
  have has : tsupport (fun x => |f x|) ⊆ tsupport f :=
    closure_mono fun x hx => by simpa using hx
  have hac : HasCompactSupport (fun x => |f x|) :=
    hf.1.of_isClosed_subset (isClosed_tsupport _) has
  have hA := H.2.2 _ f.continuous.abs hac (has.trans hf.2)
  let A := ∫ x, |f x| ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  have hz : Tendsto (fun n => (∫ x, Real.exp (γ n * w x) * f x ∂m n) -
      ∫ x, Real.exp (c * w x) * f x ∂m n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := ε / (2 * (A + 1))
    have hδ : 0 < δ := by positivity
    filter_upwards [exp_uniform hw hγ hf.1 hf.2 δ hδ,
      hA.eventually (gt_mem_nhds (lt_add_one A))] with n hn hAn
    rw [dist_zero_right, ← integral_sub (hfi n (γ n)) (hfi n c)]
    have hai : Integrable (fun x => |f x|) (m n) :=
      (integrable_test (hm n) hf).abs
    have hb : ∀ x, ‖Real.exp (γ n * w x) * f x - Real.exp (c * w x) * f x‖ ≤ δ * |f x| := by
      intro x
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : x ∈ tsupport f
      · exact mul_le_mul_of_nonneg_right (hn x hx).le (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, mul_zero, mul_zero]
    refine (norm_integral_le_of_norm_le (hai.const_mul δ) (ae_of_all _ hb)).trans_lt ?_
    rw [integral_const_mul]
    calc
      δ * ∫ x, |f x| ∂m n ≤ δ * (A + 1) := mul_le_mul_of_nonneg_left hAn.le hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp
      _ < ε := half_lt_self hε
  simpa only [zero_add, sub_add_cancel] using hz.add hF

theorem vague_exp {U : Window} {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (H : Vg (points U) m μ) (hm : ∀ n, LocalMeasure U (m n))
    {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) {γ : ℕ → ℝ} {c : ℝ}
    (hγ : Tendsto γ atTop (𝓝 c)) :
    Vg (points U) (fun n => (m n).withDensity (fun x => ENNReal.ofReal (Real.exp (γ n * w x))))
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (c * w x)))) := by
  have hc (t : ℝ) : ContinuousOn (fun x => Real.exp (t * w x)) (points U) :=
    (continuousOn_const.mul hw).rexp
  have hl := weighted_local (U := U) ⟨H.1, H.2.1⟩ (hc c)
  refine ⟨hl.1, hl.2, fun f hfc hfs hfU => ?_⟩
  simp only [weighted_integral (U := U) (hm _).1 (hc _) (fun x => (Real.exp_pos _).le),
    weighted_integral (U := U) H.1 (hc c) (fun x => (Real.exp_pos _).le)]
  exact weighted_test_tendsto H hm hw hγ (f := ⟨f, hfc⟩) ⟨hfs, hfU⟩

end CriticalFK.P62
