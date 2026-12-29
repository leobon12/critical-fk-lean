import CriticalFK.P356Density

/-! From convergence on waves to convergence on all square integrable functions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P356

/-- Bounded functionals which converge on a set with dense span converge everywhere. -/
theorem lim_of_dense {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {F : ι → E →L[ℝ] ℝ} {G : E →L[ℝ] ℝ} {C : ℝ} (hF : ∀ i, ‖F i‖ ≤ C) {A : Set E}
    (hA : (Submodule.span ℝ A).topologicalClosure = ⊤)
    (h : ∀ a ∈ A, Tendsto (fun i => F i a) l (𝓝 (G a))) (f : E) :
    Tendsto (fun i => F i f) l (𝓝 (G f)) := by
  have hs : ∀ a ∈ Submodule.span ℝ A, Tendsto (fun i => F i a) l (𝓝 (G a)) := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul, smul_eq_mul] using hx.const_mul c
  have hK : 0 < |C| + ‖G‖ + 1 := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf : f ∈ closure (Submodule.span ℝ A : Set E) := by
    rw [← Submodule.topologicalClosure_coe, hA]; trivial
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hf (ε / (2 * (|C| + ‖G‖ + 1))) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 (hs a ha)) (ε / 2) (by positivity)] with i hi
  have h1 : ‖F i (f - a)‖ ≤ |C| * ‖f - a‖ :=
    ((F i).le_opNorm _).trans (by gcongr; exact (hF i).trans (le_abs_self C))
  have h2 := G.le_opNorm (f - a)
  rw [dist_eq_norm] at hd
  have h3 : (|C| + ‖G‖ + 1) * ‖f - a‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hd
    linarith
  rw [Real.dist_eq] at hi ⊢
  rw [map_sub, Real.norm_eq_abs] at h1 h2
  have h4 : F i f - G f = (F i f - F i a) + (F i a - G a) - (G f - G a) := by ring
  rw [h4]
  have h5 := norm_nonneg (f - a)
  calc _ ≤ |F i f - F i a| + |F i a - G a| + |G f - G a| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ < ε := by nlinarith

variable {U : Window} {μ : Measure (Fld U)} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- Composition with a measure preserving map. -/
def pullLp (X : Ω → Fld U) (hX : MeasurePreserving X Q μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 Q :=
  Lp.compMeasurePreservingₗᵢ ℝ X hX

theorem inner_pull {X Y : Ω → Fld U} (hX : MeasurePreserving X Q μ) (hY : MeasurePreserving Y Q μ)
    {u v : Fld U → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    inner ℝ (pullLp X hX (hu.toLp u)) (pullLp Y hY (hv.toLp v)) = ∫ ω, u (X ω) * v (Y ω) ∂Q := by
  rw [L2.inner_def]
  have h1 : (pullLp X hX (hu.toLp u) : Ω → ℝ) =ᵐ[Q] fun ω => u (X ω) :=
    (Lp.coeFn_compMeasurePreserving _ hX).trans (hX.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp)
  have h2 : (pullLp Y hY (hv.toLp v) : Ω → ℝ) =ᵐ[Q] fun ω => v (Y ω) :=
    (Lp.coeFn_compMeasurePreserving _ hY).trans (hY.quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp)
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with ω a b
  rw [a, b]
  simp [mul_comm]

/-- The mean as a functional. -/
def meanLp (μ : Measure (Fld U)) [IsProbabilityMeasure μ] : Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_const (1 : ℝ)).toLp (fun _ : Fld U => (1 : ℝ)))

theorem meanLp_apply {u : Fld U → ℝ} (hu : MemLp u 2 μ) : meanLp μ (hu.toLp u) = ∫ h, u h ∂μ := by
  rw [meanLp, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := μ) (p := 2), hu.coeFn_toLp] with h a b
  rw [a, b]
  simp

/-- **Decorrelation with fixed marginals.** -/
theorem decor {ι : Type*} {l : Filter ι} {X Y : ι → Ω → Fld U}
    (hX : ∀ i, MeasurePreserving (X i) Q μ) (hY : ∀ i, MeasurePreserving (Y i) Q μ)
    (hw : ∀ (φ ψ : Test U) (a b : ℝ), Tendsto
      (fun i => ∫ ω, wave φ a (X i ω) * wave ψ b (Y i ω) ∂Q) l
      (𝓝 ((∫ h, wave φ a h ∂μ) * ∫ h, wave ψ b h ∂μ)))
    {u v : Fld U → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Tendsto (fun i => ∫ ω, u (X i ω) * v (Y i ω) ∂Q) l
      (𝓝 ((∫ h, u h ∂μ) * ∫ h, v h ∂μ)) := by
  let B : ι → Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] ℝ := fun i f =>
    (innerSL ℝ (pullLp (X i) (hX i) f)).comp (pullLp (Y i) (hY i)).toContinuousLinearMap
  let B' : ι → Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] ℝ := fun i g =>
    (innerSL ℝ (pullLp (Y i) (hY i) g)).comp (pullLp (X i) (hX i)).toContinuousLinearMap
  have eB : ∀ i f g, B i f g =
      inner ℝ (pullLp (X i) (hX i) f) (pullLp (Y i) (hY i) g) := fun _ _ _ => rfl
  have eB' : ∀ i g f, B' i g f =
      inner ℝ (pullLp (Y i) (hY i) g) (pullLp (X i) (hX i) f) := fun _ _ _ => rfl
  have hB : ∀ i f, ‖B i f‖ ≤ ‖f‖ := fun i f => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
    rw [eB]
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  have hB' : ∀ i g, ‖B' i g‖ ≤ ‖g‖ := fun i g => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    rw [eB']
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  have hsymm : ∀ i f g, B' i g f = B i f g := fun i f g => by
    rw [eB, eB', real_inner_comm]
  have h1 : ∀ (p : Test U × ℝ) (f : Lp ℝ 2 μ), Tendsto (fun i => B' i (waveLp μ p) f) l
      (𝓝 ((meanLp μ (waveLp μ p) • meanLp μ) f)) := by
    intro p f
    refine lim_of_dense (fun i => hB' i _) waves_dense ?_ f
    rintro _ ⟨r, rfl⟩
    have h2 := hw r.1 p.1 r.2 p.2
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hsymm]
    rw [waveLp, waveLp, meanLp_apply, meanLp_apply, mul_comm]
    exact h2.congr fun i => (inner_pull (hX i) (hY i) _ _).symm
  have h3 : ∀ f g : Lp ℝ 2 μ, Tendsto (fun i => B i f g) l (𝓝 ((meanLp μ f • meanLp μ) g)) := by
    intro f g
    refine lim_of_dense (fun i => hB i _) waves_dense ?_ g
    rintro _ ⟨p, rfl⟩
    have h2 := h1 p f
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hsymm] at h2 ⊢
    rwa [mul_comm] at h2
  have h4 := h3 (hu.toLp u) (hv.toLp v)
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at h4
  rw [meanLp_apply, meanLp_apply] at h4
  exact h4.congr fun i => inner_pull (hX i) (hY i) _ _

end CriticalFK.P356
