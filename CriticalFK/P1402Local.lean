import CriticalFK.P1402Soft

/-! P1402: from single keys to L¹ of the reference on a tube. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1402
open P1299

variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- Near every point of U and on every tube the mass m is ρ(S,Z) times the weight,
up to a small factor, for all keys which are allowed. -/
def Near (s : X → ι → ℝ) (ok : ℕ → A → Prop) (pair : ℕ → A → X × (ι → ℝ)) (m w : ℕ → A → ℝ)
    (ρ : X → (ι → ℝ) → ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ K > 0, ∀ δ > 0, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᶠ j in atTop, ∀ k, ok j k →
    (pair j k).1 ∈ V → pair j k ∈ tube s K →
      |m j k - ρ (pair j k).1 (pair j k).2 * w j k| ≤ δ * w j k

/-- The part of the law which is not used costs at most its mass. -/
theorem lost_mass (β R : Measure A) [IsFiniteMeasure β] [IsFiniteMeasure R] :
    Integrable (fun k => β.real {k} / R.real {k}) R ∧
      ∫ k, β.real {k} / R.real {k} ∂ R ≤ β.real univ := by
  have h : ∫⁻ k, β {k} / R {k} ∂ R ≤ β univ := by
    rw [lintegral_countable']
    calc _ ≤ ∑' k, β {k} := ENNReal.tsum_le_tsum fun k => by
            rw [mul_comm]; exact ENNReal.mul_div_le
      _ = β univ := by
          rw [← tsum_univ (fun k => β {k}),
            ← measure_biUnion countable_univ (fun a _ b _ hab => by simpa using hab)
              fun k _ => measurableSet_singleton k, biUnion_of_singleton]
  have hm : Measurable fun k => β {k} / R {k} := measurable_of_countable _
  have e : (fun k => β.real {k} / R.real {k}) = fun k => (β {k} / R {k}).toReal := by
    funext k; rw [ENNReal.toReal_div]; rfl
  have hf : ∫⁻ k, β {k} / R {k} ∂ R ≠ ∞ := (h.trans_lt (measure_lt_top _ _)).ne
  rw [e]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- One key: the clipped quotient of the full law against the clipped limit. -/
theorem one_key {a b r h g G c C M η δ : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hc : 0 < c)
    (hcg : c ≤ g) (hgC : g ≤ C) (hM : 0 ≤ M) (h1 : |a - h * g * r| ≤ η * r)
    (h2 : |min h (M / c) - G| ≤ δ) :
    |min ((a + b) / r) M - min (G * g) M| ≤ η + δ * C + b / r := by
  have hg0 : 0 ≤ g := hc.le.trans hcg
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h2
  have e1 : |min ((a + b) / r) M - min (a / r) M| ≤ b / r := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact max_le le_rfl (by positivity)
  have e2 : |min (a / r) M - min (h * g) M| ≤ η := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    have h3 : |a / r - h * g| ≤ η := by
      have : a / r - h * g = (a - h * g * r) / r := by field_simp
      rw [this, abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact h1
    rw [sub_self, abs_zero]
    exact max_le h3 ((abs_nonneg _).trans h3)
  have e3 : |min (h * g) M - min (G * g) M| ≤ δ * C := by
    rw [clip_cut hc hcg hM]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    have h3 : |min h (M / c) * g - G * g| ≤ δ * C := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hg0]
      exact mul_le_mul h2 hgC hg0 hδ
    rw [sub_self, abs_zero]
    exact max_le h3 ((abs_nonneg _).trans h3)
  have t1 := abs_sub_le (min ((a + b) / r) M) (min (a / r) M) (min (G * g) M)
  have t2 := abs_sub_le (min (a / r) M) (min (h * g) M) (min (G * g) M)
  linarith

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace.PseudoMetrizableSpace X] {s : X → ι → ℝ}
  {α β R : ℕ → Measure A} {pair : ℕ → A → X × (ι → ℝ)} {w : ℕ → A → ℝ}
  {ok : ℕ → A → Prop} {f ρ : X → ℝ} {U : Set X} {R₀ : Measure X}

/-- THE LIKELIHOOD ON TUBES from single keys. `α` is the part of the actual law on good charts,
`β` the rest; `f`, `ρ` are the limits of the masses relative to the same weight. -/
theorem tube_likelihood [∀ j, IsFiniteMeasure (α j)] [∀ j, IsFiniteMeasure (β j)]
    [∀ j, IsProbabilityMeasure (R j)] (hw : ∀ j k, 0 ≤ w j k)
    (hU : IsOpen U) (hf : ContinuousOn f U) (hρ : ContinuousOn ρ U) (hf0 : ∀ x ∈ U, 0 ≤ f x)
    (hρ0 : ∀ x ∈ U, 0 < ρ x)
    (h1 : Near s ok pair (fun j k => (α j).real {k}) w (fun x z => f x * gaussRatio (s x) z) U)
    (h2 : Near s ok pair (fun j k => (R j).real {k}) w (fun x _ => ρ x) U)
    (hβ : Tendsto (fun j => (β j).real univ) atTop (𝓝 0))
    (hok : Tendsto (fun j => (R j).real {k | ¬ ok j k}) atTop (𝓝 0))
    (hlim : S03.WeakLimit (fun j => (R j).map fun k => (pair j k).1) R₀) (hR₀ : R₀ Uᶜ = 0)
    {K M ε : ℝ} (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) :
    ∃ G : X →ᵇ ℝ, (∀ x, 0 ≤ G x) ∧ ∀ᶠ j in atTop,
      ∫ k in {k | pair j k ∈ tube s K}, |(cap (α j + β j) (R j) M k).toReal -
        min (G (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2) M| ∂ R j ≤ ε := by
  have := hlim.2.1
  have hπ : ∀ j, Measurable fun k => (pair j k).1 := fun j => measurable_of_countable _
  have hmass : R₀.real univ = 1 := by
    have h := hlim.2.2 (BoundedContinuousFunction.const X 1)
    have e : ∀ j, ((R j).map fun k => (pair j k).1).real univ = 1 := fun j => by
      rw [map_measureReal_apply (hπ j) .univ, preimage_univ, probReal_univ]
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one, e] at h
    exact (tendsto_nhds_unique h tendsto_const_nhds)
  have hUm : R₀.real U = 1 := by
    have h := measureReal_add_measureReal_compl (μ := R₀) hU.measurableSet
    rw [hmass, measureReal_def (s := Uᶜ), hR₀] at h
    simpa using h
  obtain ⟨c, C, hc, hC, hcC⟩ := gauss_bounds (ι := ι) hK
  -- small numbers
  let τ := min (ε / (8 * M)) (1 / 2)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ ≤ 1 / 2 := min_le_right _ _
  have hτM : M * τ ≤ ε / 8 := by
    calc M * τ ≤ M * (ε / (8 * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le
      _ = ε / 8 := by field_simp
  let δ := ε / (8 * C)
  have hδ : 0 < δ := by positivity
  have hδC : δ * C = ε / 8 := by simp only [δ]; field_simp
  let h : X → ℝ := fun x => f x / ρ x
  obtain ⟨G, O, hG0, hO, hOU, hOm, hGO⟩ := cut_extension R₀ hU (h := h)
    (hf.div hρ fun x hx => (hρ0 x hx).ne') (fun x hx => div_nonneg (hf0 x hx) (hρ0 x hx).le)
    (L := M / c) (by positivity) hδ (r := 1 - τ) (by linarith) (by rw [hUm]; linarith)
  refine ⟨G, hG0, ?_⟩
  -- good neighbourhoods
  have hloc : ∀ x ∈ O, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᶠ j in atTop, ∀ k, ok j k → (pair j k).1 ∈ V →
      pair j k ∈ tube s K → |(α j).real {k} - h (pair j k).1 *
        gaussRatio (s (pair j k).1) (pair j k).2 * (R j).real {k}| ≤ ε / 8 * (R j).real {k} := by
    intro x hx
    have hxU := hOU hx
    let d := ρ x / 2
    have hd : 0 < d := half_pos (hρ0 x hxU)
    let B := (|f x| + 1) * C
    have hB : 0 < B := by positivity
    let e := min (d / 2) (ε / 8 / ((1 + B / d) * (2 / d)))
    have he : 0 < e := lt_min (by positivity) (by positivity)
    obtain ⟨V₁, o₁, m₁, g₁⟩ := h1 x hxU K hK e he
    obtain ⟨V₂, o₂, m₂, g₂⟩ := h2 x hxU K hK e he
    obtain ⟨V₃, o₃, m₃, s₃, g₃⟩ := P1300.bound_near hU hf hxU
    have hn : {t | d < ρ t} ∈ 𝓝 x :=
      (hρ.continuousAt (hU.mem_nhds hxU)).eventually (Ioi_mem_nhds (half_lt_self (hρ0 x hxU)))
    obtain ⟨V₄, s₄, o₄, m₄⟩ := mem_nhds_iff.1 hn
    refine ⟨V₁ ∩ V₂ ∩ (V₃ ∩ V₄), (o₁.inter o₂).inter (o₃.inter o₄), ⟨⟨m₁, m₂⟩, m₃, m₄⟩, ?_⟩
    filter_upwards [g₁, g₂] with j j₁ j₂ k hk hV ht
    have b := hcC (s (pair j k).1) (pair j k).2 ht
    have q₁ := j₁ k hk hV.1.1 ht
    have q₂ := j₂ k hk hV.1.2 ht
    have hfB : |f (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2| ≤ B := by
      rw [abs_mul, abs_of_nonneg (gaussRatio_nonneg _ _)]
      exact mul_le_mul (g₃ _ hV.2.1) b.2 (gaussRatio_nonneg _ _) (by positivity)
    have q := P1300.quotient_close hd (s₄ hV.2.2 : d < _).le (hw j k) hfB q₁ q₂
      (by rw [abs_of_pos he]; exact min_le_left _ _)
    have eq : f (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2 / ρ (pair j k).1 =
        h (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2 := by simp only [h]; ring
    rw [eq, abs_of_pos he] at q
    refine q.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    have he2 : e ≤ ε / 8 / ((1 + B / d) * (2 / d)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at he2
    calc _ = e * ((1 + B / d) * (2 / d)) := by ring
      _ ≤ _ := he2
  choose! V hV hVx hVj using hloc
  obtain ⟨T, hT⟩ := finite_cover R₀ (fun x hx => ⟨(hV x hx).inter hO, hVx x hx, hx⟩) hOm
  set W : Set X := ⋃ x ∈ T, V (x : X) ∩ O with hW
  have hWo : IsOpen W := isOpen_biUnion fun x _ => (hV x x.2).inter hO
  have hall : ∀ᶠ j in atTop, ∀ x ∈ T, ∀ k, ok j k → (pair j k).1 ∈ V (x : X) →
      pair j k ∈ tube s K → |(α j).real {k} - h (pair j k).1 *
        gaussRatio (s (pair j k).1) (pair j k).2 * (R j).real {k}| ≤ ε / 8 * (R j).real {k} :=
    (Filter.eventually_all_finset T).2 fun x _ => hVj x x.2
  filter_upwards [hall, open_mass hlim hWo hT, hβ.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)),
    hok.eventually (gt_mem_nhds hτ)] with j j1 j2 j3 j4
  -- the exceptional keys
  let B : Set A := {k | (pair j k).1 ∉ W} ∪ {k | ¬ ok j k}
  have hBm : MeasurableSet B := (to_countable _).measurableSet
  have hBr : (R j).real B ≤ 2 * τ := by
    refine (measureReal_union_le _ _).trans ?_
    have e1 : (R j).real {k | (pair j k).1 ∉ W} = 1 - (R j).real {k | (pair j k).1 ∈ W} :=
      probReal_compl_eq_one_sub ((to_countable _).measurableSet)
    rw [map_measureReal_apply (hπ j) hWo.measurableSet] at j2
    have e2 : (R j).real {k | (pair j k).1 ∈ W} = (R j).real ((fun k => (pair j k).1) ⁻¹' W) := rfl
    linarith
  obtain ⟨hint, hlost⟩ := lost_mass (β j) (R j)
  set F : A → ℝ := fun k => |(cap (α j + β j) (R j) M k).toReal -
        min (G (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2) M| with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => abs_nonneg _
  have hGg : ∀ k, 0 ≤ G (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2 := fun k =>
    mul_nonneg (hG0 _) (gaussRatio_nonneg _ _)
  have hFM : ∀ k, F k ≤ M := fun k => by
    rw [hF, abs_le]
    have a1 := cap_toReal_le (α j + β j) (R j) hM.le k
    have a2 : 0 ≤ (cap (α j + β j) (R j) M k).toReal := ENNReal.toReal_nonneg
    have a3 : min (G (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2) M ≤ M := min_le_right _ _
    have a4 := le_min (hGg k) hM.le
    constructor <;> linarith
  have hpt : ∀ᵐ k ∂ R j, k ∈ {k | pair j k ∈ tube s K} →
      F k ≤ ε / 4 + B.indicator (fun _ => M) k + (β j).real {k} / (R j).real {k} := by
    have hnull : ∀ᵐ k ∂ R j, (R j) {k} ≠ 0 := by
      rw [ae_iff]
      have : {k | ¬ (R j) {k} ≠ 0} = ⋃ k ∈ {k | (R j) {k} = 0}, {k} := by ext k; simp
      rw [this, measure_biUnion_null_iff (to_countable _)]
      exact fun k hk => hk
    filter_upwards [hnull] with k hk ht
    have hr : 0 < (R j).real {k} := ENNReal.toReal_pos hk (measure_ne_top _ _)
    have hq : 0 ≤ (β j).real {k} / (R j).real {k} := by positivity
    by_cases hkB : k ∈ B
    · rw [indicator_of_mem hkB]
      have := hFM k
      linarith
    rw [indicator_of_notMem hkB, add_zero]
    simp only [B, mem_union, mem_ofPred_eq, not_or, not_not] at hkB
    obtain ⟨hkW, hko⟩ := hkB
    simp only [hW, mem_iUnion, exists_prop] at hkW
    obtain ⟨x, hx, hxV, hxO⟩ := hkW
    have ecap : (cap (α j + β j) (R j) M k).toReal =
        min (((α j).real {k} + (β j).real {k}) / (R j).real {k}) M := by
      have hne : (α j + β j) {k} / (R j) {k} ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) hk
      rw [cap, ENNReal.toReal_min hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM.le,
        ENNReal.toReal_div, Measure.add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl
    have b := hcC (s (pair j k).1) (pair j k).2 ht
    have := one_key (b := (β j).real {k}) hr measureReal_nonneg hc b.1 b.2
      hM.le (j1 x hx k hko hxV ht) (hGO _ hxO).le
    rw [hF]
    simp only [ecap]
    rw [hδC] at this
    linarith
  have hFi : Integrable F (R j) := bdd_integrable _ (C := M) fun k => by
    rw [abs_of_nonneg (hF0 k)]; exact hFM k
  have hBi : Integrable (B.indicator fun _ => M) (R j) := (integrable_const M).indicator hBm
  have hS : MeasurableSet {k | pair j k ∈ tube s K} := (to_countable _).measurableSet
  have hEi : Integrable (fun k => ε / 4 + B.indicator (fun _ => M) k) (R j) :=
    (integrable_const _).add hBi
  have hbd : Integrable (fun k => ε / 4 + B.indicator (fun _ => M) k +
      (β j).real {k} / (R j).real {k}) (R j) := hEi.add hint
  calc ∫ k in {k | pair j k ∈ tube s K}, F k ∂ R j
      ≤ ∫ k in {k | pair j k ∈ tube s K}, (ε / 4 + B.indicator (fun _ => M) k +
          (β j).real {k} / (R j).real {k}) ∂ R j :=
        setIntegral_mono_ae_restrict hFi.integrableOn hbd.integrableOn
          ((ae_restrict_iff' hS).2 hpt)
    _ ≤ ∫ k, (ε / 4 + B.indicator (fun _ => M) k + (β j).real {k} / (R j).real {k}) ∂ R j :=
        setIntegral_le_integral hbd (.of_forall fun k => add_nonneg (add_nonneg (by positivity)
          (indicator_nonneg (fun _ _ => hM.le) k)) (by positivity))
    _ = ε / 4 + M * (R j).real B + ∫ k, (β j).real {k} / (R j).real {k} ∂ R j := by
        rw [integral_add hEi hint, integral_add (integrable_const _) hBi,
          integral_indicator hBm, setIntegral_const, integral_const, probReal_univ]
        simp only [smul_eq_mul, one_mul]
        ring
    _ ≤ ε := by
        have : M * (R j).real B ≤ M * (2 * τ) := mul_le_mul_of_nonneg_left hBr hM.le
        linarith

/-- Products of masses whose first limit reads the scales only. -/
theorem Near.mul {m m' w w' : ℕ → A → ℝ} {f g : X → ℝ} (h : Near s ok pair m w (fun x _ => f x) U)
    (h' : Near s ok pair m' w' (fun x _ => g x) U) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (hw : ∀ j k, 0 ≤ w j k) (hw' : ∀ j k, 0 ≤ w' j k) :
    Near s ok pair (fun j k => m j k * m' j k) (fun j k => w j k * w' j k)
      (fun x _ => f x * g x) U := by
  intro x hx K hK δ hδ
  let B := |f x| + 1
  let B' := |g x| + 1
  have hB : 0 < B := by positivity
  have hB' : 0 < B' := by positivity
  let e := min 1 (δ / (B + B' + 1))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heδ : e * (B + B' + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨V₁, o₁, m₁, g₁⟩ := h x hx K hK e he
  obtain ⟨V₂, o₂, m₂, g₂⟩ := h' x hx K hK e he
  obtain ⟨V₃, o₃, m₃, -, g₃⟩ := P1300.bound_near hU hf hx
  obtain ⟨V₄, o₄, m₄, -, g₄⟩ := P1300.bound_near hU hg hx
  refine ⟨V₁ ∩ V₂ ∩ (V₃ ∩ V₄), (o₁.inter o₂).inter (o₃.inter o₄), ⟨⟨m₁, m₂⟩, m₃, m₄⟩, ?_⟩
  filter_upwards [g₁, g₂] with j j₁ j₂ k hk hV ht
  have a1 := j₁ k hk hV.1.1 ht
  have a2 := j₂ k hk hV.1.2 ht
  have b1 := g₃ _ hV.2.1
  have b2 := g₄ _ hV.2.2
  have w1 := hw j k
  have w2 := hw' j k
  set r := f (pair j k).1
  set r' := g (pair j k).1
  have c2 : |m' j k| ≤ (B' + e) * w' j k := by
    calc |m' j k| = |(m' j k - r' * w' j k) + r' * w' j k| := by ring_nf
      _ ≤ |m' j k - r' * w' j k| + |r' * w' j k| := abs_add_le _ _
      _ ≤ e * w' j k + B' * w' j k := by
          rw [abs_mul, abs_of_nonneg w2]
          exact add_le_add a2 (mul_le_mul_of_nonneg_right b2 w2)
      _ = _ := by ring
  have hww : 0 ≤ w j k * w' j k := mul_nonneg w1 w2
  calc |m j k * m' j k - r * r' * (w j k * w' j k)|
      = |(m j k - r * w j k) * m' j k + r * w j k * (m' j k - r' * w' j k)| := by ring_nf
    _ ≤ |m j k - r * w j k| * |m' j k| + |r| * w j k * |m' j k - r' * w' j k| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg w1]
    _ ≤ (e * w j k) * ((B' + e) * w' j k) + B * w j k * (e * w' j k) := by
        refine add_le_add (mul_le_mul a1 c2 (abs_nonneg _) ((abs_nonneg _).trans a1)) ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right b1 w1) a2 (abs_nonneg _) (by positivity)
    _ = e * (B + B' + e) * (w j k * w' j k) := by ring
    _ ≤ δ * (w j k * w' j k) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ heδ) hww
        exact mul_le_mul_of_nonneg_left (by linarith) he.le

theorem Near.prod {κ : Type} (I : Finset κ) {m w : κ → ℕ → A → ℝ} {f : κ → X → ℝ} (hU : IsOpen U)
    (h : ∀ i, Near s ok pair (m i) (w i) (fun x _ => f i x) U) (hf : ∀ i, ContinuousOn (f i) U)
    (hw : ∀ i j k, 0 ≤ w i j k) :
    Near s ok pair (fun j k => ∏ i ∈ I, m i j k) (fun j k => ∏ i ∈ I, w i j k)
      (fun x _ => ∏ i ∈ I, f i x) U := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro x _ K _ δ hδ
    exact ⟨univ, isOpen_univ, mem_univ _, .of_forall fun j k _ _ _ => by simpa using hδ.le⟩
  | insert a I ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih hU (hf a) (continuousOn_finsetProd _ fun i _ => hf i) (hw a)
      fun j k => Finset.prod_nonneg fun i _ => hw i j k

omit [BorelSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [Fintype ι] in
theorem Near.mono {m w : ℕ → A → ℝ} {f : X → (ι → ℝ) → ℝ} {U' : Set X}
    (h : Near s ok pair m w f U) (hU : U' ⊆ U) : Near s ok pair m w f U' :=
  fun x hx => h x (hU hx)

#print axioms tube_likelihood
end CriticalFK.P1402
