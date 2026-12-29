import CriticalFK.P1402Local

/-! P1402, model-independent: closeness in total variation near one point of the pair (scales,
discrepancies), when sets of small reference mass have small actual mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1402
open P1299

/-- A bound for every ε gives one rate. -/
theorem exists_rate {Q : ℕ → ℝ → Prop} (hm : ∀ j a b, a ≤ b → Q j a → Q j b)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, Q j ε) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop, Q j (η j) := by
  have hb : ∀ j, BddBelow {a | 0 ≤ a ∧ Q j a} := fun j => ⟨0, fun a ha => ha.1⟩
  have h0 : ∀ j, 0 ≤ sInf {a | 0 ≤ a ∧ Q j a} := fun j => Real.sInf_nonneg fun a ha => ha.1
  refine ⟨fun j => sInf {a | 0 ≤ a ∧ Q j a} + 1 / ((j : ℝ) + 1), ?_, ?_⟩
  · have h1 : Tendsto (fun j => sInf {a | 0 ≤ a ∧ Q j a}) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a ha => .of_forall fun j => ha.trans_le (h0 j), fun a ha => ?_⟩
      filter_upwards [h (a / 2) (half_pos ha)] with j hj
      exact (csInf_le (hb j) ⟨(half_pos ha).le, hj⟩).trans_lt (half_lt_self ha)
    simpa using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
  · filter_upwards [h 1 one_pos] with j hj
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt (s := {a | 0 ≤ a ∧ Q j a}) ⟨1, zero_le_one, hj⟩
      (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)))
    exact hm j a _ hlt.le ha.2

theorem gaussRatio_continuousAt {ι : Type} [Fintype ι] {p : (ι → ℝ) × (ι → ℝ)}
    (h : ∀ i, p.1 i ≠ 0) : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => gaussRatio q.1 q.2) p := by
  unfold gaussRatio
  refine tendsto_finsetProd _ fun i _ => ?_
  have c1 : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => q.1 i) p := by fun_prop
  have c2 : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => q.2 i) p := by fun_prop
  rcases lt_or_gt_of_ne (h i) with hi | hi
  · have e : (fun q : (ι → ℝ) × (ι → ℝ) => Real.exp (q.2 i ^ 2 / 2 - q.2 i ^ 2 / (4 * q.1 i)) /
        Real.sqrt (2 * q.1 i)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [c1.eventually (gt_mem_nhds hi)] with q hq
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), div_zero]
    exact (continuousAt_const.congr e.symm)
  · refine ContinuousAt.div (Real.continuous_exp.continuousAt.comp (((c2.pow 2).div_const 2).sub
      ((c2.pow 2).div (c1.const_mul 4) (by positivity)))) (c1.const_mul 2).sqrt (by positivity)

variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace.PseudoMetrizableSpace X] {s : X → ι → ℝ}
  {α β R : ℕ → Measure A} {pair : ℕ → A → X × (ι → ℝ)} {w : ℕ → A → ℝ}
  {ok : ℕ → A → Prop} {f ρ : X → ℝ} {U : Set X} {R₀ : Measure X}

/-- From single keys to all sets of keys inside of one tube. -/
theorem tube_close [∀ j, IsFiniteMeasure (α j)] [∀ j, IsFiniteMeasure (β j)]
    [∀ j, IsProbabilityMeasure (R j)] (hw : ∀ j k, 0 ≤ w j k)
    (hU : IsOpen U) (hf : ContinuousOn f U) (hρ : ContinuousOn ρ U)
    (hρ0 : ∀ x ∈ U, 0 < ρ x)
    (h1 : Near s ok pair (fun j k => (α j).real {k}) w (fun x z => f x * gaussRatio (s x) z) U)
    (h2 : Near s ok pair (fun j k => (R j).real {k}) w (fun x _ => ρ x) U)
    (hβ : Tendsto (fun j => (β j).real univ) atTop (𝓝 0))
    (hok : Tendsto (fun j => (R j).real {k | ¬ ok j k}) atTop (𝓝 0))
    (hlim : S03.WeakLimit (fun j => (R j).map fun k => (pair j k).1) R₀) (hR₀ : R₀ Uᶜ = 0)
    (hdom : ∀ ε > 0, ∃ C ≥ 0, ∀ᶠ j in atTop, ∀ T : Set A, (α j + β j).real T ≤ ε + C * (R j).real T)
    {K D ε : ℝ} (hK : 0 < K) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ B : Set A, (∀ k ∈ B, pair j k ∈ tube s K ∧
        |f (pair j k).1 / ρ (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2| ≤ D) →
      |(α j + β j).real B - ∫ k in B, f (pair j k).1 / ρ (pair j k).1 *
        gaussRatio (s (pair j k).1) (pair j k).2 ∂ R j| ≤ ε := by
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
  obtain ⟨C₁, hC₁, hdom⟩ := hdom (ε / 8) (by positivity)
  let τ := ε / (8 * (C₁ + D + 1))
  have hτ : 0 < τ := by positivity
  have hτC : (C₁ + D) * τ ≤ ε / 8 := by
    calc (C₁ + D) * τ ≤ (C₁ + D + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
      _ = ε / 8 := by simp only [τ]; field_simp
  let h : X → ℝ := fun x => f x / ρ x
  have hloc : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᶠ j in atTop, ∀ k, ok j k → (pair j k).1 ∈ V →
      pair j k ∈ tube s K → |(α j).real {k} - h (pair j k).1 *
        gaussRatio (s (pair j k).1) (pair j k).2 * (R j).real {k}| ≤ ε / 8 * (R j).real {k} := by
    intro x hxU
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
  obtain ⟨T, hT⟩ := finite_cover R₀ (fun x hx => ⟨hV x hx, hVx x hx⟩) (O := U) (r := 1 - τ)
    (by rw [hUm]; linarith)
  set W : Set X := ⋃ x ∈ T, V (x : X) with hW
  have hWo : IsOpen W := isOpen_biUnion fun x _ => hV x x.2
  have hall : ∀ᶠ j in atTop, ∀ x ∈ T, ∀ k, ok j k → (pair j k).1 ∈ V (x : X) →
      pair j k ∈ tube s K → |(α j).real {k} - h (pair j k).1 *
        gaussRatio (s (pair j k).1) (pair j k).2 * (R j).real {k}| ≤ ε / 8 * (R j).real {k} :=
    (Filter.eventually_all_finset T).2 fun x _ => hVj x x.2
  filter_upwards [hall, open_mass hlim hWo hT, hβ.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)),
    hok.eventually (gt_mem_nhds hτ), hdom] with j j1 j2 j3 j4 j5 B hB
  let E : Set A := {k | (pair j k).1 ∉ W} ∪ {k | ¬ ok j k}
  have hEr : (R j).real E ≤ 2 * τ := by
    refine (measureReal_union_le _ _).trans ?_
    have e1 : (R j).real {k | (pair j k).1 ∉ W} = 1 - (R j).real {k | (pair j k).1 ∈ W} :=
      probReal_compl_eq_one_sub ((to_countable _).measurableSet)
    rw [map_measureReal_apply (hπ j) hWo.measurableSet] at j2
    have e2 : (R j).real {k | (pair j k).1 ∈ W} = (R j).real ((fun k => (pair j k).1) ⁻¹' W) := rfl
    linarith
  set G : A → ℝ := fun k => f (pair j k).1 / ρ (pair j k).1 *
    gaussRatio (s (pair j k).1) (pair j k).2 with hG
  have hEm : MeasurableSet E := (to_countable _).measurableSet
  have hBm : MeasurableSet B := (to_countable _).measurableSet
  have hGi : IntegrableOn G B (R j) := by
    refine Integrable.mono' (integrable_const D) (measurable_of_countable G).aestronglyMeasurable ?_
    exact (ae_restrict_iff' hBm).2 (.of_forall fun k hk => (hB k hk).2)
  have p1 : |(α j).real (B \ E) - ∫ k in B \ E, G k ∂ R j| ≤ ε / 8 * (R j).real (B \ E) := by
    refine P1300.sum_close (α j) (R j) (C := D) _ (fun k hk => (hB k hk.1).2) fun k hk => ?_
    have hkE := hk.2
    simp only [E, mem_union, mem_ofPred_eq, not_or, not_not] at hkE
    obtain ⟨hkW, hko⟩ := hkE
    simp only [hW, mem_iUnion, exists_prop] at hkW
    obtain ⟨x, hx, hxV⟩ := hkW
    exact j1 x hx k hko hxV (hB k hk.1).1
  have p2 : (R j).real (B \ E) ≤ 1 := measureReal_le_one
  have p3 : (R j).real (B ∩ E) ≤ 2 * τ := (measureReal_mono inter_subset_right).trans hEr
  have p4 : |∫ k in B ∩ E, G k ∂ R j| ≤ D * (R j).real (B ∩ E) := by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (μ := R j) (s := B ∩ E) (f := G) (C := D)
      (measure_lt_top _ _) fun k hk => (hB k hk.1).2
  have p5 := j5 (B ∩ E)
  have p6 : (β j).real (B \ E) ≤ (β j).real univ := measureReal_mono (subset_univ _)
  have p7 : (0 : ℝ) ≤ (β j).real (B \ E) := measureReal_nonneg
  have p8 : (0 : ℝ) ≤ (α j + β j).real (B ∩ E) := measureReal_nonneg
  have q1 : (α j + β j).real B = (α j).real (B \ E) + (β j).real (B \ E) + (α j + β j).real (B ∩ E) := by
    rw [← measureReal_inter_add_sdiff (μ := α j + β j) (s := B) hEm,
      measureReal_add_apply (μ₁ := α j) (μ₂ := β j) (s := B \ E)]
    ring
  have q2 : ∫ k in B, G k ∂ R j = ∫ k in B ∩ E, G k ∂ R j + ∫ k in B \ E, G k ∂ R j :=
    (integral_inter_add_sdiff hEm hGi).symm
  have r1 : ε / 8 * (R j).real (B \ E) ≤ ε / 8 := mul_le_of_le_one_right (by positivity) p2
  have r2 : C₁ * (R j).real (B ∩ E) + D * (R j).real (B ∩ E) ≤ ε / 4 := by
    calc _ = (C₁ + D) * (R j).real (B ∩ E) := by ring
      _ ≤ (C₁ + D) * (2 * τ) := mul_le_mul_of_nonneg_left p3 (by positivity)
      _ ≤ _ := by linarith
  have r3 : 0 ≤ D * (R j).real (B ∩ E) := by positivity
  rw [q1, q2]
  have a1 := abs_le.1 p1
  have a4 := abs_le.1 p4
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a4.1, a4.2]

#print axioms tube_close
end CriticalFK.P1402
