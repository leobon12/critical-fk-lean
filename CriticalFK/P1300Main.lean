import CriticalFK.P1300Atoms

/-! P1300: `KeyLikelihoodAt R` from the atom limits, for arbitrary readers R. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1300
open I01

/-- Closeness on a set from closeness on its good atoms; the other atoms are only counted. -/
theorem local_close {K : Type} [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K]
    (κ r : Measure K) [IsFiniteMeasure κ] [IsProbabilityMeasure r] {G : K → ℝ} {C ε : ℝ}
    (hε : 0 ≤ ε) (B T : Set K) (hG : ∀ k ∈ B, |G k| ≤ C) (hC : 0 ≤ C)
    (h : ∀ k ∈ B ∩ T, |κ.real {k} - G k * r.real {k}| ≤ ε * r.real {k}) :
    |κ.real B - ∫ k in B, G k ∂r| ≤ ε + κ.real Tᶜ + C * r.real Tᶜ := by
  have m : ∀ S : Set K, MeasurableSet S := fun S => S.to_countable.measurableSet
  have hi : IntegrableOn G B r := Integrable.mono' (integrable_const C)
    (measurable_of_countable G).aestronglyMeasurable
    ((ae_restrict_iff' (m B)).2 (.of_forall fun k hk => hG k hk))
  have h1 := sum_close κ r (B ∩ T) (fun k hk => hG k hk.1) h
  have e1 : κ.real B = κ.real (B ∩ T) + κ.real (B \ T) :=
    (measureReal_inter_add_sdiff (m T)).symm
  have e2 : ∫ k in B, G k ∂r = ∫ k in B ∩ T, G k ∂r + ∫ k in B \ T, G k ∂r :=
    (integral_inter_add_sdiff (m T) hi).symm
  have h2 : κ.real (B \ T) ≤ κ.real Tᶜ := measureReal_mono fun k hk => hk.2
  have h3 : |∫ k in B \ T, G k ∂r| ≤ C * r.real Tᶜ := by
    have := norm_setIntegral_le_of_norm_le_const (μ := r) (s := B \ T) (f := G) (C := C)
      (measure_lt_top _ _) fun k hk => hG k hk.1
    exact this.trans (mul_le_mul_of_nonneg_left (measureReal_mono fun k hk => hk.2) hC)
  have h4 : ε * r.real (B ∩ T) ≤ ε := mul_le_of_le_one_right hε measureReal_le_one
  have h5 : 0 ≤ κ.real (B \ T) := measureReal_nonneg
  rw [e1, e2, abs_le]
  rw [abs_le] at h1 h3
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- Two masses with limits α, ρ relative to one weight; ρ stays above d. -/
theorem quotient_close {a r w α ρ A d η₁ η₂ : ℝ} (hd : 0 < d) (hρ : d ≤ ρ) (hw : 0 ≤ w)
    (hα : |α| ≤ A) (h1 : |a - α * w| ≤ η₁ * w) (h2 : |r - ρ * w| ≤ η₂ * w)
    (h3 : |η₂| ≤ d / 2) :
    |a - α / ρ * r| ≤ (|η₁| + A / d * |η₂|) * (2 / d) * r := by
  have hρ0 : 0 < ρ := hd.trans_le hρ
  have hA : 0 ≤ A := (abs_nonneg _).trans hα
  have h2' : |r - ρ * w| ≤ |η₂| * w := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw)
  have h1' : |a - α * w| ≤ |η₁| * w := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw)
  have hr : d / 2 * w ≤ r := by
    have := (abs_le.1 h2').1
    have : |η₂| * w ≤ d / 2 * w := mul_le_mul_of_nonneg_right h3 hw
    have : d * w ≤ ρ * w := mul_le_mul_of_nonneg_right hρ hw
    linarith
  have hw' : w ≤ 2 / d * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
  have hq : |α / ρ| ≤ A / d := by
    rw [abs_div, abs_of_pos hρ0]; exact div_le_div₀ hA hα hd hρ
  calc |a - α / ρ * r| = |(a - α * w) - α / ρ * (r - ρ * w)| := by
        congr 1; field_simp; ring
    _ ≤ |a - α * w| + |α / ρ| * |r - ρ * w| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ |η₁| * w + A / d * (|η₂| * w) :=
        add_le_add h1' (mul_le_mul hq h2' (abs_nonneg _) (by positivity))
    _ = (|η₁| + A / d * |η₂|) * w := by ring
    _ ≤ (|η₁| + A / d * |η₂|) * (2 / d * r) := mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by ring

theorem block_probability (R : At.Rules) (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    IsProbabilityMeasure (At.referenceBlockLaw R c b P) :=
  (S13.reference_probability _ _ _ (At.chartReferenceRecipe R c b) P).2.2.2.2.2.1

theorem reference_atom (R : At.Rules) (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) :
    (At.completedReferenceLaw R c P).real {k} =
      (∏ b, (At.referenceBlockLaw R c b P).real {k.1 b}) * (At.nuisanceLaw R c P k.1).real {k.2} := by
  have : ∀ b, IsProbabilityMeasure (At.referenceBlockLaw R c b P) :=
    fun b => block_probability R c b P
  have hn : ∀ a, IsProbabilityMeasure (At.nuisanceLaw R c P a) :=
    fun a => S13.normalizeOr_probability _ _
  have : IsMarkovKernel (S13.kernelOrZero (At.nuisanceLaw R c P)) := ⟨fun a => by
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]; exact hn a⟩
  have hs : ({k} : Set (RawChartKey c)) = {k.1} ×ˢ {k.2} := by
    ext z; simp [Prod.ext_iff]
  rw [measureReal_def, At.completedReferenceLaw, hs, Measure.compProd_apply_prod
    (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton,
    S13.kernelOrZero_apply _ (measurable_of_countable _), Measure.pi_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_prod, mul_comm]
  rfl

theorem reference_probability (R : At.Rules) (c : FiniteChartCode) (P : ℝ) :
    IsProbabilityMeasure (At.completedReferenceLaw R c P) := by
  have : ∀ b, IsProbabilityMeasure (At.referenceBlockLaw R c b P) :=
    fun b => block_probability R c b P
  have : IsMarkovKernel (S13.kernelOrZero (At.nuisanceLaw R c P)) := ⟨fun a => by
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    exact S13.normalizeOr_probability _ _⟩
  unfold At.completedReferenceLaw
  infer_instance

theorem likelihood_of (R : At.Rules) (hM : MeasurableAt R) (hS : SupportAt R) (hA : ActualAtoms R)
    (hB : BlockAtomsLimit R) (hN : NuisanceAtomsLimit R) (hT : ActualTypical R)
    (hT' : ReferenceTypical R) : KeyLikelihoodAt R := by
  intro Ω _ p F L hex c hc bound N hNl hP
  obtain ⟨α, U₁, ⟨o₁, n₁⟩, c₁, p₁, l₁⟩ := hA Ω p F L hex c hc bound N hNl hP
  choose ρb Ub hUb cb pb lb using hB Ω p F L hex c hc bound N hNl hP
  obtain ⟨ρn, Un, ⟨on, nn⟩, cn, pn, ln⟩ := hN Ω p F L hex c hc bound N hNl hP
  let U := U₁ ∩ ((⋂ b, Ub b) ∩ Un)
  have oU : IsOpen U := o₁.inter ((isOpen_iInter_of_finite fun b => (hUb b).1).inter on)
  have nU : N.reference.map Prod.fst Uᶜ = 0 := by
    rw [compl_inter, compl_inter, compl_iInter, measure_union_null_iff, measure_union_null_iff,
      measure_iUnion_null_iff]
    exact ⟨n₁, fun b => (hUb b).2, nn⟩
  have sb : ∀ b, U ⊆ Ub b := fun b s hs => mem_iInter.1 hs.2.1 b
  let ρ : Macro → ℝ := fun s => (∏ b, ρb b s) * ρn s
  have cρ : ContinuousOn ρ U := (continuousOn_finsetProd _ fun b _ => (cb b).mono (sb b)).mul
    (cn.mono fun s hs => hs.2.2)
  have pρ : ∀ s ∈ U, 0 < ρ s := fun s hs =>
    mul_pos (Finset.prod_pos fun b _ => pb b s (sb b hs)) (pn s hs.2.2)
  have hw1 : ∀ b j k, 0 ≤ blockWeight R c b (p.scale j) ((k : RawChartKey c).1 b) := by
    intro b j k
    have := peelingTime_pos (hP j)
    have : 0 < p.scale j := by linarith [hP j]
    unfold blockWeight blockScale; positivity
  have hw2 : ∀ j (k : RawChartKey c), 0 ≤ nuisanceWeight R c (p.scale j) k.2 := by
    intro j k
    have := peelingTime_pos (hP j)
    have : 0 < p.scale j := by linarith [hP j]
    unfold nuisanceWeight nuisanceScale; positivity
  have hw : ∀ j (k : RawChartKey c), 0 ≤ keyWeight c (p.scale j) k := fun j k => by
    rw [← keyWeight_eq R c (hP j)]
    exact mul_nonneg (Finset.prod_nonneg fun b _ => hw1 b j k) (hw2 j k)
  have lρ : AtomLimit (KeyOk R p c) (fun j => keyMacro c (p.scale j))
      (fun j k => (At.completedReferenceLaw R c (p.scale j)).real {k})
      (fun j => keyWeight c (p.scale j)) ρ U := by
    have h := (AtomLimit.prod Finset.univ oU (fun b => (lb b).mono (sb b))
      (fun b => (cb b).mono (sb b)) hw1).mul (ln.mono fun s hs => hs.2.2) oU
      (continuousOn_finsetProd _ fun b _ => (cb b).mono (sb b)) (cn.mono fun s hs => hs.2.2)
      (fun j k => Finset.prod_nonneg fun b _ => hw1 b j k) hw2
    have e1 : (fun j (k : RawChartKey c) => (At.completedReferenceLaw R c (p.scale j)).real {k}) =
        fun j k => (∏ b, (At.referenceBlockLaw R c b (p.scale j)).real {k.1 b}) *
          (At.nuisanceLaw R c (p.scale j) k.1).real {k.2} := by
      funext j k; exact reference_atom R c _ k
    have e2 : (fun j => keyWeight c (p.scale j)) = fun j (k : RawChartKey c) =>
        (∏ b, blockWeight R c b (p.scale j) (k.1 b)) * nuisanceWeight R c (p.scale j) k.2 := by
      funext j k; exact (keyWeight_eq R c (hP j) k).symm
    rw [e1, e2]; exact h
  have hκ : ∀ j, IsFiniteMeasure (At.finiteChartMeasure R p c bound j) :=
    (hex.2.2.2.2.2 c bound).2.2.1
  have hκ' : ∀ j, IsFiniteMeasure (keyLawAt R p c bound j) := fun j =>
    Measure.isFiniteMeasure_map _ _
  have hr : ∀ j, IsProbabilityMeasure (At.completedReferenceLaw R c (p.scale j)) := fun j =>
    reference_probability R c _
  have hscale : Tendsto p.scale atTop atTop := hex.1.1.1
  let μ := At.finiteChartMeasure R p c bound
  let bz : ℕ → Set (Ω × MosaicMarks) := fun j => {z | Balanced c (p.scale j) (p.finite j z.1) z.2}
  let κb := fun j => (μ j).real {z | ¬ (Balanced c (p.scale j) (p.finite j z.1) z.2 ∧
    KeyTypical c (p.scale j) (At.finiteKey R p c j z))}
  have hφ : ∀ j, Measurable (fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) := fun j =>
    ((hex.1.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd
  have hkey : ∀ j, Measurable (At.finiteKey R p c j) := fun j => (hM c _).2.comp (hφ j)
  have hbz : ∀ j, MeasurableSet (bz j) := fun j => balanced_measurable c _ |>.preimage (hφ j)
  have hκ'' : ∀ j, IsFiniteMeasure (goodLaw R p c bound j) := fun j =>
    Measure.isFiniteMeasure_map _ _
  have good_le : ∀ j (B : Set (RawChartKey c)), goodLaw R p c bound j B ≤ keyLawAt R p c bound j B :=
    fun j B => by
      have hB : MeasurableSet B := B.to_countable.measurableSet
      rw [goodLaw, keyLawAt, Measure.map_apply (hkey j) hB, Measure.map_apply (hkey j) hB]
      exact Measure.restrict_apply_le _ _
  have near : ∀ j (B : Set (RawChartKey c)),
      |(keyLawAt R p c bound j).real B - (goodLaw R p c bound j).real B| ≤ κb j := by
    intro j B
    have hB : MeasurableSet B := B.to_countable.measurableSet
    have e1 : (keyLawAt R p c bound j).real B = (μ j).real (At.finiteKey R p c j ⁻¹' B) := by
      rw [measureReal_def, keyLawAt, Measure.map_apply (hkey j) hB]; rfl
    have e2 : (goodLaw R p c bound j).real B = (μ j).real (At.finiteKey R p c j ⁻¹' B ∩ bz j) := by
      rw [measureReal_def, goodLaw, Measure.map_apply (hkey j) hB,
        Measure.restrict_apply (hkey j hB)]; rfl
    have hfin := hκ j
    have e3 := measureReal_inter_add_sdiff (μ := μ j) (s := At.finiteKey R p c j ⁻¹' B) (hbz j)
    have e4 : (μ j).real (At.finiteKey R p c j ⁻¹' B \ bz j) ≤ κb j :=
      measureReal_mono fun z hz h => hz.2 h.1
    have e5 : 0 ≤ (μ j).real (At.finiteKey R p c j ⁻¹' B \ bz j) := measureReal_nonneg
    rw [e1, e2, abs_le]
    constructor <;> linarith
  have good_bad : ∀ j, (goodLaw R p c bound j).real {k | ¬ KeyTypical c (p.scale j) k} ≤ κb j := by
    intro j
    have hB : MeasurableSet {k : RawChartKey c | ¬ KeyTypical c (p.scale j) k} :=
      (to_countable _).measurableSet
    have hfin := hκ j
    rw [measureReal_def, goodLaw, Measure.map_apply (hkey j) hB,
      Measure.restrict_apply (hkey j hB)]
    exact measureReal_mono fun z hz h => hz.1 h.2
  let rb := fun j => (At.completedReferenceLaw R c (p.scale j)).real
    {k | ¬ KeyTypical c (p.scale j) k}
  have hκb : Tendsto κb atTop (𝓝 0) := hT Ω p F L hex c hc bound
  have hrb : Tendsto rb atTop (𝓝 0) := (hT' c hc).comp hscale
  have bad : ∀ j (μ : Measure (RawChartKey c)) [IsFiniteMeasure μ],
      (∀ k, μ {k} ≠ 0 → At.completedReferenceLaw R c (p.scale j) {k} ≠ 0) →
      μ.real {k | KeyOk R p c j k}ᶜ ≤ μ.real {k | ¬ KeyTypical c (p.scale j) k} := by
    intro j μ _ h
    have h0 : μ {k | μ {k} = 0} = 0 := by
      rw [← biUnion_of_singleton {k | μ {k} = 0}, measure_biUnion_null_iff (to_countable _)]
      exact fun k hk => hk
    have hsub : {k | KeyOk R p c j k}ᶜ ⊆
        {k | ¬ KeyTypical c (p.scale j) k} ∪ {k | μ {k} = 0} := by
      intro k hk
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
      exact hk ⟨h k hn.2, hn.1⟩
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans ?_)
    exact (measure_union_le _ _).trans (by rw [h0, add_zero])
  let g : Macro → ℝ := U.piecewise (fun s => α s / ρ s) fun _ => 0
  have cq : ContinuousOn (fun s => α s / ρ s) U :=
    (c₁.mono inter_subset_left).div cρ fun s hs => (pρ s hs).ne'
  have gU : EqOn g (fun s => α s / ρ s) U := fun s hs => piecewise_eq_of_mem _ _ _ hs
  refine ⟨g, U, ?_, ?_, oU, cq.congr gU, nU, fun s hs => ?_⟩
  · exact cq.measurable_piecewise continuousOn_const oU.measurableSet
  · intro s
    by_cases hs : s ∈ U
    · rw [gU hs]; exact div_nonneg (p₁ s hs.1) (pρ s hs).le
    · rw [show g s = 0 from piecewise_eq_of_notMem _ _ _ hs]
  obtain ⟨V₁, v₁, s₁, η₁, t₁, h₁⟩ := l₁ s hs.1
  obtain ⟨V₂, v₂, s₂, η₂, t₂, h₂⟩ := lρ s hs
  obtain ⟨W, w₁, sW, WU, hW⟩ := bound_near oU (c₁.mono inter_subset_left) hs
  have hd := half_pos (pρ s hs)
  set d := ρ s / 2 with hd'
  have hn : {t | d < ρ t} ∈ 𝓝 s :=
    (cρ.continuousAt (oU.mem_nhds hs)).eventually (Ioi_mem_nhds (half_lt_self (pρ s hs)))
  obtain ⟨X, hX, xo, sX⟩ := mem_nhds_iff.1 hn
  set A := |α s| + 1
  have hA0 : 0 ≤ A := by positivity
  refine ⟨V₁ ∩ V₂ ∩ (W ∩ X), (v₁.inter v₂).inter (w₁.inter xo), ⟨⟨s₁, s₂⟩, sW, sX⟩,
    fun j => (|η₁ j| + A / d * |η₂ j|) * (2 / d) + κb j + A / d * rb j + κb j, ?_, ?_⟩
  · have a1 : Tendsto (fun j => |η₁ j|) atTop (𝓝 0) := by simpa using t₁.abs
    have a2 : Tendsto (fun j => |η₂ j|) atTop (𝓝 0) := by simpa using t₂.abs
    simpa using ((((a1.add (a2.const_mul (A / d))).mul_const (2 / d)).add hκb).add
      (hrb.const_mul (A / d))).add hκb
  have h₃ : ∀ᶠ j in atTop, |η₂ j| ≤ d / 2 := by
    have a2 : Tendsto (fun j => |η₂ j|) atTop (𝓝 0) := by simpa using t₂.abs
    exact a2.eventually (Iic_mem_nhds (half_pos hd))
  filter_upwards [h₁, h₂, h₃] with j e₁ e₂ e₃ B _ hBV
  have hgB : ∀ k ∈ B, g (keyMacro c (p.scale j) k) =
      α (keyMacro c (p.scale j) k) / ρ (keyMacro c (p.scale j) k) := fun k hk =>
    gU (WU (hBV k hk).2.1)
  have hbd : ∀ k ∈ B, |g (keyMacro c (p.scale j) k)| ≤ A / d := fun k hk => by
    have hρk : d ≤ ρ (keyMacro c (p.scale j) k) := (hX (hBV k hk).2.2).le
    rw [hgB k hk, abs_div, abs_of_pos (hd.trans_le hρk)]
    exact div_le_div₀ hA0 (hW _ (hBV k hk).2.1) hd hρk
  have hκj := hκ'' j
  have hrj := hr j
  have key := local_close (goodLaw R p c bound j) (At.completedReferenceLaw R c (p.scale j))
    (G := fun k => g (keyMacro c (p.scale j) k)) (C := A / d)
    (ε := (|η₁ j| + A / d * |η₂ j|) * (2 / d)) (by positivity) B {k | KeyOk R p c j k} hbd
    (by positivity) fun k hk => by
      rw [hgB k hk.1]
      exact quotient_close hd (hX (hBV k hk.1).2.2).le (hw j k) (hW _ (hBV k hk.1).2.1)
        (e₁ k hk.2 (hBV k hk.1).1.1) (e₂ k hk.2 (hBV k hk.1).1.2) e₃
  have key' := key.trans (add_le_add (add_le_add le_rfl
    ((bad j _ fun k hk => hS Ω p F L hex c hc bound j (hP j) k fun h0 =>
      hk (le_antisymm (h0 ▸ good_le j {k}) zero_le)).trans (good_bad j)))
    (mul_le_mul_of_nonneg_left (bad j _ fun k hk => hk) (by positivity)))
  have hn := near j B
  rw [abs_le] at hn key' ⊢
  constructor <;> linarith [hn.1, hn.2, key'.1, key'.2]

end CriticalFK.P1300
