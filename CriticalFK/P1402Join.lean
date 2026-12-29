import CriticalFK.P1402Main

/-! P1402: the assembly. From the masses of single keys to the likelihood on tubes. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1402
open I01 P1299

theorem near_value {X : Type*} [TopologicalSpace X] {f : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hf : ContinuousOn f U) {x : X} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, |f y| ≤ |f x| + 1 := by
  have h : ∀ᶠ y in 𝓝 x, |f y| < |f x| + 1 :=
    ((hf.continuousAt (hU.mem_nhds hx)).abs).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨V, hV, o, m⟩ := eventually_nhds_iff.1 h
  exact ⟨V, o, m, fun y hy => (hV y hy).le⟩

theorem Near.restrict {X ι A : Type} [TopologicalSpace X] [Fintype ι] {s : X → ι → ℝ}
    {ok ok' : ℕ → A → Prop} {pair : ℕ → A → X × (ι → ℝ)} {m w : ℕ → A → ℝ}
    {f : X → (ι → ℝ) → ℝ} {U : Set X} (hk : ∀ j k, ok' j k → ok j k) (h : Near s ok pair m w f U) :
    Near s ok' pair m w f U := fun x hx K hK δ hδ => by
  obtain ⟨V, o, h1, h2⟩ := h x hx K hK δ hδ
  exact ⟨V, o, h1, h2.mono fun j hj k hk' => hj k (hk j k hk')⟩

theorem Usual.all {c : FiniteChartCode} {P : ℕ → ℝ} {κ : Type} [Fintype κ]
    {ok : κ → ℕ → RawChartKey c → Prop} (h : ∀ i, Usual c P (ok i)) :
    Usual c P fun j k => ∀ i, ok i j k := by
  have hs : Tendsto (fun j => ∑ i, (completedReferenceLaw c (P j)).real {k | ¬ ok i j k}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h i
  refine squeeze_zero (fun j => measureReal_nonneg) (fun j => ?_) hs
  have := reference_probability c (P j)
  refine (measureReal_mono (fun k hk => ?_) (measure_ne_top _ _)).trans
    (measureReal_iUnion_fintype_le fun i => {k | ¬ ok i j k})
  obtain ⟨i, hi⟩ := not_forall.1 hk
  exact mem_iUnion.2 ⟨i, hi⟩

theorem Usual.and {c : FiniteChartCode} {P : ℕ → ℝ} {ok ok' : ℕ → RawChartKey c → Prop}
    (h : Usual c P ok) (h' : Usual c P ok') : Usual c P fun j k => ok j k ∧ ok' j k := by
  have hs := h.add h'
  rw [add_zero] at hs
  refine squeeze_zero (fun j => measureReal_nonneg) (fun j => ?_) hs
  have := reference_probability c (P j)
  refine (measureReal_mono (fun k hk => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact not_and_or.1 hk

/-- Average over a cell of marks. -/
theorem cell_average {S : Type*} [MeasurableSpace S] {μ : Measure S} {E : Set S} 
    (hfin : μ E ≠ ∞) {q : S → ℝ≥0∞} (hq : Measurable q) (hq1 : ∀ m, q m ≤ 1) {a b : ℝ}
    (h : ∀ m ∈ E, |(q m).toReal - a| ≤ b) :
    |(∫⁻ m in E, q m ∂μ).toReal - μ.real E * a| ≤ μ.real E * b := by
  have : IsFiniteMeasure (μ.restrict E) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hi : Integrable (fun m => (q m).toReal) (μ.restrict E) :=
    Integrable.of_bound hq.ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun m => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq1 m))
  rw [← integral_toReal hq.aemeasurable (.of_forall fun m => (hq1 m).trans_lt ENNReal.one_lt_top)]
  have e : ∫ m in E, (q m).toReal ∂μ - μ.real E * a = ∫ m in E, ((q m).toReal - a) ∂μ := by
    rw [integral_sub hi (integrable_const a), setIntegral_const, smul_eq_mul]
  rw [e, mul_comm (μ.real E) b]
  exact norm_setIntegral_le_of_norm_le_const (C := b) hfin.lt_top fun m hm => by
    rw [Real.norm_eq_abs]; exact h m hm

theorem arithmetic {q u v cell b B γ G g w δ e : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    (hq : |q - cell * (b * g * (u * w))| ≤ cell * (e * (u * w))) (hγ : |cell * u - γ| ≤ e)
    (hb : |b| ≤ B) (hG : |γ| ≤ G) (hg : |g| ≤ v) (hδ : e * (G + e) + B * v * e ≤ δ) :
    |q - b * γ * g * w| ≤ δ * w := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hv : 0 ≤ v := (abs_nonneg _).trans hg
  have h1 : cell * (e * (u * w)) ≤ e * (G + e) * w := by
    have : cell * u ≤ G + e := by linarith [(abs_le.1 hγ).2, (abs_le.1 hG).2]
    calc cell * (e * (u * w)) = (e * w) * (cell * u) := by ring
      _ ≤ (e * w) * (G + e) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h2 : |cell * (b * g * (u * w)) - b * γ * g * w| ≤ B * v * e * w := by
    have : cell * (b * g * (u * w)) - b * γ * g * w = b * g * (cell * u - γ) * w := by ring
    rw [this, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw]
    gcongr
  calc |q - b * γ * g * w| ≤ |q - cell * (b * g * (u * w))| +
        |cell * (b * g * (u * w)) - b * γ * g * w| := abs_sub_le _ _ _
    _ ≤ e * (G + e) * w + B * v * e * w := add_le_add (hq.trans h1) h2
    _ = (e * (G + e) + B * v * e) * w := by ring
    _ ≤ δ * w := mul_le_mul_of_nonneg_right hδ hw

/-- The balanced part has the Gaussian form. -/
theorem good_near (h1 : FixedMarks) (h2 : MarkCells) : OnScales fun c bound P =>
    ∃ (ok : ℕ → RawChartKey c → Prop) (f : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
      Full c P U ∧ ContinuousOn f U ∧ (∀ s ∈ U, 0 ≤ f s) ∧
      KeyNear c P ok (fun j k => (goodLaw c bound (P j)).real {k}) (fun j k => weight c (P j) k)
        (fun s z => f s * gaussRatio (chunkScale c s) z) U := by
  intro c hc bound P hP hlim
  obtain ⟨ok₁, β, U₁, hok₁, ⟨o₁, n₁⟩, cβ, pβ, a₁⟩ := h1 c hc bound P hP hlim
  obtain ⟨ok₂, γ, U₂, hok₂, ⟨o₂, n₂⟩, cγ, pγ, a₂⟩ := h2 c hc bound P hP hlim
  refine ⟨fun j k => ok₁ j k ∧ ok₂ j k, fun s => β s * γ s, U₁ ∩ U₂, hok₁.and hok₂, ⟨o₁.inter o₂, fun R₀ h => ?_⟩,
    (cβ.mono inter_subset_left).mul (cγ.mono inter_subset_right),
    fun s hs => mul_nonneg (pβ s hs.1) (pγ s hs.2), ?_⟩
  · rw [compl_inter]; exact measure_union_null (n₁ R₀ h) (n₂ R₀ h)
  intro s hs K hK δ hδ
  obtain ⟨cl, C, hcl, hC, hgb⟩ := gauss_bounds (ι := Nuis c) hK
  obtain ⟨V₃, o₃, m₃, b₃⟩ := near_value o₁ cβ hs.1
  obtain ⟨V₄, o₄, m₄, b₄⟩ := near_value o₂ cγ hs.2
  let B := |β s| + 1
  let D := |γ s| + 1
  have hB : 0 < B := by positivity
  have hD : 0 < D := by positivity
  let e := min 1 (δ / (D + 1 + B * C))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heδ : e * (D + 1 + B * C) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨V₁, q₁, m₁, e₁⟩ := a₁ s hs.1 K hK e he
  obtain ⟨V₂, q₂, m₂, e₂⟩ := a₂ s hs.2 K hK e he
  refine ⟨(V₁ ∩ V₂) ∩ (V₃ ∩ V₄), (q₁.inter q₂).inter (o₃.inter o₄), ⟨⟨m₁, m₂⟩, m₃, m₄⟩, ?_⟩
  filter_upwards [e₁, e₂] with j f₁ f₂ k hok hV hT
  have hP0 : 0 < P j := by linarith [hP j]
  have := P659.pairLaw_probability P505.ring_law hP0
  obtain ⟨hcell, hsec, hmass⟩ := good_mass c bound hP0 k
  have hfin : mosaicMarkLaw (P1300.markCell P1300.At.now c bound (P j) k) ≠ ∞ :=
    ((measure_mono fun m hm => hm.1).trans_lt (P1300.bounded_finite c bound)).ne
  have hav := cell_average (μ := mosaicMarkLaw) hfin hsec (fun m => prob_le_one)
    (fun m hm => f₁ k ⟨hok.1, hok.2.1⟩ hV.1.1 hT m hm)
  have h₂ := f₂ k ⟨hok.1, hok.2.2⟩ hV.1.2 hT
  rw [mul_one] at h₂
  have hg := hgb _ _ hT
  rw [measureReal_def, hmass]
  refine arithmetic (weight_nonneg c (hP j) k) he.le hav (by simpa using h₂) (b₃ _ hV.2.1) (b₄ _ hV.2.2)
    (v := C) ?_ ?_
  · rw [abs_of_nonneg (hcl.le.trans hg.1)]; exact hg.2
  · have : e * (D + e) ≤ e * (D + 1) := by gcongr
    calc _ ≤ e * (D + 1) + B * C * e := by linarith
      _ = e * (D + 1 + B * C) := by ring
      _ ≤ δ := heδ

theorem block_nonneg (c : FiniteChartCode) (b : Fin c.blocks) {P : ℝ} (hP : 1 < P) (a : BlockAtom c b) :
    0 ≤ P1300.blockWeight P1300.At.now c b P a := by
  have := P1300.peelingTime_pos hP
  have : 0 < P := by linarith
  unfold P1300.blockWeight P1300.blockScale
  positivity

theorem nuisance_nonneg (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (n : NuisanceStage c) :
    0 ≤ P1300.nuisanceWeight P1300.At.now c P n := by
  have := P1300.peelingTime_pos hP
  have : 0 < P := by linarith
  unfold P1300.nuisanceWeight P1300.nuisanceScale
  positivity

/-- The atoms of the corrected reference are the weight up to a positive function of the scales. -/
theorem reference_near (h3 : BlockAtomsNear) (h4 : NuisanceAtomsNear) : OnScales fun c _ P =>
    ∃ (ok : ℕ → RawChartKey c → Prop) (ρ : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
      Full c P U ∧ ContinuousOn ρ U ∧ (∀ s ∈ U, 0 < ρ s) ∧
      KeyNear c P ok (fun j k => (completedReferenceLaw c (P j)).real {k}) (fun j k => weight c (P j) k)
        (fun s _ => ρ s) U := by
  intro c hc bound P hP hlim
  choose ok ρ U hok hU hρ hρ0 hn using h3 c hc bound P hP hlim
  obtain ⟨ok', ρ', U', hok', ⟨o', n'⟩, hρ', hρ0', hn'⟩ := h4 c hc bound P hP hlim
  have oI : IsOpen (⋂ b, U b) := isOpen_iInter_of_finite fun b => (hU b).1
  have hcont : ∀ b, ContinuousOn (ρ b) ((⋂ b, U b) ∩ U') := fun b =>
    (hρ b).mono (inter_subset_left.trans (iInter_subset _ b))
  have hcont' := hρ'.mono (inter_subset_right : (⋂ b, U b) ∩ U' ⊆ U')
  refine ⟨fun j k => (∀ b, ok b j k) ∧ ok' j k, fun s => (∏ b, ρ b s) * ρ' s, (⋂ b, U b) ∩ U', (Usual.all hok).and hok',
    ⟨oI.inter o', fun R₀ h => ?_⟩,
    (continuousOn_finsetProd _ fun b _ => hcont b).mul hcont', fun s hs =>
      mul_pos (Finset.prod_pos fun b _ => hρ0 b s (mem_iInter.1 hs.1 b)) (hρ0' s hs.2), ?_⟩
  · rw [compl_inter, compl_iInter]
    exact measure_union_null (measure_iUnion_null fun b => (hU b).2 R₀ h) (n' R₀ h)
  have hw : ∀ (b : Fin c.blocks) j (k : RawChartKey c),
      0 ≤ (headBias (compiledLayout c b) (k.1 b).1.1).toReal * P1300.blockWeight P1300.At.now c b (P j) (k.1 b) :=
    fun b j k => mul_nonneg ENNReal.toReal_nonneg (block_nonneg c b (hP j) _)
  have hw' : ∀ j (k : RawChartKey c),
      0 ≤ std (keyPair c (P j) k).2 * P1300.nuisanceWeight P1300.At.now c (P j) k.2 :=
    fun j k => mul_nonneg (std_pos _).le (nuisance_nonneg c (hP j) _)
  have key := (Near.prod Finset.univ (oI.inter o') (fun b => Near.restrict (ok' := fun j k => KeyFine c (P j) k ∧ ((∀ b, ok b j k) ∧ ok' j k))
    (fun j k h => ⟨h.1, h.2.1 b⟩) (Near.mono (hn b)
    (inter_subset_left.trans (iInter_subset _ b)))) hcont hw).mul (Near.restrict
    (fun j k h => ⟨h.1, h.2.2⟩) (Near.mono hn' inter_subset_right))
    (oI.inter o') (continuousOn_finsetProd _ fun b _ => hcont b) hcont'
    (fun j k => Finset.prod_nonneg fun b _ => hw b j k) hw'
  intro s hs K hK δ hδ
  obtain ⟨V, o, m, ev⟩ := key s hs K hK δ hδ
  refine ⟨V, o, m, ev.mono fun j hj k h₁ h₂ h₃ => ?_⟩
  have := hj k h₁ h₂ h₃
  simp only [weight_eq c (hP j) k, ← reference_atom] at this
  exact this

end CriticalFK.P1402
