import CriticalFK.P149CornerUniqueness

/-! Finite measures on paths which die at their lifetime are determined by their
surviving prefixes, at large horizons. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S07 P145

theorem measure_eq_of_cylinders {Q N : Measure CornerPath} [IsFiniteMeasure Q]
    {T : ℝ≥0} (hdeadQ : ∀ᵐ v ∂Q, ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0)
    (hdeadR : ∀ᵐ v ∂N, ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0)
    (hTQ : ∀ᵐ v ∂Q, (T : ℝ≥0∞) < v.1) (hTR : ∀ᵐ v ∂N, (T : ℝ≥0∞) < v.1)
    (h : ∀ t, T ≤ t → ∀ A : Set RawPath, MeasurableSet A →
      Q {v | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A} =
        N {v | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A}) : Q = N := by
  obtain ⟨GQ, hGQ, hq, hqdead⟩ := P149.full_measurable_subset hdeadQ
  obtain ⟨GR, hGR, hr, hrdead⟩ := P149.full_measurable_subset hdeadR
  let G := GQ ∪ GR
  have hG : MeasurableSet G := hGQ.union hGR
  have hdead : ∀ v ∈ G, ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0 :=
    fun v hv => hv.elim (hqdead v) (hrdead v)
  have hmap : ∀ M : Measure CornerPath, (∀ᵐ v ∂M, v ∈ G) →
      (M.comap (Subtype.val : G → CornerPath)).map Subtype.val = M := fun M hM => by
    rw [(MeasurableEmbedding.subtype_coe hG).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hM
  have hmapQ := hmap Q (hq.mono fun _ hv => Or.inl hv)
  have hmapR := hmap N (hr.mono fun _ hv => Or.inr hv)
  have hval : ∀ M : Measure CornerPath, (∀ᵐ v ∂M, v ∈ G) → ∀ B : Set CornerPath,
      MeasurableSet B → M.comap (Subtype.val : G → CornerPath) (Subtype.val ⁻¹' B) = M B :=
    fun M hM B hB => by
      rw [← Measure.map_apply measurable_subtype_coe hB, hmap M hM]
  -- cylinders at every horizon
  have hall : ∀ (t : ℝ≥0) (A : Set RawPath), MeasurableSet A →
      Q {v | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A} =
        N {v | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A} := by
    intro t A hA
    rcases le_total T t with ht | ht
    · exact h t ht A hA
    · have key : ∀ M : Measure CornerPath, (∀ᵐ v ∂M, (T : ℝ≥0∞) < v.1) →
          M {v | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A} =
          M {v | (T : ℝ≥0∞) < v.1 ∧ stopPath T v.2 ∈ stopPath t ⁻¹' A} := fun M hM => by
        refine measure_congr ?_
        filter_upwards [hM] with v hv
        refine propext ?_
        change ((t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A) ↔
          ((T : ℝ≥0∞) < v.1 ∧ stopPath t (stopPath T v.2) ∈ A)
        rw [P149.stopPath_stopPath ht]
        exact and_congr_left fun _ => ⟨fun _ => hv, fun _ =>
          (ENNReal.coe_le_coe.2 ht).trans_lt hv⟩
      rw [key Q hTQ, key N hTR]
      exact h T le_rfl _ (measurable_stopPath t hA)
  have hfin : IsFiniteMeasure (Q.comap (Subtype.val : G → CornerPath)) := by
    refine ⟨?_⟩
    have := hval Q (hq.mono fun _ hv => Or.inl hv) univ .univ
    rw [preimage_univ] at this
    rw [this]; exact measure_lt_top _ _
  have he : Q.comap (Subtype.val : G → CornerPath) = N.comap Subtype.val := by
    apply ext_of_generate_finite (P149.survivingCylinders G)
      (P149.survivingCylinders_generate G hdead) (P149.survivingCylinders_pi G)
    · rintro B ⟨t, A, hA, rfl⟩
      have hB : MeasurableSet {v : CornerPath | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurable_stopPath t).comp measurable_snd hA)
      have e1 := hval Q (hq.mono fun _ hv => Or.inl hv) _ hB
      have e2 := hval N (hr.mono fun _ hv => Or.inr hv) _ hB
      exact e1.trans ((hall t A hA).trans e2.symm)
    · have e1 := hval Q (hq.mono fun _ hv => Or.inl hv) univ .univ
      have e2 := hval N (hr.mono fun _ hv => Or.inr hv) univ .univ
      rw [preimage_univ] at e1 e2
      rw [e1, e2]
      have k : ∀ M : Measure CornerPath, (∀ᵐ v ∂M, (T : ℝ≥0∞) < v.1) →
          M univ = M {v | (T : ℝ≥0∞) < v.1 ∧ stopPath T v.2 ∈ (univ : Set RawPath)} :=
        fun M hM => by
          refine measure_congr ?_
          filter_upwards [hM] with v hv
          exact propext ⟨fun _ => ⟨hv, mem_univ _⟩, fun _ => mem_univ v⟩
      rw [k Q hTQ, k N hTR]
      exact h T le_rfl univ .univ
  rw [← hmapQ, ← hmapR, he]

/-- The abstract limit: the functions agree in the end on `E`, and the rest is small. -/
theorem lintegral_tendsto_of_eventually {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ≥0∞} {F₀ : Ω → ℝ≥0∞} {G : ℕ → Set Ω} {G₀ E : Set Ω}
    (hF : ∀ n, AEMeasurable (F n) μ) (hE : NullMeasurableSet E μ)
    (hG : ∀ n, NullMeasurableSet (G n) μ) (h1 : ∀ n x, F n x ≤ (G n).indicator 1 x)
    (h0 : ∀ x ∉ E, F₀ x = 0) (hGE : G₀ ⊆ E)
    (hev : ∀ᵐ x ∂μ, x ∈ E → ∀ᶠ n in atTop, F n x = F₀ x ∧ (x ∈ G n ↔ x ∈ G₀))
    (hm : Tendsto (fun n => μ (G n)) atTop (𝓝 (μ G₀))) :
    Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ x, F₀ x ∂μ)) := by
  have hle1 : ∀ n x, F n x ≤ 1 := fun n x =>
    (h1 n x).trans (indicator_le_self' (fun _ _ => zero_le_one) x)
  -- on `E`
  have lim : ∀ (f : ℕ → Ω → ℝ≥0∞) (f₀ : Ω → ℝ≥0∞), (∀ n, AEMeasurable (f n) μ) →
      (∀ n x, f n x ≤ 1) → (∀ᵐ x ∂μ, x ∈ E → ∀ᶠ n in atTop, f n x = f₀ x) →
      Tendsto (fun n => ∫⁻ x in E, f n x ∂μ) atTop (𝓝 (∫⁻ x in E, f₀ x ∂μ)) := by
    intro f f₀ hf hf1 he
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
      (fun n => (hf n).restrict) (fun n => ae_of_all _ (hf1 n)) ?_ ?_
    · rw [lintegral_one]; exact measure_ne_top _ _
    · exact (ae_restrict_iff'₀ hE).2 (he.mono fun x hx hxE =>
        tendsto_const_nhds.congr' ((hx hxE).mono fun n hn => hn.symm))
  have l1 := lim F F₀ hF hle1 (hev.mono fun x hx hxE => (hx hxE).mono fun n hn => hn.1)
  have l2 := lim (fun n => (G n).indicator 1) (G₀.indicator 1)
    (fun n => aemeasurable_const.indicator₀ (hG n))
    (fun n x => indicator_le_self' (fun _ _ => zero_le_one) x)
    (hev.mono fun x hx hxE => (hx hxE).mono fun n hn => by
      by_cases h : x ∈ G₀
      · rw [indicator_of_mem h, indicator_of_mem (hn.2.2 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hn.2.1 h'))])
  -- the masses
  have e2 : ∀ n, ∫⁻ x in E, (G n).indicator 1 x ∂μ = μ (G n ∩ E) := fun n => by
    rw [lintegral_indicator_one₀ ((hG n).mono_ac Measure.restrict_le_self.absolutelyContinuous),
      Measure.restrict_apply₀' hE]
  have hS : ∫⁻ x in E, F₀ x ∂μ = ∫⁻ x, F₀ x ∂μ := by
    rw [← lintegral_indicator₀ hE]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ E
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, h0 x h]
  have hGnull : NullMeasurableSet G₀ μ := by
    have hI : AEMeasurable (G₀.indicator (1 : Ω → ℝ≥0∞)) μ := by
      have hEi : ∀ n, AEMeasurable (E.indicator ((G n).indicator (1 : Ω → ℝ≥0∞))) μ :=
        fun n => (aemeasurable_const.indicator₀ (hG n)).indicator₀ hE
      refine aemeasurable_of_tendsto_metrizable_ae atTop hEi ?_
      filter_upwards [hev] with x hx
      by_cases hxE : x ∈ E
      · refine tendsto_const_nhds.congr' ((hx hxE).mono fun n hn => ?_)
        change G₀.indicator 1 x = E.indicator ((G n).indicator 1) x
        rw [indicator_of_mem hxE]
        by_cases h : x ∈ G₀
        · rw [indicator_of_mem h, indicator_of_mem (hn.2.2 h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hn.2.1 h'))]
      · rw [indicator_of_notMem (fun h => hxE (hGE h))]
        simp only [indicator_of_notMem hxE]
        exact tendsto_const_nhds
    have := hI.nullMeasurable (measurableSet_singleton (1 : ℝ≥0∞))
    convert this using 1
    ext x
    by_cases h : x ∈ G₀ <;> simp [h]
  have e3 : ∫⁻ x in E, G₀.indicator 1 x ∂μ = μ G₀ := by
    rw [lintegral_indicator_one₀ (hGnull.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      Measure.restrict_apply₀' hE, inter_eq_left.2 hGE]
  simp only [e2] at l2
  rw [e3] at l2
  have hdiff : Tendsto (fun n => μ (G n \ E)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub hm l2 (Or.inl (measure_ne_top μ G₀))
    rw [tsub_self] at h
    refine h.congr fun n => ?_
    rw [← measure_inter_add_sdiff₀ (G n) hE, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  rw [← hS]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l1 (by simpa using l1.add hdiff)
    (fun n => setLIntegral_le_lintegral _ _) fun n => ?_
  change ∫⁻ x, F n x ∂μ ≤ ∫⁻ x in E, F n x ∂μ + μ (G n \ E)
  have hsplit : μ.restrict E + μ.restrict Eᶜ = μ := by
    have := Measure.restrict_inter_add_sdiff₀ univ hE
    rwa [univ_inter, ← compl_eq_univ_sdiff, Measure.restrict_univ] at this
  have hsum : ∫⁻ x, F n x ∂μ = ∫⁻ x in E, F n x ∂μ + ∫⁻ x in Eᶜ, F n x ∂μ := by
    rw [← lintegral_add_measure, hsplit]
  rw [hsum]
  gcongr
  calc ∫⁻ x in Eᶜ, F n x ∂μ ≤ ∫⁻ x in Eᶜ, (G n).indicator 1 x ∂μ := lintegral_mono (h1 n)
    _ = μ (G n \ E) := by
      rw [lintegral_indicator_one₀ ((hG n).mono_ac Measure.restrict_le_self.absolutelyContinuous),
        Measure.restrict_apply₀' hE.compl, sdiff_eq]

#print axioms measure_eq_of_cylinders
#print axioms lintegral_tendsto_of_eventually
end CriticalFK.P756
