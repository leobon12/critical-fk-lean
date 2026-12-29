import CriticalFK.P556Const
import CriticalFK.P543Main

/-! P556: one number for all points and directions (p. 139, conversion with ratio 1), and the way back to the germ law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P556
open I01

/-- A set without 0 and 1 is left by small disks. -/
theorem small_disk {z b p : ℂ} (hp : p ≠ 0 ∧ p ≠ 1) (hq : z + b * p ≠ 0 ∧ z + b * p ≠ 1) :
    ∃ R : ℝ, 0 < R ∧ FreeDisk z b p R := by
  have hc : Continuous fun w : ℂ => z + b * w := by fun_prop
  have hO : IsOpen ({0, 1}ᶜ ∩ (fun w : ℂ => z + b * w) ⁻¹' {0, 1}ᶜ) :=
    ((Set.toFinite _).isClosed.isOpen_compl).inter ((Set.toFinite _).isClosed.isOpen_compl.preimage hc)
  obtain ⟨R, hR, h⟩ := Metric.isOpen_iff.1 hO p ⟨by simp [hp.1, hp.2], by simp [hq.1, hq.2]⟩
  have h' : Metric.closedBall p (R/2) ⊆ _ := (Metric.closedBall_subset_ball (by linarith)).trans h
  have hK := isCompact_closedBall p (R/2)
  refine ⟨R/2, by positivity, ⟨hK, fun h0 => ?_, fun h1 => ?_⟩, hK.image hc, ?_, ?_⟩
  · exact (h' h0).1 (by simp)
  · exact (h' h1).1 (by simp)
  · rintro ⟨w, hw, e⟩
    exact (h' hw).2 (by simp only at e; simp [e])
  · rintro ⟨w, hw, e⟩
    exact (h' hw).2 (by simp only at e; simp [e])

variable {Ω : Type} [MeasurableSpace Ω]

/-- One Borel function reads the germ at p from the profiles in K, and the germ at q from the moved profiles. -/
theorem two_readings (x : RawSurfaceData Ω) (T : CostUnits) (μ : Measure (GermSample PalmSample))
    {Φ : GermSample PalmSample → ℝ} (hloc : ∀ n, @Measurable (GermSample PalmSample) ℝ
      ((germDataOf μ (T.length 0)).localProfileSigma 0 n) inferInstance Φ)
    {a b p z : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {R : ℝ} (hR : 0 < R) : ∃ G : SurfaceProfiles → ℝ, Measurable G ∧
      (∀ ω, Φ (regauge (recentering a p) (chartSample .marks x ω)) =
        G (restrictProfiles (Metric.closedBall p R) (surfaceProfiles .marks x T ω))) ∧
      ∀ ω, Φ (regauge (recentering (a * b⁻¹) (z + b * p)) (chartSample .marks x ω)) =
        G (movedProfiles z b (Metric.closedBall p R) (surfaceProfiles .marks x T ω)) := by
  have hn : 0 < ‖a⁻¹‖ := norm_pos_iff.2 (inv_ne_zero ha)
  obtain ⟨r, hr, hrR⟩ : ∃ r : ℝ, 0 < r ∧ ‖a⁻¹‖ * r < R := by
    refine ⟨R / (2 * ‖a⁻¹‖), by positivity, ?_⟩
    have key : ∀ c : ℝ, 0 < c → c * (R / (2 * c)) = R/2 := fun c hc => by field_simp
    rw [key _ hn]; linarith
  obtain ⟨G, hG, e⟩ := germ_read μ T hloc hr
  refine ⟨G ∘ P705.readCompact p a⁻¹ (Metric.closedBall 0 r) (Metric.closedBall p R),
    hG.comp (P705.readCompact_measurable _ _ _ _), fun ω => ?_, fun ω => ?_⟩
  · rw [e .marks Ω x ω _ (fun _ _ => rfl) a p ha, surfaceProfiles, moved_local _ _ T p hrR subset_rfl]
    rfl
  · rw [e .marks Ω x ω _ (fun _ _ => rfl) (a * b⁻¹) (z + b * p) (mul_ne_zero ha (inv_ne_zero hb)), surfaceProfiles]
    have h1 := moved_comp (surfaceStage x ω) (surfaceMap .marks x ω) T z p ha hb hrR (isCompact_closedBall p R) subset_rfl
    have h2 : (a * b⁻¹)⁻¹ = b * a⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
    rw [h2, ← h1]
    rfl

/-- Two conditional laws which agree along a coupling carry the same number. -/
theorem same_number {E F W : Type} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace W] [StandardBorelSpace W]
    [Nonempty W] {μ : Measure E} [IsProbabilityMeasure μ] {V : E → F} (hV : AEMeasurable V μ) {X Y : E → W}
    (hX : Measurable X) (hY : Measurable Y) {G : W → ℝ} (hG : Measurable G) {c c' : ℝ} (h : ∀ᵐ s ∂μ, G (Y s) = c)
    (h' : ∀ᵐ s ∂μ, G (X s) = c') {Q : Measure (F × F)} (q1 : Q.map Prod.fst ≪ μ.map V) (q2 : μ.map V ≪ Q.map Prod.fst)
    (q3 : Q.map Prod.snd ≪ μ.map V) (hQ : ∀ᵐ q ∂Q, condDistrib Y V μ q.2 = condDistrib X V μ q.1) : c = c' := by
  have vY := kernel_value μ hV hY.aemeasurable hG (M := fun _ => c) measurable_const h
  have vX := kernel_value μ hV hX.aemeasurable hG (M := fun _ => c') measurable_const h'
  have hne : IsProbabilityMeasure (μ.map V) := (Measure.isProbabilityMeasure_map_iff hV).2 inferInstance
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [Measure.map_zero] at q2
    exact (IsProbabilityMeasure.ne_zero (μ.map V)) (Measure.absolutelyContinuous_zero_iff.1 q2)
  have : NeZero Q := ⟨hQ0⟩
  obtain ⟨y, ⟨y1, y2⟩, y3⟩ := ((hQ.and (ae_of_ae_map measurable_snd.aemeasurable (q3.ae_le vY))).and
    (ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le vX))).exists
  rw [y1] at y2
  obtain ⟨v, v1, v2⟩ := (y2.and y3).exists
  exact v1.symm.trans v2

/-- **The values at two places are equal.** -/
theorem value_eq (hU : U8_2_conversion_actual) (hF : FieldInputMeasurable) {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {T : CostUnits} (hT : T.Positive) (hl : HasSurfaceLimits x T) {Φ : GermSample PalmSample → ℝ}
    (hloc : ∀ n, @Measurable (GermSample PalmSample) ℝ
      ((germDataOf (rawGermLaw x) (T.length 0)).localProfileSigma 0 n) inferInstance Φ)
    {a a' p q : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hp : p ≠ 0 ∧ p ≠ 1) (hq : q ≠ 0 ∧ q ≠ 1) {c c' : ℝ}
    (h : IsValue x Φ a p c) (h' : IsValue x Φ a' q c') : c = c' := by
  have := (P589.surface_core _ x hx).1
  obtain ⟨hprob, hfst, hW, -, -⟩ := hF .free Ω x hx .marks (by decide)
  have hprof : Measurable (surfaceProfiles .marks x T) := (hl .marks).2.1
  obtain ⟨b, hb, e1⟩ : ∃ b : ℂ, b ≠ 0 ∧ a * b⁻¹ = a' :=
    ⟨a * a'⁻¹, mul_ne_zero ha (inv_ne_zero ha'), by field_simp⟩
  obtain ⟨z, e2⟩ : ∃ z : ℂ, z + b * p = q := ⟨q - b * p, by ring⟩
  subst e1
  subst e2
  obtain ⟨R, hR, hfree⟩ := small_disk (z := z) (b := b) hp hq
  obtain ⟨G, hG, eY, eX⟩ := two_readings x T (rawGermLaw x) hloc (z := z) (p := p) ha hb (half_pos hR)
  have up {f : Ω → ℝ} {c : ℝ} (h : ∀ᵐ ω ∂x.primary.law, f ω = c) : ∀ᵐ s ∂surfaceLaw .marks x, f s.1 = c := by
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨Q, q1, q2, q3, hQ⟩ := hU Ω Ω x x T 1 hx hx hT hl hl one_pos
    (tendsto_const_nhds.congr fun j => (div_self ((hx.1.1.1.2.1 j).1).ne').symm) z b (Metric.closedBall p (R/2)) p R hb
    (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (by linarith)) hfree
  have m1 : Measurable fun s : Ω × S10.WallSample => movedProfiles z b (Metric.closedBall p (R/2)) (surfaceProfiles .marks x T s.1) :=
    (P701.movedProfiles_measurable z b _).comp (hprof.comp measurable_fst)
  have m2 : Measurable fun s : Ω × S10.WallSample => restrictProfiles (Metric.closedBall p (R/2)) (surfaceProfiles .marks x T s.1) :=
    (P599.restrictProfiles_measurable _).comp (hprof.comp measurable_fst)
  have h1 := up (h.mono fun ω hω => (eY ω).symm.trans hω)
  have h2 := up (h'.mono fun ω hω => (eX ω).symm.trans hω)
  have h3 := hQ.mono fun q hq => hq.2
  refine same_number (μ := surfaceLaw .marks x) (V := fieldInput x) hW m1 m2 hG h1 h2 (Q := Q) q1 q2 q3 h3

/-- **One number for all directions and almost all points**, chart `marks`. -/
theorem one_value (h0 : GermZeroOne) (h2 : P1432.Gap2) (hb : SurfaceBlockExtractionExists) (hr : L7_20_readout_actual)
    (hk : L7_20_kernels_actual) (hp : L7_20_product_actual) (hc : ChartsFromInput) (hU : U8_2_conversion_actual)
    (hF : FieldInputMeasurable) {x : RawSurfaceData Ω} (hx : IsSurface .free x) {T : CostUnits} (hT : T.Positive)
    (hl : HasSurfaceLimits x T) {Φ : GermSample PalmSample → ℝ} (hΦ : Measurable Φ) (hB : ∃ B : ℝ, ∀ s, |Φ s| ≤ B)
    (hloc : ∀ n, @Measurable (GermSample PalmSample) ℝ
      ((germDataOf (rawGermLaw x) (T.length 0)).localProfileSigma 0 n) inferInstance Φ) :
    ∃ c, ∀ a : ℂ, a ≠ 0 → ∀ᵐ z ∂(volume : Measure ℂ), IsValue x Φ a z c := by
  have hfix := fun a (ha : a ≠ (0:ℂ)) => fixed_value h0 h2 hb hr hk hp hc hx hT hl hΦ hB hloc ha
  have hfree : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 ∧ z ≠ 1 :=
    (Measure.ae_ne volume (0:ℂ)).and (Measure.ae_ne volume (1:ℂ))
  obtain ⟨p, ⟨c, hpc⟩, hp'⟩ := ((hfix 1 one_ne_zero).and hfree).exists
  refine ⟨c, fun a ha => ?_⟩
  refine ((hfix a ha).and hfree).mono fun z hz => ?_
  obtain ⟨⟨c', h1⟩, h2⟩ := hz
  have e : c = c' := value_eq hU hF hx hT hl hloc (a := 1) (a' := a) (p := p) (q := z) one_ne_zero ha hp' h2 hpc h1
  exact e ▸ h1

theorem ae_bind_map {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] (μ : Measure X)
    (κ : X → Measure A) (f : X → A → B) (hK : AEMeasurable (fun ω => (κ ω).map (f ω)) μ) (hf : ∀ ω, Measurable (f ω))
    {E : Set B} (hE : MeasurableSet E) (hp : ∀ᵐ ω ∂μ, ∀ a, f ω a ∈ E) : ∀ᵐ s ∂μ.bind fun ω => (κ ω).map (f ω), s ∈ E := by
  refine ae_iff.2 ?_
  change (μ.bind fun ω => (κ ω).map (f ω)) Eᶜ = 0
  rw [Measure.bind_apply hE.compl hK]
  refine (lintegral_congr_ae (hp.mono fun ω hω => ?_)).trans lintegral_zero
  exact ae_iff.1 ((ae_map_iff (hf ω).aemeasurable hE).2 (ae_of_all _ hω))

/-- From the sample space to the germ law. -/
theorem ae_rawGermLaw (h : FieldCompanionExtension) (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x)
    {E : Set (GermSample PalmSample)} (hE : MeasurableSet E)
    (hp : ∀ᵐ ω ∂x.primary.law, ∀ w, P543.sampleOf x ω w ∈ E) : ∀ᵐ s ∂rawGermLaw x, s ∈ E := by
  have : IsMarkovKernel fieldCompanionKernel := h.1
  have hs : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have hr : Measurable x.realField := Lib.N25_2.measurable_shiftMap.comp
    (((P11.measurable_localField 2).comp (hs.comp hx.1.2.1.fst.fst.fst)).prodMk hx.1.2.2.1)
  have hc : Measurable (fun ω => fun j => (⟨primaryCoordinate x.primary ω j,
      (primaryCoordinate x.primary ω j).continuous⟩ : I01.SphereMap)) :=
    measurable_pi_iff.2 fun j => (hx.2.1 j).1
  have hf : Measurable (fun ω => fun j => x.primary.finite j ω) :=
    measurable_pi_iff.2 fun j => (hx.1.1.1.2.1 j).2.1
  have hm : Measurable (fun q : Ω × S10.WallSample => P543.sampleOf x q.1 q.2) :=
    ((hr.comp measurable_fst |>.prodMk measurable_snd.fst).prodMk
      ((hc.comp measurable_fst).prodMk (hf.comp measurable_fst)))
  have hK := P555.measurable_kernel_readout fieldCompanionKernel hx.1.2.1.fst.fst hm
  exact ae_bind_map _ _ _ hK.aemeasurable (fun ω => hm.comp measurable_prodMk_left) hE hp

end CriticalFK.P556
