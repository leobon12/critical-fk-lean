import CriticalFK.P1622Defs

/-! P1622: the repaired text (`TwinWeyl`) is enough for Lemma 7.26. The kernels of L7.21 read a chart through its local type, so two charts of one local type
with the same places and converted values give one kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1622
open I01 P701 P1621

/-- The number of the local type is the same for twins. -/
theorem localNumber_eq {e e' : LocalChartType} (h : SameLocal e e') : localNumber e = localNumber e' := by
  unfold localNumber
  congr 1
  ext n
  exact exists_congr fun q => and_congr_right fun _ => ⟨P887.same_trans (P887.same_symm h),P887.same_trans h⟩

/-- `P701.kernels_of_signature` for twins. -/
theorem kernels_of_twins {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (h21 : L7_21_kernels_actual) {κ κ' : SurfaceKind} {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} [IsFiniteMeasure x.primary.law] [IsFiniteMeasure y.primary.law] {Φ : UnitReading}
    {T : CostUnits} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} (hΦ : IsProfileReading Φ)
    (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) (hy : IsSurfaceBlocks κ' y T (stageReaders Φ T) N) (ht : 0 < t)
    (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {K : Set ℂ} (hK : IsCompact K)
    {U : Window} (Λ : Measure ((Ω × MosaicMarks) × (Ω' × MosaicMarks)))
    (h1 : Λ.map Prod.fst ≪ x.primary.law.prod mosaicMarkLaw) (h2 : Λ.map Prod.snd ≪ y.primary.law.prod mosaicMarkLaw) :
    ∀ᵐ q ∂Λ, (∃ e e', TwinPieces x y 0 1 K U e e' q ∧ TwinValues t L N e e' q) →
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks x T ω)) (surfaceInput x) x.primary.law
          (surfaceInput x q.1.1) =
        condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks y T ω)) (surfaceInput y) y.primary.law
          (surfaceInput y q.2.1) := by
  obtain ⟨Q, Q', -, -, hQ, ha, hb⟩ := h21 κ κ' Ω Ω' x y Φ T L N t hΦ hx hy ht hr .marks (by decide) K hK
  have a1 := all_charts hx fun c hc hR b => ha c hc (fun _ _ => hR) b
  have b1 := all_charts hy fun c hc hR b => hb c hc (fun _ _ => hR) b
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le a1),
    ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le b1)] with q ha hb
  rintro ⟨e, e', ⟨hc, hc', hl, g1, g2, -, hp, -⟩, he⟩
  have hi : (fun w : ℂ => 0 + 1 * w) '' K = K := by simp
  rw [hi] at g1
  rw [ha e.1 e.2 hc.1 hc.2.1 g1, hb e'.1 e'.2 hc'.1 hc'.2.1 g2, ← hQ]
  congr 1
  refine Prod.ext (localNumber_eq hl) (Prod.ext he.symm ?_)
  change blockPlaces .marks x e.1 e.2 q.1 = blockPlaces .marks y e'.1 e'.2 q.2
  have hid : affineSphere 0 1 = id := by
    have : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
    rw [affineSphere, this]; exact OnePoint.map_id
  rw [blockPlaces_eq, blockPlaces_eq]
  funext r i
  rw [hp r, hid]; rfl

/-- **Lemma 7.26 from the repaired text**: the proof of `P1621.L7_26_of_pairs` with twins. -/
theorem L7_26_of_twins (hc : StandardBlocks) (hv : PairReaders) (hE : Installed) (hs : TwinWeyl) (he : TwinEntries)
    (h20 : L7_20_readout_actual) (h21 : L7_21_kernels_actual) (hi : FieldInputMeasurable) : L7_26_repaired := by
  intro κ κ' Ω Ω' _ _ x y T t hx hy hT lx ly ht hr K U hK hKU P hP p1 p2 hae
  obtain ⟨Φ, hΦ⟩ := h20
  obtain ⟨r, Ω₁, Ω₂, _, _, _, _, x', y', L, N, hmono, sx, sy, ex, ey, bx, by'⟩ :=
    hc κ κ' Ω Ω' x y T Φ hx hy hT lx ly hΦ
  have fx := input_congr hi hx bx.1 lx bx.2.2.1 ex
  have fy := input_congr hi hy by'.1 ly by'.2.2.1 ey
  have dx := experiment_congr hi hx bx.1 lx bx.2.2.1 ex K U
  have dy := experiment_congr hi hy by'.1 ly by'.2.2.1 ey K U
  have gx : fieldsLaw x' = fieldsLaw x := by unfold fieldsLaw; rw [fx]
  have gy : fieldsLaw y' = fieldsLaw y := by unfold fieldsLaw; rw [fy]
  have hr' : Tendsto (fun j => y'.primary.scale j / x'.primary.scale j) atTop (𝓝 t) := by
    rw [sx, sy]; exact hr.comp hmono.tendsto_atTop
  obtain ⟨Λ, hΛ, c1, c2, hch⟩ := hs (κ.restrict r) (κ'.restrict r) Ω₁ Ω₂ x' y' _ _ _ _ L N t bx by'
    (hE _ _ x' bx.1) (hE _ _ y' by'.1) (hv _ _ Ω₁ Ω₂ x' y' _ _ _ _ L N bx by') ht hr'
    K U hK hKU P hP (gx ▸ p1) (gy ▸ p2) hae
  obtain ⟨am, a1, a2, a3, a4, a5⟩ := inputs_facts hi bx.1 by'.1 hΛ
  have ix := (P589.surface_core _ x' bx.1).1
  have iy := (P589.surface_core _ y' by'.1).1
  have jx := (hi _ _ x' bx.1 .marks (by decide)).1
  have jy := (hi _ _ y' by'.1 .marks (by decide)).1
  refine ⟨inputs x' y' Λ, a1, fx ▸ a4, fy ▸ a5, fun h => ?_, fun h => ?_, ?_⟩
  · rw [a2, ← fx]; exact c1 (gx ▸ h)
  · rw [a3, ← fy]; exact c2 (gy ▸ h)
  rw [← dx, ← dy]
  have hm : MeasurableSet {q : FieldInput × FieldInput | ∀ a,
      (profileExperiment .marks x' (T.restrict r) K U).fullKernel a q.1 =
        (profileExperiment .marks y' (T.restrict r) K U).fullKernel a q.2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => kernel_eq_measurable _ _
  refine (ae_map_iff am hm).2 ?_
  obtain ⟨l0, l1, l2⟩ := lift_charts hi bx.1 by'.1 hΛ
  have hcm : Measurable (Prod.map (ptChart : Pt Ω₁ → _) (ptChart : Pt Ω₂ → _)) :=
    ptChart_measurable.prodMap ptChart_measurable
  -- the real fields agree on U
  have hloc : ∀ᵐ q ∂Λ, restrictField U (realMarks y' q.2.1.1) = restrictField U
      (shift (MoT.S03F1.comp ⊤ (fun w => 0 + 1 * w) (realMarks x' q.1.1.1)) (2 * Real.log ‖(1 : ℂ)‖ + -Real.log t)) := by
    filter_upwards [fields_ae hi bx.1 by'.1 hΛ hae] with q h
    obtain ⟨-, f, hf, hq⟩ := h
    have h1 : realMarks y' q.2.1.1 = realMarks x' q.1.1.1 + regular ⊤ f := hq
    rw [h1, restrict_change hf, comp_id]
    simp
  have hent := he (κ.restrict r) (κ'.restrict r) Ω₁ Ω₂ x' y' _ _ _ _ L N t bx by' ht hr' 0 1 K U one_ne_zero hK hKU
    (Pt Ω₁ × Pt Ω₂) Λ (Prod.map ptChart ptChart) hΛ.prob hcm
    (by rw [Measure.map_map measurable_fst hcm] at l1; exact l1)
    (by rw [Measure.map_map measurable_snd hcm] at l2; exact l2) hloc
  have hker := ae_of_ae_map hcm.aemeasurable
    (kernels_of_twins h21 hΦ bx by' ht hr' hK (U := U) (Λ.map (Prod.map ptChart ptChart)) l1 l2)
  have ux := (left_quasi hΛ).ae (P704.given_fieldInput hi bx.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (bx.2.2.1 .marks).2.1))
  have uy := (right_quasi hΛ).ae (P704.given_fieldInput hi by'.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (by'.2.2.1 .marks).2.1))
  have hX := (hi _ _ x' bx.1 .marks (by decide)).2.2.1
  have hY := (hi _ _ y' by'.1 .marks (by decide)).2.2.1
  have vx := (left_quasi hΛ).ae (ae_of_ae_map hX (fullKernel_ae hi bx.1 bx.2.2.1 K U))
  have vy := (right_quasi hΛ).ae (ae_of_ae_map hY (fullKernel_ae hi by'.1 by'.2.2.1 K U))
  filter_upwards [hch, hent, hker, ux, uy, vx, vy] with q ⟨e, e', hp, hn⟩ h1 h2 h3 h4 h5 h6 a
  refine (h5 a).trans (Eq.trans ?_ (h6 a).symm)
  refine congrArg (fun m : Measure SurfaceProfiles => m.map fun w => w a) ?_
  exact h3.trans ((h2 ⟨e, e', hp, h1 e e' hp hn⟩).trans h4.symm)

end CriticalFK.P1622
#print axioms CriticalFK.P1622.L7_26_of_twins
