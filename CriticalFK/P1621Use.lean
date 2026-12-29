import CriticalFK.P1621Pairs
import CriticalFK.P701Conv

/-! P1621: `PairReaders` is enough for the plan of P701. `PairWeyl` and `PairBalls` are `P701.SharedWeyl` and `P701.SharedBalls` with
readers of the two given surfaces as hypothesis, in place of `ViewData.IsUniversal`. The two proofs are those of P701 (`P701Weyl`,
`P701Conv`), word for word but for the one line in which the readers are handed over. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1621
open I01 P701

/-- `P701.SharedWeyl` with readers of the two surfaces. -/
def PairWeyl : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    (∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
      P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw y →
      (∀ᵐ p ∂P, p.1.2 = p.2.2 ∧ ∃ f, IsWeylChange U (-Real.log t) f ∧ p.2.1 = p.1.1 + regular ⊤ f) →
      ∃ Λ : Measure (Pt Ω × Pt Ω'), IsLift x y P Λ ∧
        (fieldsLaw x ≪ P.map Prod.fst → fieldInputLaw .marks x ≪ Λ.map fun q => ptInput x q.1) ∧
        (fieldsLaw y ≪ P.map Prod.snd → fieldInputLaw .marks y ≪ Λ.map fun q => ptInput y q.2) ∧
        ∀ᵐ q ∂Λ, ∃ c b, SamePieces x y 0 1 K U c b (ptChart q.1,ptChart q.2) ∧
          SameNames L N c b (ptChart q.1,ptChart q.2)

/-- `P701.SharedBalls` with readers of the two surfaces. -/
def PairBalls : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N →
    (∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) → Tendsto ρ atTop (𝓝 0) →
      (∀ n, ∀ s ∈ S, Disjoint (Metric.closedBall s (ρ n)) (U : Set ℂ)) →
    ∀ P : ℕ → Measure (Fields × Fields), (∀ n, IsProbabilityMeasure (P n) ∧
      (P n).map Prod.fst ≪ fieldsLaw x ∧ fieldsLaw x ≪ (P n).map Prod.fst ∧ (P n).map Prod.snd ≪ fieldsLaw y ∧
      ∀ᵐ p ∂P n, BallChange S (ρ n) z a t p.1 p.2) →
      ∃ Λ : ℕ → Measure (Pt Ω × Pt Ω'), (∀ n, IsLift x y (P n) (Λ n) ∧
          ∀ᵐ q ∂Λ n, ∃ c b, SamePieces x y z a K U c b (ptChart q.1,ptChart q.2) ∧
            SameNames L N c b (ptChart q.1,ptChart q.2)) ∧
        fieldInputLaw .marks x ≪ Measure.sum fun n => (Λ n).map fun q => ptInput x q.1

/-- Lemma 7.26 from readers of pairs. -/
theorem L7_26_of_pairs (hc : CommonBlocks) (hv : PairReaders) (hs : PairWeyl) (he : EntriesFromPlaces)
    (h20 : L7_20_readout_actual) (h21 : L7_21_kernels_actual) (hi : FieldInputMeasurable) : L7_26_repaired := by
  intro κ κ' Ω Ω' _ _ x y T t hx hy hT lx ly ht hr K U hK hKU P hP p1 p2 hae
  obtain ⟨Φ, hΦ⟩ := h20
  obtain ⟨r, Ω₁, Ω₂, _, _, x', y', L, N, hmono, sx, sy, ex, ey, bx, by'⟩ :=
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
    (hv _ _ Ω₁ Ω₂ x' y' _ _ _ _ L N bx by') ht hr'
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
    (kernels_of_signature h21 hΦ bx by' ht hr' hK (U := U) (Λ.map (Prod.map ptChart ptChart)) l1 l2)
  have ux := (left_quasi hΛ).ae (P704.given_fieldInput hi bx.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (bx.2.2.1 .marks).2.1))
  have uy := (right_quasi hΛ).ae (P704.given_fieldInput hi by'.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (by'.2.2.1 .marks).2.1))
  have hX := (hi _ _ x' bx.1 .marks (by decide)).2.2.1
  have hY := (hi _ _ y' by'.1 .marks (by decide)).2.2.1
  have vx := (left_quasi hΛ).ae (ae_of_ae_map hX (fullKernel_ae hi bx.1 bx.2.2.1 K U))
  have vy := (right_quasi hΛ).ae (ae_of_ae_map hY (fullKernel_ae hi by'.1 by'.2.2.1 K U))
  filter_upwards [hch, hent, hker, ux, uy, vx, vy] with q ⟨c, b, hp, hn⟩ h1 h2 h3 h4 h5 h6 a
  refine (h5 a).trans (Eq.trans ?_ (h6 a).symm)
  refine congrArg (fun m : Measure SurfaceProfiles => m.map fun w => w a) ?_
  exact h3.trans ((h2 ⟨c, b, hp, h1 c b hp hn⟩).trans h4.symm)

/-- The conversion of p.139 from readers of pairs. -/
theorem U8_2_conversion_of_pairs (hc : CommonBlocks) (hv : PairReaders) (hs : PairBalls) (he : EntriesFromPlaces)
    (hm : MovedKernels) (hz : ZoomPlane) (h20 : P701.MovingReadout) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (hB : P705.BothColours)
    (hi : FieldInputMeasurable) : U8_2_conversion_repaired := by
  intro Ω Ω' _ _ x y T t hx hy hT lx ly ht hr _ _ z a K c R ha hK hKU hfree U X Y
  obtain ⟨Φ, hΦ, hΨ⟩ := h20
  obtain ⟨r, Ω₁, Ω₂, _, _, x', y', L, N, hmono, sx, sy, ex, ey, bx, by'⟩ :=
    hc .free .free Ω Ω' x y T Φ hx hy hT lx ly hΦ
  have fx := input_congr hi hx bx.1 lx bx.2.2.1 ex
  have fy := input_congr hi hy by'.1 ly by'.2.2.1 ey
  have ix := (P589.surface_core _ x' bx.1).1
  have iy := (P589.surface_core _ y' by'.1).1
  have jx := (hi _ _ x' bx.1 .marks (by decide)).1
  have jy := (hi _ _ y' by'.1 .marks (by decide)).1
  have kx := cond_congr hi hx bx.1 lx bx.2.2.1 ex (movedProfiles_measurable z a K)
  have ky := cond_congr hi hy by'.1 ly by'.2.2.1 ey (P704.restrictProfiles_measurable K)
  have hr' : Tendsto (fun j => y'.primary.scale j / x'.primary.scale j) atTop (𝓝 t) := by
    rw [sx, sy]; exact hr.comp hmono.tendsto_atTop
  obtain ⟨S, ρ, hρ, hρ0, hS, P, hP⟩ := hz z a t c R ha ht hfree
  obtain ⟨cx1, cx2⟩ := fieldsLaw_class hC hU hi hB (show IsSurface .free x' from bx.1)
  obtain ⟨cy1, cy2⟩ := fieldsLaw_class hC hU hi hB (show IsSurface .free y' from by'.1)
  rw [realLaw_free] at cx1 cx2 cy1 cy2
  obtain ⟨Λ, hΛ, cov⟩ := hs Ω₁ Ω₂ x' y' _ _ _ _ L N t bx by'
    (hv _ _ Ω₁ Ω₂ x' y' _ _ _ _ L N bx by') ht hr' z a K U ha hK hKU S ρ hρ hρ0 hS P fun n =>
    ⟨(hP n).1, (hP n).2.1 ▸ cx2, (hP n).2.1 ▸ cx1, (hP n).2.2.1.trans cy2, (hP n).2.2.2⟩
  have facts := fun n => inputs_facts hi bx.1 by'.1 (hΛ n).1
  refine ⟨Measure.sum fun n => inputs x' y' (Λ n), ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_sum measurable_fst.aemeasurable, ← fx]
    exact Measure.absolutelyContinuous_sum_left fun n => (facts n).2.2.2.2.1
  · rw [Measure.map_sum measurable_fst.aemeasurable, ← fx]
    simp only [(facts _).2.2.1]
    exact cov
  · rw [Measure.map_sum measurable_snd.aemeasurable, ← fy]
    exact Measure.absolutelyContinuous_sum_left fun n => (facts n).2.2.2.2.2
  refine Measure.ae_sum_iff.2 fun n => ?_
  obtain ⟨hL, hch⟩ := hΛ n
  obtain ⟨am, a1, -⟩ := facts n
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have hFF : Measurable fun q : FieldInput × FieldInput => (inputFields .marks q.1,inputFields .marks q.2) :=
    (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  have hB := (hP n).2.2.2
  refine Filter.Eventually.and ?_ ?_
  · have hB' := hB
    rw [← a1] at hB'
    filter_upwards [ae_of_ae_map hFF.aemeasurable hB'] with q h
    exact Prod.ext (h.2 U (hS n)) (congrArg (S10.localField U) h.1)
  have hmeas : MeasurableSet {q : FieldInput × FieldInput | condDistrib Y (fieldInput y) (surfaceLaw .marks y) q.2 =
      condDistrib X (fieldInput x) (surfaceLaw .marks x) q.1} :=
    measurable_swap (kernel_eq_measurable (condDistrib Y (fieldInput y) (surfaceLaw .marks y))
      (condDistrib X (fieldInput x) (surfaceLaw .marks x)))
  refine (ae_map_iff am hmeas).2 ?_
  obtain ⟨l0, l1, l2⟩ := lift_charts hi bx.1 by'.1 hL
  have hcm : Measurable (Prod.map (ptChart : Pt Ω₁ → _) (ptChart : Pt Ω₂ → _)) :=
    ptChart_measurable.prodMap ptChart_measurable
  have hloc : ∀ᵐ q ∂Λ n, restrictField U (realMarks y' q.2.1.1) = restrictField U
      (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) (realMarks x' q.1.1.1)) (2 * Real.log ‖a‖ + -Real.log t)) := by
    filter_upwards [fields_ae hi bx.1 by'.1 hL hB] with q h
    exact h.2 U (hS n)
  have hent := he _ _ Ω₁ Ω₂ x' y' _ _ _ _ L N t bx by' ht hr' z a K U ha hK hKU
    (Pt Ω₁ × Pt Ω₂) (Λ n) (Prod.map ptChart ptChart) hL.prob hcm
    (by rw [Measure.map_map measurable_fst hcm] at l1; exact l1)
    (by rw [Measure.map_map measurable_snd hcm] at l2; exact l2) hloc
  have hker := ae_of_ae_map hcm.aemeasurable (hm _ _ Ω₁ Ω₂ x' y' Φ (T.restrict r) L N t hΦ hΨ bx by' ht hr' z a K U ha hK hKU
    ((Λ n).map (Prod.map ptChart ptChart)) l0 l1 l2)
  have ux := (left_quasi hL).ae (P704.given_fieldInput hi bx.1 (g := .marks) (by decide)
    ((movedProfiles_measurable z a K).comp (bx.2.2.1 .marks).2.1))
  have uy := (right_quasi hL).ae (P704.given_fieldInput hi by'.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (by'.2.2.1 .marks).2.1))
  filter_upwards [hch, hent, hker, ux, uy] with q h0 h1 h2 h3 h4
  obtain ⟨c', b, hp, hn⟩ := h0
  have kx' := congrArg (fun k : Kernel FieldInput SurfaceProfiles => k (ptInput x' q.1)) kx
  have ky' := congrArg (fun k : Kernel FieldInput SurfaceProfiles => k (ptInput y' q.2)) ky
  exact ky'.trans (h4.trans ((h2 ⟨c', b, hp, h1 c' b hp hn⟩).trans (h3.symm.trans kx'.symm)))

end CriticalFK.P1621
