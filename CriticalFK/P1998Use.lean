import CriticalFK.P1622Use
import CriticalFK.P1622Balls
import CriticalFK.P1621Use
import CriticalFK.P701Plan

/-! P1998: what the repaired texts are for. `L7_27_of_twins`: Lemma 7.27; `conversion_of_twins`: the change of unit of Lemma 8.2 (the proof of `P1621Use` with twins). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1621 P1622

theorem conversion_of_twins (hc : StandardBlocks) (hv : PairReaders) (hE : Installed) (hs : TwinBalls) (he : TwinEntries)
    (hm : TwinKernels) (hz : ZoomPlane) (h20 : P701.MovingReadout) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (hB : P705.BothColours)
    (hi : FieldInputMeasurable) : U8_2_conversion_repaired := by
  intro Ω Ω' _ _ x y T t hx hy hT lx ly ht hr _ _ z a K c R ha hK hKU hfree U X Y
  obtain ⟨Φ, hΦ, hΨ⟩ := h20
  obtain ⟨r, Ω₁, Ω₂, _, _, _, _, x', y', L, N, hmono, sx, sy, ex, ey, bx, by'⟩ :=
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
  obtain ⟨ι, _, num, Λ, hΛ', cov⟩ := hs Ω₁ Ω₂ x' y' _ _ _ _ L N t bx by' (hE _ _ x' bx.1) (hE _ _ y' by'.1)
    (hv _ _ Ω₁ Ω₂ x' y' _ _ _ _ L N bx by') ht hr' z a K U ha hK hKU S ρ hρ hρ0 hS P fun n =>
    ⟨(hP n).1, (hP n).2.1 ▸ cx2, (hP n).2.1 ▸ cx1, (hP n).2.2.1.trans cy2, (hP n).2.2.2⟩
  let Q := fun i => (Λ i).map fun q => (ptFields x' q.1,ptFields y' q.2)
  have hΛ : ∀ i, IsLift x' y' (Q i) (Λ i) ∧ ∀ᵐ q ∂Λ i, ∃ e e', TwinPieces x' y' z a K U e e' (ptChart q.1,ptChart q.2) ∧ TwinNames L N e e' (ptChart q.1,ptChart q.2) := fun i =>
    ⟨⟨(hΛ' i).1, rfl, (hΛ' i).2.1.left, (hΛ' i).2.1.right⟩, (hΛ' i).2.2.2⟩
  have hQ : ∀ i, ∀ᵐ p ∂Q i, BallChange S (ρ (num i)) z a t p.1 p.2 := fun i => (hΛ' i).2.2.1.ae_le (hP (num i)).2.2.2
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
  have hB := hQ n
  refine Filter.Eventually.and ?_ ?_
  · have hB' := hB
    rw [← a1] at hB'
    filter_upwards [ae_of_ae_map hFF.aemeasurable hB'] with q h
    exact Prod.ext (h.2 U (hS (num n))) (congrArg (S10.localField U) h.1)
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
    exact h.2 U (hS (num n))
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
  obtain ⟨e, e', hp, hn⟩ := h0
  have kx' := congrArg (fun k : Kernel FieldInput SurfaceProfiles => k (ptInput x' q.1)) kx
  have ky' := congrArg (fun k : Kernel FieldInput SurfaceProfiles => k (ptInput y' q.2)) ky
  exact ky'.trans (h4.trans ((h2 ⟨e, e', hp, h1 e e' hp hn⟩).trans (h3.symm.trans kx'.symm)))

/-- **`I01.L7_27_actual`** from the repaired texts. -/
theorem L7_27_of_twins (hc : CriticalFK.P1622.StandardBlocks) (hv : CriticalFK.P1621.PairReaders) (hE : CriticalFK.P1622.Installed) (hs : CriticalFK.P1622.TwinWeyl)
    (he : CriticalFK.P1622.TwinEntries) (hR : CriticalFK.P701.RefreshPlane) (h20 : CriticalFK.I01.L7_20_readout_actual) (h21 : CriticalFK.I01.L7_21_kernels_actual)
    (hi : CriticalFK.I01.FieldInputMeasurable) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.I01.L7_27_actual :=
  L7_27_repaired_of (L7_26_of_twins hc hv hE hs he h20 h21 hi) hR hC h6.1 (P705.BothColours_of hC h9 h6 hX) hi

/-- **`I01.U8_2_conversion_actual`** from the repaired texts. -/
theorem U8_2_of_twins (hc : CriticalFK.P1622.StandardBlocks) (hv : CriticalFK.P1621.PairReaders) (hE : CriticalFK.P1622.Installed) (hs : CriticalFK.P1622.TwinBalls)
    (he : CriticalFK.P1622.TwinEntries) (hm : CriticalFK.P1622.TwinKernels) (hz : CriticalFK.P701.ZoomPlane) (h20 : CriticalFK.P701.MovingReadout)
    (hi : CriticalFK.I01.FieldInputMeasurable) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.I01.U8_2_conversion_actual :=
  conversion_of_twins hc hv hE hs he hm hz h20 hC h6.1 (P705.BothColours_of hC h9 h6 hX) hi

end CriticalFK.P1998
#print axioms CriticalFK.P1998.L7_27_of_twins
#print axioms CriticalFK.P1998.U8_2_of_twins
