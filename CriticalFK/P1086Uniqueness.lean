import CriticalFK.P1086Carpet

/-! The uniqueness and exhaustion step is independent of the analytic
construction of the candidate carpet's full conditional law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1086
open S10

def sideReader (s : Side) (y : S10.Wall × PlaneField) : Layer :=
  P202.firstLayer ⊤ (P202.sw s y.1, y.1.datum s, y.2)

theorem measurable_sideReader (hF : S43.U6_1a) (s : Side) : Measurable (sideReader s) :=
  (P202.measurable_firstLayer hF.1 ⊤).comp
    (((P202.measurable_sw s).comp measurable_fst).prodMk
      (((P202.measurable_datum s).comp measurable_fst).prodMk measurable_snd))

theorem sideReader_eq {W : S10.Wall} (hv : W.Valid) (s : Side) (h : PlaneField) :
    sideReader s (W, h) = twoValued (sideWindow W s) (W.datum s)
      (2 * heightGap) (2 * heightGap) (restrictField (sideWindow W s) h) := by
  unfold sideReader
  rw [P202.firstLayer_of_le (U := ⊤) (p := (P202.sw s W, W.datum s, h)) le_top]
  change twoValued (P202.sw s W) _ _ _ _ = _
  rw [P202.sw_eq hv]

theorem finite_window_trace (hF : S43.U6_1a)
    {Q : Measure WallSample} {E : Set S10.Wall} (s : Side)
    [IsFiniteMeasure (carpetJoint Q E s)]
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q))
    (hg : ∀ᵐ W ∂(carpetJoint Q E s).fst, W.Valid ∧ pole ∉ W.loop.trace ∧
      FibreGeometry (sideWindow W s) (W.datum s) (carpetFibre Q E s W))
    (hc : ∀ᵐ W ∂(carpetJoint Q E s).fst,
      FibreCharacters (sideWindow W s) (carpetFibre Q E s W)) :
    ∀ᵐ x ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' E),
      (carpetLayer x s).trace = (sideReader s (x.2, liftAtWall x.1.1 x.2)).trace := by
  have hset : MeasurableSet {y : CarpetSample |
      y.2.2.trace = (sideReader s (y.1, y.2.1)).trace} :=
    P38.measurableSet_layer_trace_eq measurable_snd.snd
      ((measurable_sideReader hF s).comp (measurable_fst.prodMk measurable_snd.fst))
  have ht : ∀ᵐ y ∂carpetJoint Q E s,
      y.2.2.trace = (sideReader s (y.1, y.2.1)).trace := by
    rw [← carpetKernel_joint Q E s]
    apply Measure.ae_compProd_of_ae_ae hset
    filter_upwards [hg, hc] with W hW hchar
    have hp := coupling_of_geometry_characters hW.2.2 hchar
    have hgpos := heightGap_pos
    have hu := (hF.2.1 (sideWindow W s) (P202.side_dirichlet hW.1 hW.2.1 s)
      (W.datum s) (2 * heightGap) (2 * heightGap)
      (by positivity) (by positivity) (by linarith)).2 _ hp
    have hmap : Measurable (fun y : PlaneField × Layer =>
        (restrictField (sideWindow W s) y.1, y.2)) :=
      ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk measurable_snd
    filter_upwards [ae_of_ae_map hmap.aemeasurable hu] with y hy
    simpa only [sideReader_eq hW.1] using hy.1
  exact ae_of_ae_map hm.restrict ht

theorem ae_of_finite_wall_windows {Q : Measure WallSample}
    (hs : SigmaFinite ((wallCampbell Q).map Prod.snd)) {R : PalmSample → Prop}
    (h : ∀ E : Set S10.Wall, MeasurableSet E → wallCampbell Q (Prod.snd ⁻¹' E) < ∞ →
      ∀ᵐ x ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' E), R x) :
    ∀ᵐ x ∂wallCampbell Q, R x := by
  letI := hs
  have hu : ⋃ n, (Prod.snd ⁻¹' spanningSets ((wallCampbell Q).map Prod.snd) n :
      Set PalmSample) = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  rw [← Measure.restrict_univ (μ := wallCampbell Q), ← hu]
  apply (ae_restrict_iUnion_iff _ _).2
  intro n
  apply h _ (measurableSet_spanningSets _ n)
  rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ n)]
  exact measure_spanningSets_lt_top _ n

theorem carpet_identification (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2)
    (hs : SigmaFinite ((wallCampbell Q).map Prod.snd))
    (hm : ∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q))
    (hg : ∀ (E : Set S10.Wall), MeasurableSet E →
      ∀ hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞, ∀ s,
      letI := carpetJoint_finite hf s
      ∀ᵐ W ∂(carpetJoint Q E s).fst, W.Valid ∧ pole ∉ W.loop.trace ∧
        FibreGeometry (sideWindow W s) (W.datum s) (carpetFibre Q E s W))
    (hc : ∀ (E : Set S10.Wall), MeasurableSet E →
      ∀ hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞, ∀ s,
      letI := carpetJoint_finite hf s
      ∀ᵐ W ∂(carpetJoint Q E s).fst,
        FibreCharacters (sideWindow W s) (carpetFibre Q E s W)) :
    ∀ᵐ x ∂wallCampbell Q, ∀ s,
      pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole} := by
  have ht (s : Side) : ∀ᵐ x ∂wallCampbell Q,
      (carpetLayer x s).trace = (sideReader s (x.2, liftAtWall x.1.1 x.2)).trace := by
    apply ae_of_finite_wall_windows hs
    intro E hE hf
    letI := carpetJoint_finite hf s
    exact finite_window_trace hF s (hm s) (hg E hE hf s) (hc E hE hf s)
  have hw : ∀ᵐ x ∂wallCampbell Q, x.2.Valid := by
    apply (P208.ae_wallCampbell_iff Q _).2
    filter_upwards [hv] with x hx W hW using (hx.1 W hW).1
  filter_upwards [ht .left, ht .right, ae_carpetLayer_image hv, hw] with x hl hr hi hw
  intro s
  have he : (carpetLayer x s).trace = (sideLayer x s).trace := by
    have ht : (carpetLayer x s).trace =
        (sideReader s (x.2, liftAtWall x.1.1 x.2)).trace := by
      cases s
      · exact hl
      · exact hr
    simpa only [sideReader_eq hw, sideLayer] using ht
  rw [← he]
  exact hi s

end CriticalFK.P1086
