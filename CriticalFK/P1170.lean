import CriticalFK.P1170Kernel

/-! P1170: the piece Gap1 of the plan of P1080. At a fixed wall the full record
is handled by the product of the two side fields, for all events and tests at once. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1170
open S10 P801 P1013

theorem measurable_side (W : S10.Wall) (s : Side) :
    Measurable (restrictField (sideWindow W s) : PlaneField → Fld (sideWindow W s)) :=
  Lib.N2_3R.measurable_restrictField le_top

theorem side_law {W : S10.Wall} {M : Measure PlaneField} (h : GoodWall W M) (s : Side) :
    M.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) (fun _ => W.datum s) := by
  have hP (t : Side) : IsProbabilityMeasure (gffLaw (sideWindow W t) (fun _ => W.datum t)) :=
    P202.isProbability_gff (P202.admissible_of_dirichlet (P202.side_dirichlet h.1 h.2.1 t)) _
  have := hP s
  have := hP s.opp
  have hj := congrArg (Measure.map Prod.fst) (P1127.map_sides (hP .left) (hP .right) h.2.2 s)
  rw [Measure.map_map measurable_fst ((measurable_side W s).prodMk (measurable_side W s.opp)),
    Measure.map_fst_prod, measure_univ, one_smul] at hj
  exact hj

theorem hasFullGibbsLaw (hF : S43.U6_1a) {L : PalmSample → PlaneField} (hL : Measurable L)
    {W : S10.Wall} {P : Measure PalmSample} (h : GoodWall W (P.map L)) (s : Side) :
    HasFullGibbsLaw P (sideWindow W s) (W.datum s)
      (fun x => restrictField (sideWindow W s) (L x))
      (fun x => diskHierarchy (sideWindow W s) (W.datum s)
        (restrictField (sideWindow W s) (L x))) := by
  have hr := (measurable_side W s).comp hL
  have hd := measurable_diskHierarchy hF (sideWindow W s) (W.datum s)
  refine ⟨hr, hd.comp hr, ?_⟩
  have hl := side_law h s
  rw [Measure.map_map (measurable_side W s) hL] at hl
  have hp : Measurable (fun h : Fld (sideWindow W s) =>
      (h, diskHierarchy (sideWindow W s) (W.datum s) h)) := measurable_id.prodMk hd
  rw [FullGibbsHierarchy, fullGibbsLaw, ← hl, Measure.map_map hp hr]
  rfl

theorem freshAtRoot (hF : S43.U6_1a) {L : PalmSample → PlaneField} (hL : Measurable L)
    {W : S10.Wall} {P : Measure PalmSample} [IsProbabilityMeasure P]
    (h : GoodWall W (P.map L)) (hW : ∀ᵐ x ∂P, x.2 = W) : P1080.FreshAtRoot P L W := by
  intro s n E hE φ hφ
  obtain ⟨D, hD, rfl⟩ := P1079.exists_record_event hE
  have hDm : MeasurableSet D := (P1125.Gap1_of hF s n).1 _ hD
  let C : Set PlaneField := {k | (W, k) ∈ D}
  have hC : MeasurableSet C := measurable_prodMk_left hDm
  have he : P1079.readout L ⁻¹' D =ᵐ[P] L ⁻¹' C := by
    filter_upwards [hW] with x hx
    apply propext
    change (x.2, L x) ∈ D ↔ (W, L x) ∈ D
    rw [hx]
  have hprob : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  have hh := P1127.Gap3_of hF (fixedFresh hF) W h.1 h.2.1 (P.map L) hprob h.2.2 s n C
    (P1079.fieldPast_le P1126.Gap2_of h.1 s n _ (P1079.section_mem_past hD W)) φ hφ
  have hf : Measurable (fun k : PlaneField => cis (k φ)) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have hg : Measurable (fun k : PlaneField => P1079.character s n φ (W, k)) :=
    ((P1125.Gap1_of hF s n).2 φ).comp measurable_prodMk_left
  rw [setIntegral_map hC hf.aestronglyMeasurable hL.aemeasurable,
    setIntegral_map hC hg.aestronglyMeasurable hL.aemeasurable] at hh
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  exact hh

theorem Gap1_of : CriticalFK.P1080.Gap1 := by
  intro hF p Q hQ hG
  obtain ⟨hH, L, hL, he, hT, -⟩ := hG
  let := P206.palm_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  obtain ⟨K, hK, hj⟩ := P206.exists_record_kernel (wallCampbell Q) Prod.snd id
    measurable_snd aemeasurable_id
  refine ⟨L, hL, K, hK, hj, ?_⟩
  filter_upwards [ae_goodWall hL (jointSideLaws hF hQ hH hL he) K hj,
    ae_kernel K hj (he.and hT)] with W hgood hs
  refine ⟨?_, fun s => hasFullGibbsLaw hF hL hgood s,
    freshAtRoot hF hL hgood (hs.mono fun x hx => hx.1)⟩
  filter_upwards [hs] with x hx
  obtain ⟨hxW, hl, ht⟩ := hx
  subst hxW
  exact ⟨rfl, hl, ht⟩

#print axioms Gap1_of

end CriticalFK.P1170
