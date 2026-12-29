import CriticalFK.P1127Transport
import CriticalFK.P1079Plan
import CriticalFK.P38SubtreeLaw

/-! Proof of `P1079.Gap3`: the full character on one side of a fixed wall, conditionally on the
layers of that side and on the whole field of the other side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1127
open S10 P801 P1013 P1079

theorem measurable_generationLayer (hF : S43.U6_1a) (U : Window) (c : ℝ) (n : ℕ) :
    Measurable (P203.generationLayer U c n) := by
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  induction n with
  | zero => exact P38.measurable_rootLayer hF.1 U c
  | succ n ih =>
    exact (P201.meas_fillL MeasurableSet.univ).comp
      (P201.meas_recA MeasurableSet.univ
        (P201.filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith)) ih)

theorem generationPast_le (hF : S43.U6_1a) (U : Window) (c : ℝ) (n : ℕ) :
    generationPast U c n ≤ (inferInstance : MeasurableSpace (Fld U)) :=
  iSup_le fun m => (measurable_generationLayer hF U c m).comap_le

/-- The character of a layer. -/
def layerChar (U : Window) (φ : Test U) (A : Layer) : ℂ :=
  charGaussian (∫ z, layerMean U A z * φ z) (greenCov (points U \ A.trace) φ φ)

theorem measurable_layerChar (U : Window) (φ : Test U) : Measurable (layerChar U φ) := by
  refine P201.charG_cont.measurable.comp (Measurable.prodMk ?_ ?_)
  · exact P201.meas_int (f := fun q : Layer × ℂ => layerMean U q.1 q.2)
      (P201.meas_lm measurable_const measurable_fst measurable_snd) φ
  · have ho : Measurable fun A : Layer => P202.offL U A :=
      P202.measurable_offL.comp (measurable_const.prodMk measurable_id)
    have h := Lib.N21_2Fin.measurable_greenCov_open (fun A : Layer => (P202.offL U A).isOpen)
      (fun _ hK => ho (MoT.S05M2.meas_sub hK)) φ φ
    have e : (fun A : Layer => greenCov (points U \ A.trace) φ φ) =
        fun A => greenCov (points (P202.offL U A)) φ φ := by
      funext A
      rw [P202.points_offL]
    have h2 : Measurable fun A : Layer => greenCov (points U \ A.trace) φ φ := by
      rw [e]
      exact h
    exact h2

theorem norm_layerChar_le {U : Window} (hU : IsDirichletDomain U) (φ : Test U) (A : Layer) :
    ‖layerChar U φ A‖ ≤ 1 := by
  apply P202.norm_charGaussian_le
  have hv := P201.Adm.gv_nonneg (P202.admissible_of_dirichlet hU) (P202.offL_le U A) φ
  change 0 ≤ greenCov (points (P202.offL U A)) φ φ at hv
  rwa [P202.points_offL] at hv

/-- The joint law of the two restrictions, with the chosen side first. -/
theorem map_sides {W : S10.Wall} {M : Measure PlaneField}
    (hL : IsProbabilityMeasure (gffLaw (sideWindow W .left) (fun _ => W.datum .left)))
    (hR : IsProbabilityMeasure (gffLaw (sideWindow W .right) (fun _ => W.datum .right)))
    (hM : M.map (fun h => (restrictField (sideWindow W .left) h,
      restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right))) (s : Side) :
    M.map (fun h => (restrictField (sideWindow W s) h, restrictField (sideWindow W s.opp) h)) =
      (gffLaw (sideWindow W s) (fun _ => W.datum s)).prod
        (gffLaw (sideWindow W s.opp) (fun _ => W.datum s.opp)) := by
  have hr (t : Side) : Measurable (restrictField (sideWindow W t) : PlaneField → _) :=
    Lib.N2_3R.measurable_restrictField le_top
  cases s with
  | left => exact hM
  | right =>
    change M.map (fun h => (restrictField (sideWindow W .right) h,
      restrictField (sideWindow W .left) h)) =
      (gffLaw (sideWindow W .right) (fun _ => W.datum .right)).prod
        (gffLaw (sideWindow W .left) (fun _ => W.datum .left))
    rw [← Measure.prod_swap, ← hM,
      Measure.map_map measurable_swap ((hr .left).prodMk (hr .right))]
    rfl

theorem Gap3_of : CriticalFK.P1079.Gap3 := by
  intro hF hFixed W hW hp M _ hM s n E hE φ hφ
  have hD (t : Side) : IsDirichletDomain (sideWindow W t) := P202.side_dirichlet hW hp t
  have hP (t : Side) : IsProbabilityMeasure (gffLaw (sideWindow W t) (fun _ => W.datum t)) :=
    P202.isProbability_gff (P202.admissible_of_dirichlet (hD t)) _
  have := hP s
  have := hP s.opp
  let U := sideWindow W s
  let V := sideWindow W s.opp
  let r : PlaneField → Fld U × Fld V := fun h => (restrictField U h, restrictField V h)
  have hr : Measurable r := (Lib.N2_3R.measurable_restrictField le_top).prodMk
    (Lib.N2_3R.measurable_restrictField le_top)
  have hj : M.map r = (gffLaw U (fun _ => W.datum s)).prod (gffLaw V (fun _ => W.datum s.opp)) :=
    map_sides (hP .left) (hP .right) hM s
  let ψ : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  let f : Fld U → ℂ := fun h => cis (h ψ)
  let g : Fld U → ℂ := fun h => layerChar U ψ (P203.generationLayer U (W.datum s) n h)
  have hfm : Measurable f := Lib.N27_1Fin.cis_cont.measurable.comp
    (LQGMetric.measurable_distOn_apply ψ)
  have hgm : Measurable g :=
    (measurable_layerChar U ψ).comp (measurable_generationLayer hF U (W.datum s) n)
  have hfi : Integrable f (gffLaw U (fun _ => W.datum s)) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1
      (ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le)
  have hgi : Integrable g (gffLaw U (fun _ => W.datum s)) :=
    Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun h => norm_layerChar_le (hD s) ψ _)
  -- the event is read from the two restrictions
  have hpast : pairPast W s n = ((generationPast U (W.datum s) n).comap Prod.fst ⊔
      (inferInstance : MeasurableSpace (Fld V)).comap Prod.snd).comap r := by
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  rw [hpast] at hE
  obtain ⟨D, hDm, rfl⟩ := hE
  have hle := generationPast_le hF U (W.datum s) n
  have hDb : MeasurableSet D :=
    (sup_le_sup_right (MeasurableSpace.comap_mono hle) _ :
      (generationPast U (W.datum s) n).comap Prod.fst ⊔
        (inferInstance : MeasurableSpace (Fld V)).comap Prod.snd ≤
        (inferInstance : MeasurableSpace (Fld U × Fld V))) _ hDm
  have ht := prod_transport (ν := gffLaw V (fun _ => W.datum s.opp)) hle hfi hgi
    (fun C hC => hFixed U (hD s) (W.datum s) n C hC ψ) hDm
  have hcv (u : Fld U → ℂ) (hu : Measurable u) :
      (∫ p in D, u p.1 ∂M.map r) = ∫ h in r ⁻¹' D, u (r h).1 ∂M :=
    setIntegral_map (f := fun p : Fld U × Fld V => u p.1) hDb
      (hu.comp measurable_fst).aestronglyMeasurable hr.aemeasurable
  rw [← hj, hcv f hfm, hcv g hgm] at ht
  have hev (h : PlaneField) : restrictField U h ψ = h φ := by
    rw [Lib.N2_3R.restrictField_apply le_top]
    congr 1
    ext z
    exact congrFun (Lib.N2_3.coe_asTest ψ (fun _ _ => mem_univ _)) z
  calc (∫ h in r ⁻¹' D, cis (h φ) ∂M) = ∫ h in r ⁻¹' D, f (r h).1 ∂M := by
        simp only [f, r, hev]
    _ = ∫ h in r ⁻¹' D, g (r h).1 ∂M := ht
    _ = ∫ h in r ⁻¹' D, character s n φ (W, h) ∂M := rfl

#print axioms Gap3_of

end CriticalFK.P1127
