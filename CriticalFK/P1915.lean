import CriticalFK.P1915Step

/-! P1915: **`P1874.Gap2`**: the marks 0 and 1 are drawn again from the normalized area of the real field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P705 P1874 P567

local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩

/-- What a companion surface gives: a law of inputs with free marks, and a kernel which reads the profiles. -/
structure Mate {Ω : Type} [MeasurableSpace Ω] [IsMarkovKernel fieldCompanionKernel] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ)
    [IsFiniteMeasure (ordinaryFieldLaw x)] (Λ : Measure SurfaceInput) (l : SurfaceInput → Measure PassageProfiles) : Prop where
  prob : IsProbabilityMeasure Λ
  free : I01.FreeMarks Λ
  cls : InClass Λ
  reads : ∀ᵐ q ∂Λ ⊗ₘ DK, ∀ n : ℕ, (profileKernel x ξ i (fv q)).map (keepRead (Metric.closedBall 0 n)) = (l q.1).map (keepRead (Metric.closedBall 0 n))
  mono : ∀ᵐ v ∂Λ, ∀ᵐ w ∂l v, P1917.Mono w.1 ∧ P1917.Mono w.2
  moves : ∀ᵐ v ∂Λ, ∀ p : Duo, ST2.DistinctMarks (marksOf v) → ST2.DistinctMarks (newTriple (marksOf v) p) → ∀ K : Set ℂ,
    (l (newInput (v,p))).map (keepRead K) = (l v).map (moveRead (coords (marksOf v) p).1 ((coords (marksOf v) p).2 - (coords (marksOf v) p).1) K)
  ac : fieldLaw x ≪ (Λ ⊗ₘ DK).map fv
  ac' : (Λ ⊗ₘ DK).map fv ≪ fieldLaw x

theorem class_of {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface .free y) : InClass (inputLaw y) := by
  intro p hp
  have hi := (P589.SurfaceInputMeasurable_of .free Ω y hy).2
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hs : MeasurableSet {v : SurfaceInput | v.2.1.1 ∉ N ∧ v.2.1.1.2.2 = false} := by
    have h1 : Measurable fun v : SurfaceInput => v.2.1.1 := by fun_prop
    have h2 : Measurable fun v : SurfaceInput => v.2.1.1.2.2 := by fun_prop
    exact (h1 hNm.compl).inter (h2 (measurableSet_singleton false))
  have h := free_ae hy (p := fun z => z ∉ N ∧ z.2.2 = false) ((measure_eq_zero_iff_ae_notMem.1 hN0).mono fun z h1 h2 => ⟨h1, h2⟩)
  have h' : ∀ᵐ v ∂inputLaw y, v.2.1.1 ∉ N ∧ v.2.1.1.2.2 = false := (ae_map_iff hi hs).2 h
  filter_upwards [h'] with v hv
  exact not_not.1 (fun hn => hv.1 (hN hn)) hv.2

theorem mate_exists (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hB : BothColours) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hcomp : I01.OrdinarySurfaceCompanion) (h87 : I01.P8_7_actual) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) (ξ : ℝ) (i : ℤ) [IsFiniteMeasure (ordinaryFieldLaw x)] [IsMarkovKernel fieldCompanionKernel] :
    ∃ Λ l, Mate x ξ i Λ l := by
  obtain ⟨Ω', _, y, r, w, hr, hy, hw, hid⟩ := hcomp (fun _ => Ω) (fun _ => x) ξ (fun _ => i) fun _ => hx
  have hy0 := (hy 0).1
  have hp := (P589.surface_core .free (y 0) hy0).1
  obtain ⟨r', Φ, hr', hΦ, a1, a2, a3⟩ := lam_exists h1 h3 hy0 (hy 0).2.1
  obtain ⟨b1, b2, b3⟩ := kernel_input hC h6 h87 hx hy0 (hid 0).2.1 hB (hy 0).2.1 (hy 0).2.2.1 hw (hid 0).2.2 hΦ a1
  exact ⟨inputLaw (y 0), lam r' Φ, (Measure.isProbabilityMeasure_map_iff (P589.SurfaceInputMeasurable_of .free Ω' (y 0) hy0).2).2 hp,
    (hid 0).2.1.2.2.1, class_of hy0, b1, a2, a3, b2, b3⟩

theorem trio_fst [IsMarkovKernel fieldCompanionKernel] {Λ : Measure SurfaceInput} [IsProbabilityMeasure Λ] : (trio Λ).map Prod.fst = withDuo Λ :=
  duo_fst (withDuo Λ) (DK.comap Prod.fst measurable_fst)

section Main
variable (H : P1761.WallInputs) (M : P1758.MapInputs) (h9 : S08.P5_9) (ha : S01.P2_9)
include H M h9 ha

theorem facts [IsMarkovKernel fieldCompanionKernel] {Λ : Measure SurfaceInput} [IsProbabilityMeasure Λ] (hf : I01.FreeMarks Λ) (hc : InClass Λ) :
    (∀ᵐ q ∂withDuo Λ, Fine q) ∧ (∀ᵐ v ∂Λ, GoodState (chartState v)) ∧
      ((Λ ⊗ₘ DK).map fv ⊗ₘ markKernel).map swapView = (Λ ⊗ₘ DK).map fv ⊗ₘ markKernel ∧
      ∀ᵐ s ∂(Λ ⊗ₘ DK).map fv ⊗ₘ markKernel, s.2.1 ≠ s.2.2 := by
  have h1 := draw_new H M h9 hf hc
  have h2 : ∀ᵐ v ∂Λ, GoodState (chartState v) := by
    have h3 : ∀ᵐ t ∂baseLaw, GoodState t.1 := Measure.quasiMeasurePreserving_fst.ae (state_good ha)
    refine (hc _ ((P1827.gauge_ae H.cle .marks (p := fun t => GoodState t.1) h3).mono fun z hz _ => hz)).mono fun v hv => ?_
    have e : (gaugeTarget .marks v.2.1.1.1).1 = chartState v := by simp [chartState, gaugeTarget, stateOf, marksOf]
    exact e ▸ hv
  have h1' : ∀ᵐ w ∂trio Λ, Fine w.1 := ae_fst trio_fst h1
  have e := view_law h2
  have hne : ∀ᵐ s ∂(Λ ⊗ₘ DK).map fv ⊗ₘ markKernel, s.2.1 ≠ s.2.2 := by
    rw [← e]
    refine (ae_map_iff view_measurable.aemeasurable (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl).2 ?_
    exact h1'.mono fun w hw => place_ne hw
  refine ⟨h1, h2, ?_, hne⟩
  rw [Measure.map_congr (hne.mono fun s hs => swapView_eq hs), ← e, Measure.map_map swapView'_measurable view_measurable]
  have e2 : (trio Λ).map (swapView' ∘ view) = (trio Λ).map (view ∘ turn) :=
    Measure.map_congr (h1'.mono fun w hw => ((turn_view hw w.2).trans (swapView_eq (place_ne hw))).symm)
  rw [e2, ← Measure.map_map view_measurable turn_measurable, turn_law hf h1]

/-- **The kernels in the old and in the new chart.** -/
theorem kernels_move {Ω : Type} [MeasurableSpace Ω] [IsMarkovKernel fieldCompanionKernel] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {ξ : ℝ} {i : ℤ} [IsFiniteMeasure (ordinaryFieldLaw x)] {Λ : Measure SurfaceInput} {l : SurfaceInput → Measure PassageProfiles}
    (m : Mate x ξ i Λ l) : ∀ᵐ s ∂(Λ ⊗ₘ DK).map fv ⊗ₘ markKernel, ∀ R : ℕ,
      (profileKernel x ξ i (redrawn s.2 s.1)).map (keepRead (Metric.closedBall 0 R)) =
        (profileKernel x ξ i s.1).map (moveRead s.2.1 (s.2.2 - s.2.1) (Metric.closedBall 0 R)) := by
  have := m.prob
  obtain ⟨f1, f2, -, -⟩ := facts H M h9 ha m.free m.cls
  have hr : Measurable fun w : Trio => (w.1.1,w.2) := measurable_fst.fst.prodMk measurable_snd
  have hl : (trio Λ).map (fun w : Trio => (w.1.1,w.2)) = Λ ⊗ₘ DK := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hG : Measurable fun v => ∫⁻ J, F (v,J) ∂DK v := hF.lintegral_kernel_prod_right'
    rw [lintegral_map hF hr, trio_lintegral (F := fun w => F (w.1.1,w.2)) (hF.comp hr), Measure.lintegral_compProd hF]
    conv_rhs => rw [← (duo_fst Λ (two.comap stateOf stateOf_measurable))]
    exact (lintegral_map hG measurable_fst).symm
  have g1 : ∀ᵐ q ∂Λ ⊗ₘ DK, ∀ᵐ v ∂profileKernel x ξ i (fv q), P1917.Mono v.1 ∧ P1917.Mono v.2 :=
    ae_of_ae_map fv_measurable.aemeasurable (m.ac'.ae_le (P1917.mono_ae ξ hx i))
  have g2 := m.reads
  rw [← hl] at g1 g2
  have g3 := ae_of_ae_map hr.aemeasurable g2
  have g4 := g3
  rw [← turn_law m.free f1] at g4
  have fst {p : SurfaceInput → Prop} (hp : ∀ᵐ v ∂Λ, p v) : ∀ᵐ w ∂trio Λ, p w.1.1 :=
    ae_fst (μ := trio Λ) (ν := withDuo Λ) trio_fst (ae_fst (duo_fst Λ _) hp)
  have f1' : ∀ᵐ w ∂trio Λ, Fine w.1 := ae_fst trio_fst f1
  have : Nonempty Trio := nonempty_of_isProbabilityMeasure (trio Λ)
  rw [← view_law f2]
  refine P202.ae_map_of view_measurable ?_
  filter_upwards [ae_of_ae_map hr.aemeasurable g1, g3, ae_of_ae_map turn_measurable.aemeasurable g4, fst m.mono, fst m.moves, f1'] with w k1 k2 k3 k4 k5 k6 R
  have e1 : redrawn (view w).2 (view w).1 = fv (newInput w.1,pullm (place w.1) w.2) := (congrArg Prod.fst (turn_view k6 w.2)).symm
  rw [e1]
  refine (k3 R).trans ((k5 w.1.2 k6.old k6.new _).trans ?_)
  exact (move_of_keep k1 k4 k2 _ _ R).symm

end Main

/-- **`P1874.Gap2`.** The marks 0 and 1 are drawn again. -/
theorem Gap2_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs) (hC : CriticalFK.S02.CLE4SphereLaw)
    (hd : CriticalFK.S10.U6_1c_disk) (hr : CriticalFK.S10.U6_1c_removal) (h6 : CriticalFK.S10.P6_1) (h9 : CriticalFK.S08.P5_9)
    (ha : CriticalFK.S01.P2_9) (q1 : CriticalFK.S44.Q13_chart) (q2 : CriticalFK.S44.Q13_fresh) (q3 : CriticalFK.S44.Q13_transport)
    (q4 : CriticalFK.S44.CritMap_exists) (q5 : CriticalFK.S44.Q13_trunk) (q6 : CriticalFK.S44.Q13_loops) (q7 : CriticalFK.S44.Q13_dense)
    (hX : CriticalFK.I01.WholeWallExhaustion) (t1 : CriticalFK.S48.TreeExists) (t2 : CriticalFK.S48.FanTheorem)
    (hcomp : CriticalFK.I01.OrdinarySurfaceCompanion) (h87 : CriticalFK.I01.P8_7_actual) : CriticalFK.P1874.Gap2 := by
  intro Ω _ _ x₀ ξ
  have H : P1761.WallInputs := ⟨h1, h2, hC, hd, hr, h6⟩
  have M : P1758.MapInputs := ⟨q1, q2, q3, q4, q5, q6, q7⟩
  obtain ⟨x, hx, -⟩ := x₀
  have hK := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel fieldCompanionKernel := hK.1
  have hB := BothColours_of hC h9 h6 hX
  have : IsProbabilityMeasure x.law := hx.2.1
  have hfin : IsFiniteMeasure (ordinaryFieldLaw x) := by
    rw [ordinary_target_law hx]; infer_instance
  have hfl : IsFiniteMeasure (fieldLaw x) := by unfold fieldLaw; infer_instance
  have mates := fun i => mate_exists hC h6 hB t1 t2 hcomp h87 hx ξ i
  obtain ⟨Λ, l, m⟩ := mates 0
  have := m.prob
  obtain ⟨f1, f2, f3, f4⟩ := facts H M h9 ha m.free m.cls
  have ac := m.ac.compProd_left markKernel
  have ac' := m.ac'.compProd_left markKernel
  have hne : ∀ᵐ s ∂fieldLaw x ⊗ₘ markKernel, s.2.1 ≠ s.2.2 := ac.ae_le f4
  have hsw : swapView =ᵐ[fieldLaw x ⊗ₘ markKernel] swapView' := hne.mono fun s hs => swapView_eq hs
  refine ⟨markKernel, inferInstance, m.ac.ae_le ?_, ⟨swapView', swapView'_measurable, hsw⟩, ?_, fun _ i => ?_⟩
  · have hset : MeasurableSet {F : FieldPair | ∀ R : ℕ, 0 < markKernel F {y | y.1 ≠ y.2 ∧ (R:ℝ) < ‖y.1‖ ∧ (R:ℝ) < ‖y.2‖}} := by
      rw [ofPred_forall]
      refine .iInter fun R => measurableSet_lt measurable_const (Kernel.measurable_coe _ ?_)
      exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
        ((measurableSet_lt measurable_const measurable_fst.norm).inter (measurableSet_lt measurable_const measurable_snd.norm))
    have h : ∀ᵐ F ∂(Λ ⊗ₘ DK).map fv, ∀ R : ℕ, 0 < markKernel F {y | y.1 ≠ y.2 ∧ (R:ℝ) < ‖y.1‖ ∧ (R:ℝ) < ‖y.2‖} := by
      refine (ae_map_iff fv_measurable.aemeasurable hset).2 ?_
      filter_upwards [ae_fst (duo_fst Λ DK) f2] with q hq R
      rw [show q = (q.1,q.2) from rfl, fv_eq, markKernel_apply]
      exact nrm_pos hq _ R
    filter_upwards [h] with F hF R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (hF n).trans_le (measure_mono fun y hy => ⟨hy.1, hn.trans_lt hy.2.1, hn.trans_lt hy.2.2⟩)
  · change (fieldLaw x ⊗ₘ markKernel).map swapView ≪ _
    have a := ac.map swapView'_measurable
    rw [← Measure.map_congr hsw, ← Measure.map_congr (f4.mono fun s hs => swapView_eq hs), f3] at a
    exact a.trans ac'
  · obtain ⟨Λ', l', m'⟩ := mates i
    have := m'.prob
    filter_upwards [hne, (m'.ac.compProd_left markKernel).ae_le (kernels_move H M h9 ha hx m')] with s hs hs'
    exact ⟨hs, hs'⟩

end CriticalFK.P1915
#print axioms CriticalFK.P1915.Gap2_of
