import CriticalFK.P226Turn
import CriticalFK.P226Param
import CriticalFK.P226Fixed
import CriticalFK.P226Inside
import CriticalFK.S11StatementsPaths
import CriticalFK.S10Checks
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# P226: P6.13 for random callers

`ordinary_ae`: a null event for the datum and the centred half-plane field is null for an ordinary path of a random caller.
`ae_random`: the path of a random caller is ridden. Results: `P6_13_random_of`, `P6_13_of`. None has a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (Hbar)
open CriticalFK.S11 (PathData QuantumChart)

/-- The two ends are different points of the circle. -/
def Ends (a : PathData) : Prop := ‖a.2.2.1‖ = 1 ∧ ‖a.2.2.2‖ = 1 ∧ a.2.2.1 ≠ a.2.2.2

theorem measurableSet_ends : MeasurableSet {a : PathData | Ends a} := by
  have m1 : Measurable fun a : PathData => a.2.2.1 := measurable_snd.snd.fst
  have m2 : Measurable fun a : PathData => a.2.2.2 := measurable_snd.snd.snd
  exact ((m1.norm (measurableSet_singleton (1 : ℝ))).inter ((m2.norm (measurableSet_singleton (1 : ℝ))).inter
    (measurableSet_eq_fun m1 m2).compl))

open scoped Classical in
/-- The ends, replaced by `1, -1` when they are not good. -/
def ends (a : PathData) : ℂ × ℂ := if Ends a then a.2.2 else (1, -1)

theorem ends_spec (a : PathData) : ‖(ends a).1‖ = 1 ∧ ‖(ends a).2‖ = 1 ∧ (ends a).1 ≠ (ends a).2 := by
  unfold ends
  split_ifs with h
  · exact h
  · refine ⟨by simp, by simp, ?_⟩
    show (1 : ℂ) ≠ -1
    norm_num

theorem measurable_ends : Measurable ends := by
  classical
  exact Measurable.ite measurableSet_ends measurable_snd.snd measurable_const

def cd' (a : PathData) : SphereMap := S10.discChord (ends a).1 (ends a).2

theorem cd'_eq {a : PathData} (h : Ends a) : cd' a = cd a := by
  unfold cd' cd ends
  rw [ite_eq_left h]

theorem cd'_conf (a : PathData) : IsConformalBijection (localCoord (cd' a)) H IGBlueprint.D := by
  obtain ⟨h1, h2, h3⟩ := ends_spec a
  have h := (S10.Chord.discChord_chart h1 h2 h3).1.1
  exact Hydro.isConformalBijection_localCoord (E := IGBlueprint.D) h

/-- The explicit formula of the chart. -/
def cf (a : PathData) (z : ℂ) : ℂ :=
  (ends a).2 + ((ends a).1 - (ends a).2) * S10.chordShift (ends a).1 (ends a).2 / (z + S10.chordShift (ends a).1 (ends a).2)

theorem cd'_pt (a : PathData) {z : ℂ} (hz : z ∈ Hbar) : cd' a (pt z) = pt (cf a z) := by
  obtain ⟨h1, h2, h3⟩ := ends_spec a
  exact S10.Chord.discChord_pt (S10.Chord.shift_ne h1 h2 h3 hz)

theorem measurable_cf : Measurable fun p : PathData × ℂ => cf p.1 p.2 := by
  have m1 : Measurable fun p : PathData × ℂ => (ends p.1).1 := measurable_ends.fst.comp measurable_fst
  have m2 : Measurable fun p : PathData × ℂ => (ends p.1).2 := measurable_ends.snd.comp measurable_fst
  have m3 : Measurable fun p : PathData × ℂ => S10.chordShift (ends p.1).1 (ends p.1).2 := by
    unfold S10.chordShift
    fun_prop
  unfold cf
  exact m2.add (((m1.sub m2).mul m3).div (measurable_snd.add m3))

/-- The half-plane field, for all data. -/
def rd' (p : Fld dWin × PathData) : HField := pullAdd hWin (localCoord (cd' p.2)) (fun _ => -(p.2.2.1 * S10.heightGap)) p.1

theorem measurable_rd' : Measurable rd' := by
  have pD : points dWin = IGBlueprint.D := S10.points_dWin
  refine N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := hWin) (fun a => localCoord (cd' a)) (fun a _ => -(a.2.1 * S10.heightGap))
    (fun a => (cd'_conf a).1) (fun a => (cd'_conf a).2.injOn) (fun a z hz => pD ▸ (cd'_conf a).2.mapsTo hz) (fun z hz => ?_)
    (fun a => continuousOn_const) fun z _ => ?_
  · have e : (fun a : PathData => localCoord (cd' a) z) = fun a => cf a z := funext fun a => by
      show value (cd' a (pt z)) = _
      rw [cd'_pt a (H_sub hz)]; rfl
    show Measurable fun a : PathData => localCoord (cd' a) z
    rw [e]
    exact measurable_cf.comp (measurable_id.prodMk measurable_const)
  · exact (measurable_snd.fst.mul measurable_const).neg

/-- The chart of the caller, for all data. -/
def ev' (a : PathData) (z : ℂ) : Sph := a.1.embed (cf a z)

theorem measurable_embed : Measurable fun p : QuantumChart × ℂ => p.1.embed p.2 := by
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have hc : Measurable fun q : QuantumChart => q.chart := by
    have h : Measurable fun q : QuantumChart => (q.disk, q.chart) := comap_measurable _
    exact h.snd
  have h2 : Measurable (Function.uncurry fun (z : ℂ) (q : QuantumChart) => q.embed z) :=
    measurable_uncurry_of_continuous_of_measurable (fun q => q.continuous_embed) fun z =>
      (continuous_eval_const (F := C(S07.ClosedDisk, Sph)) (S11.closedRetraction z)).measurable.comp hc
  exact h2.comp (measurable_snd.prodMk measurable_fst)

theorem measurable_ev' : Measurable fun p : PathData × ℂ => ev' p.1 p.2 :=
  measurable_embed.comp ((measurable_fst.comp measurable_fst).prodMk measurable_cf)

theorem adm_disk' : LQGMetric.ZBAdmissible dWin :=
  LQGMetric.zbAdmissible_of_isBounded (show Bornology.IsBounded (points dWin) from S10.points_dWin.symm ▸ Metric.isBounded_ball)

theorem greenian_disk : Greenian dWin :=
  ⟨⟨0, show (0 : ℂ) ∈ points dWin from S10.points_dWin.symm ▸ Metric.mem_ball_self one_pos⟩, adm_disk'⟩

theorem measurable_shift' (c : ℝ) : Measurable fun h : Fld dWin => shift h c :=
  N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)

/-- The free fields with the random means are a measurable family. -/
theorem measurable_fresh : Measurable fun a : PathData => (gffLaw dWin fun _ => a.2.1 * S10.heightGap).map fun k => (a, k) := by
  have : IsProbabilityMeasure (gffLaw dWin fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw adm_disk' (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hm : Measurable fun p : PathData × Fld dWin => (p.1, shift p.2 (p.1.2.1 * S10.heightGap)) :=
    measurable_fst.prodMk (N25_2.measurable_shiftMap.comp (measurable_snd.prodMk (measurable_fst.snd.fst.mul measurable_const)))
  have he : (fun a : PathData => ((gffLaw dWin fun _ => a.2.1 * S10.heightGap).map fun k => (a, k)) B) =
      fun a => gffLaw dWin (fun _ => 0) (Prod.mk a ⁻¹' ((fun p : PathData × Fld dWin => (p.1, shift p.2 (p.1.2.1 * S10.heightGap))) ⁻¹' B)) := by
    funext a
    have e : (gffLaw dWin fun _ => a.2.1 * S10.heightGap) = (gffLaw dWin fun _ => 0).map fun h => shift h (a.2.1 * S10.heightGap) := by
      rw [N29_8Prop.gffLaw_shift greenian_disk continuousOn_const]; simp
    rw [Measure.map_apply measurable_prodMk_left hB, e, Measure.map_apply (measurable_shift' _) (measurable_prodMk_left hB)]
    rfl
  rw [he]
  exact measurable_measure_prodMk_left (hm hB)

/-- **The half-plane field of the caller is a free field.** -/
theorem rd'_law (a : PathData) : (gffLaw dWin fun _ => a.2.1 * S10.heightGap).map (fun h => rd' (h, a)) = wd.field 4 := by
  have pD : points dWin = IGBlueprint.D := S10.points_dWin
  have hc : IsConformalBijection (localCoord (cd' a)) (points hWin) (points dWin) := pD ▸ cd'_conf a
  have hS := measurable_shift' (-(a.2.1 * S10.heightGap))
  have he : (fun h => rd' (h, a)) = pullAdd hWin (localCoord (cd' a)) (fun _ => 0) ∘ fun h : Fld dWin => shift h (-(a.2.1 * S10.heightGap)) := by
    funext h
    have h1 := N27_1.TotalField.pullAdd_add_regular (U := dWin) (V := hWin) hc.1 hc.2.injOn hc.2.mapsTo (continuousOn_const (c := (0 : ℝ)))
      (continuousOn_const (c := -(a.2.1 * S10.heightGap))) (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet) h
    simp only [zero_add] at h1
    exact h1.symm
  have hm := measurable_pullAdd (U := dWin) (V := hWin) hc.1 hc.2.injOn hc.2.mapsTo (continuousOn_const (c := (0 : ℝ)))
  rw [he, ← Measure.map_map hm hS, N29_8Prop.gffLaw_shift greenian_disk continuousOn_const]
  simp only [add_neg_cancel]
  rw [map_pullAdd_zero hc adm_disk', ordinaryWord_field]

/-- **A null event of the datum and the free field is null for an ordinary path.** -/
theorem ordinary_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → PathData} {h : Ω → Fld dWin}
    (hP : S11.OrdinaryPath P a h) {K : PathData × HField → Prop} (hK : ∀ᵐ p ∂(P.map a).prod (wd.field 4), K p) :
    ∀ᵐ ω ∂P, K (a ω, rd' (h ω, a ω)) := by
  obtain ⟨ha, hh, -, hac⟩ := hP
  have : IsProbabilityMeasure (wd.field 4) := N7_1F.isProb_word 4 wd
  have : IsProbabilityMeasure (P.map a) := inferInstance
  set μ := P.map a with hμ
  set N : Set (PathData × HField) := toMeasurable (μ.prod (wd.field 4)) {p | ¬ K p} with hN
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have zN : (μ.prod (wd.field 4)) N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hK
  have mr : Measurable fun p : PathData × Fld dWin => (p.1, rd' (p.2, p.1)) :=
    measurable_fst.prodMk (measurable_rd'.comp measurable_swap)
  set N' : Set (PathData × Fld dWin) := (fun p : PathData × Fld dWin => (p.1, rd' (p.2, p.1))) ⁻¹' N with hN'
  have mN' : MeasurableSet N' := mr mN
  set κ : PathData → Measure (PathData × Fld dWin) := fun a => (gffLaw dWin (fun _ => a.2.1 * S10.heightGap)).map fun k => (a, k) with hκ
  have z1 : (μ.bind κ) N' = 0 := by
    rw [Measure.bind_apply mN' (measurable_fresh.aemeasurable (μ := μ))]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [(Measure.measure_prod_null mN).1 zN] with b hb
    show κ b N' = 0
    have hb' : (wd.field 4) (Prod.mk b ⁻¹' N) = 0 := hb
    have mb : Measurable fun h : Fld dWin => rd' (h, b) := measurable_rd'.comp (measurable_id.prodMk measurable_const)
    rw [← rd'_law b, Measure.map_apply mb (measurable_prodMk_left mN)] at hb'
    rw [hκ, Measure.map_apply measurable_prodMk_left mN']
    exact hb'
  have z2 := hac z1
  have z3 : ∀ᵐ p ∂P.map (fun ω => (a ω, h ω)), p ∉ N' := compl_mem_ae_iff.2 z2
  filter_upwards [ae_of_ae_map (ha.prodMk hh) z3] with ω hω
  by_contra hn
  exact hω (subset_toMeasurable _ _ hn)

theorem gd_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PathData} {h : Ω → Fld dWin} (hP : S11.OrdinaryPath P a h) :
    ∀ᵐ ω ∂P, Gd (a ω) :=
  hP.2.2.1.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

variable {C : Set Sample} {F : ℕ → Set Sph}

def fa' (a : PathData) : SphereMap := a.1.sphereMap ∘ cd' a

theorem fa'_pt (a : PathData) {z : ℂ} (hz : z ∈ Hbar) : ev' a z = fa' a (pt z) := by
  show a.1.embed (cf a z) = a.1.embed (value (cd' a (pt z)))
  rw [cd'_pt a hz]; rfl

theorem fa'_cont (a : PathData) : ContinuousOn (fa' a) (closure half) := by
  obtain ⟨h1, h2, h3⟩ := ends_spec a
  have hs : StripChart (cd' a) disc (pt (ends a).1) (pt (ends a).2) :=
    ⟨S10.Chord.discChord_chart h1 h2 h3, (S10.Chord.injective_discChord h1 h2 h3).injOn⟩
  intro z hz
  have h4 : cd' a z ∈ closure disc := (N38_1Fin.frontier_strip hs).2.1 ▸ mem_image_of_mem (cd' a) hz
  have h5 : cd' a z ≠ pole := by
    rw [N78Ray.closure_disc] at h4
    obtain ⟨w, -, e⟩ := h4
    rw [← e]; exact OnePoint.coe_ne_infty w
  exact (a.1.continuous_embed.continuousAt.comp (WindSwap.continuousAt_value h5)).comp_continuousWithinAt (hs.1.1.2 z hz)

/-- The stage of the field, tested in the moving chart. -/
theorem ae_stage (μ : Measure PathData) [SFinite μ] (hC : Carrier 4 C) (hF : ∀ i, IsClosed (F i)) :
    ∀ᵐ p ∂μ.prod (wd.field 4), ∃ X : Stage, Tested 4 C wd X p.2 (fun i => closure half ∩ fa' p.1 ⁻¹' F i) ∧ graphPath 4 wd p.2 = X.path := by
  have : IsProbabilityMeasure (wd.field 4) := N7_1F.isProb_word 4 wd
  have : IsProbabilityMeasure (coupled 4 wd) := N2_3KK.isProbabilityMeasure_coupled (by norm_num) wd_ordered
  have h1 := ae_param_tested (φ := fa') (ev := ev') μ hC hF measurable_ev' (Eventually.of_forall fun a => ⟨fa'_cont a, fun z hz => fa'_pt a hz⟩)
  have h2 : ∀ᵐ p ∂μ.prod (coupled 4 wd), graphPath 4 wd p.2.2 = p.2.1.path := Measure.quasiMeasurePreserving_snd.ae ae_graph_path
  have e : (μ.prod (wd.field 4)).map (Prod.map id fun h => (sampleStage (4, wd, h), h)) = μ.prod (coupled 4 wd) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_sample, Measure.map_id, sample_law]
  rw [← e] at h1 h2
  have hm : AEMeasurable (Prod.map id fun h => (sampleStage (4, wd, h), h)) (μ.prod (wd.field 4)) :=
    (measurable_id.prodMap measurable_sample).aemeasurable
  filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm h2] with p h1 h2
  exact ⟨_, h1, h2⟩

/-- **The path of a random caller is ridden.** -/
theorem ae_random {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → PathData} {h : Ω → Fld dWin}
    (hP : S11.OrdinaryPath P a h) (hC : Carrier 4 C) (hF : ∀ i, IsClosed (F i)) :
    ∀ᵐ ω ∂P, Gd (a ω) ∧ ∃ X κ, Ridden C (fa (a ω)) X (rd (a ω) (h ω)) F ((a ω).path (h ω)) κ := by
  have : IsProbabilityMeasure (P.map a) := inferInstance
  filter_upwards [gd_ae hP, ordinary_ae hP (ae_stage (P.map a) hC hF)] with ω hg hω
  refine ⟨hg, ?_⟩
  obtain ⟨X, T, hX⟩ := hω
  have e1 : cd' (a ω) = cd (a ω) := cd'_eq ⟨hg.x1, hg.y1, hg.ne⟩
  have e2 : rd' (h ω, a ω) = rd (a ω) (h ω) := by unfold rd' rd; rw [e1]
  have e3 : fa' (a ω) = fa (a ω) := by unfold fa' fa; rw [e1]
  simp only [e2, e3] at T hX
  have hc := hg.cht
  have h1 := ridden_of T hc.cont hc.inj hX
  have h2 : (a ω).path (h ω) = (graphPath 4 wd (rd (a ω) (h ω))).map (fa (a ω)) := by
    unfold PathData.path S10.branch
    rw [S10.chordChart_disc hg.x1 hg.y1]
    show ((graphPath 4 wd (rd (a ω) (h ω))).map (cd (a ω))).map (a ω).1.sphereMap = _
    have h3 : (graphPath 4 wd (rd (a ω) (h ω))).trace ⊆ closure half := by
      rw [hX]; exact N4_1.trace_path_subset T.reg.gen
    have cS : ContinuousOn (a ω).1.sphereMap (closure disc) := fun x hx => by
      have hx' : x ≠ pole := by
        rw [N78Ray.closure_disc] at hx
        obtain ⟨w, -, e⟩ := hx
        rw [← e]; exact OnePoint.coe_ne_infty w
      exact ((a ω).1.continuous_embed.continuousAt.comp (WindSwap.continuousAt_value hx')).continuousWithinAt
    exact N17_2Chart.map_map cpt_half isClosed_closure.isCompact h3 hg.strip.1.1.2
      (fun z hz => (N38_1Fin.frontier_strip hg.strip).2.1 ▸ mem_image_of_mem (cd (a ω)) hz) cS
  rw [h2]; exact h1

/-- **P6.13 for random callers.** -/
theorem P6_13_random_of : CriticalFK.S11.P6_13_random := by
  intro Ω _ P a b h k V hprob hA hB
  obtain ⟨C, hC, G, Q, E, hL⟩ := exists_loaded (show (0 : ℝ) < 4 by norm_num)
  obtain ⟨F, hF⟩ := exists_fam
  filter_upwards [ae_random hA hC hF.1, ae_random hB hC hF.1] with ω h1 h2
  obtain ⟨g1, X, κ, A⟩ := h1
  obtain ⟨g2, Y, ν, B⟩ := h2
  intro hs s t u v
  dsimp only
  intro hm
  rw [g1.chart, g2.chart] at hm
  exact matched_eq hF hL (two_inside g1 g2 hs.1) (sameFld_inside g1 g2 hs) A B (fol_refl _) (fol_refl _) hm

/-- **P6.13.** -/
theorem P6_13_of : CriticalFK.S11.P6_13 := ⟨P6_13_fixed_of, P6_13_random_of⟩

#print axioms P6_13_source_of
#print axioms P6_13_markers_of
#print axioms P6_13_continuation_of
#print axioms P6_13_of

end CriticalFK.P226
