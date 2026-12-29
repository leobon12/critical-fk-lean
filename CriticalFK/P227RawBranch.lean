import CriticalFK.P227Signs
import CriticalFK.S10ChecksChart
import CriticalFK.S10Checks
import IGBlueprint.Lib.Hydro
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N7_4FinL
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N62_1FinPol
import IGBlueprint.Lib.N78_MvcEvt
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.ExtWangWuLevelPath
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N4_1PhysicalRecordTrace

/-! The paths of a fan of the disk with random ends, independent of the field:
simple, with the right ends, and no path passes through the target of another.
The pull back is jointly measurable in the ends and the field, so that Fubini
applies; for fixed ends the read path has the chordal law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical ENNReal
namespace CriticalFK.P227

abbrev lineWord : Word := Word.adjacent (-1) (-1)

theorem lineWord_legal : lineWord.legal :=
  ExtWangWuLevel.legal_adjacent (by norm_num) (by norm_num)

theorem lineWord_field : lineWord.field 4 = gffLaw hWin (fun _ => 0) := by
  apply N79_2.gffLaw_congr
  intro z hz
  have h := N9_5Fin.mean_adj 4 (-1) (-1) hz
  simpa [N9_5Fin.two] using h

/-- The free field with mean zero under a conformal bijection (as in P226Marginals). -/
theorem map_pullAdd {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f (points V) (points U)) (hU : LQGMetric.ZBAdmissible U) :
    (gffLaw U (fun _ => 0)).map (pullAdd V f (fun _ => 0)) = gffLaw V (fun _ => 0) := by
  have key : ∀ (hW : LQGMetric.ZBAdmissible (N4_1.imgWin V f hf.1 hf.2.injOn)),
      (gffLaw (N4_1.imgWin V f hf.1 hf.2.injOn) (fun _ => 0)).map
        (pullAdd V f (fun _ => 0)) = gffLaw V (fun _ => 0) := by
    intro hW
    have hd := hf.1
    have hi := hf.2.injOn
    have hV := zbAdmissible_of_conf (N4_1.bij_imgWin hd hi) hW
    have hself {W : Window} (h : Fld W) : restrictField W h = h := by
      rw [N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]
    have he : pullAdd (U := N4_1.imgWin V f hd hi) V f (fun _ => 0) =
        distPullback (N4_1.bij_imgWin hd hi) := by
      funext h
      rw [N4_1.pullAdd_eq_pull hd hi le_rfl le_rfl
        (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)
        locallyIntegrableOn_zero, N79_2.restrictDist_self, hself]
      simp only [N25_2.regular_zero, add_zero]
    rw [he]
    exact N25_2.map_eq_gffLaw_zero hV
      (isZeroBoundaryGFF_distPullback (N4_1.bij_imgWin hd hi)
        (N25_2.isZeroBoundaryGFF_gffLaw_zero hW))
  have he : N4_1.imgWin V f hf.1 hf.2.injOn = U :=
    TopologicalSpace.Opens.ext hf.2.image_eq
  have h := key (he.symm ▸ hU)
  rw [← he]
  exact h

/-- Pairs of different circle points. -/
def Ends (p : ℂ × ℂ) : Prop := ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.1 ≠ p.2

theorem measurableSet_ends : MeasurableSet {p : ℂ × ℂ | Ends p} :=
  (measurableSet_eq_fun measurable_fst.norm measurable_const).inter
    ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter
      (measurableSet_eq_fun measurable_fst measurable_snd).compl)

/-- Bad pairs are replaced by one fixed pair. -/
def fixEnds (p : ℂ × ℂ) : ℂ × ℂ := if Ends p then p else (1, -1)

theorem fixEnds_ends (p : ℂ × ℂ) : Ends (fixEnds p) := by
  unfold fixEnds
  split_ifs with h
  · exact h
  · refine ⟨by simp, by simp, ?_⟩
    intro h0
    have := congrArg Complex.re h0
    norm_num at this

theorem measurable_fixEnds : Measurable fixEnds :=
  Measurable.ite measurableSet_ends measurable_id measurable_const

theorem disc_admissible : LQGMetric.ZBAdmissible dWin :=
  LQGMetric.zbAdmissible_of_isBounded S10.round_isJordanWindow.2

/-- The coordinate of the chart of a pair. -/
def chartOf (p : ℂ × ℂ) : ℂ → ℂ := localCoord (discChord (fixEnds p).1 (fixEnds p).2)

theorem chartOf_conf (p : ℂ × ℂ) : IsConformalBijection (chartOf p) (points hWin) (points dWin) := by
  obtain ⟨h1, h2, h3⟩ := fixEnds_ends p
  have h := (discChord_chart h1 h2 h3).1.1
  have hd : (disc : Set Sph) = pt '' points dWin := S10.onSphere_dWin.symm
  exact Hydro.isConformalBijection_localCoord (hd ▸ h)

theorem chartOf_apply (p : ℂ × ℂ) {z : ℂ} (hz : z ∈ points hWin) :
    chartOf p z = (fixEnds p).2 + ((fixEnds p).1 - (fixEnds p).2) *
      chordShift (fixEnds p).1 (fixEnds p).2 /
        (z + chordShift (fixEnds p).1 (fixEnds p).2) := by
  obtain ⟨h1, h2, h3⟩ := fixEnds_ends p
  have hz' : 0 < z.im := hz
  show value (discChord _ _ (pt z)) = _
  rw [discChord_pt (shift_ne h1 h2 h3 hz'.le)]; rfl

/-- The half-plane field of a pair of ends. -/
def halfRead (q : Fld dWin × (ℂ × ℂ)) : HField := pullAdd hWin (chartOf q.2) (fun _ => 0) q.1

theorem measurable_halfRead : Measurable halfRead := by
  refine N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := hWin) chartOf (fun _ _ => 0)
    (fun p => (chartOf_conf p).1) (fun p => (chartOf_conf p).2.injOn)
    (fun p => (chartOf_conf p).2.mapsTo) (fun z hz => ?_) (fun _ => continuousOn_const)
    (fun _ _ => measurable_const)
  rw [show (fun p => chartOf p z) = _ from funext fun p => chartOf_apply p hz]
  have h1 := measurable_fixEnds.fst
  have h2 := measurable_fixEnds.snd
  have h3 : Measurable fun p => chordShift (fixEnds p).1 (fixEnds p).2 := by
    unfold chordShift
    exact measurable_const.mul (measurable_const.sub (h2.mul (Complex.continuous_conj.measurable.comp h1)))
  exact h2.add (((h1.sub h2).mul h3).div (measurable_const.add h3))

/-- The path in the half plane. -/
def halfPath (q : Fld dWin × (ℂ × ℂ)) : Curve := graphPath 4 lineWord (halfRead q)

theorem measurable_halfPath : Measurable halfPath :=
  (N7_4Fin.meas_graph (by norm_num : (0 : ℝ) < 4) lineWord_legal.1).comp measurable_halfRead

theorem halfPath_law (p : ℂ × ℂ) {Q : Curve → Prop} (hQ : ∀ᵐ c ∂chordal 4 lineWord, Q c) :
    ∀ᵐ h ∂gffLaw dWin (fun _ => 0), Q (halfPath (h, p)) := by
  have ha := (N7_4Fin.ae_chordal (by norm_num : (0 : ℝ) < 4) lineWord_legal.1).1 hQ
  rw [lineWord_field, ← map_pullAdd (chartOf_conf p) disc_admissible] at ha
  have hm : Measurable fun h : Fld dWin => halfRead (h, p) :=
    measurable_halfRead.comp (measurable_id.prodMk measurable_const)
  exact ae_of_ae_map hm.aemeasurable ha

instance disc_gff_prob : IsProbabilityMeasure (gffLaw dWin fun _ => 0) :=
  N25_2.isProbabilityMeasure_gffLaw disc_admissible
    ((locallyIntegrable_const _).locallyIntegrableOn _)

/-- Fubini for a measurable event of ends and path. -/
theorem ae_random {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {e : Ω → ℂ × ℂ} (he : Measurable e) {S : Set (Ω × Curve)} (hS : MeasurableSet S)
    (h : ∀ ω, ∀ᵐ c ∂chordal 4 lineWord, (ω, c) ∉ S) :
    ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), (w.1, halfPath (w.2, e w.1)) ∉ S := by
  have hm : Measurable fun w : Ω × Fld dWin => (w.1, halfPath (w.2, e w.1)) :=
    measurable_fst.prodMk (measurable_halfPath.comp
      (measurable_snd.prodMk (he.comp measurable_fst)))
  have hN : MeasurableSet {w : Ω × Fld dWin | (w.1, halfPath (w.2, e w.1)) ∈ S} := hm hS
  have h0 : (μ.prod (gffLaw dWin fun _ => 0))
      {w : Ω × Fld dWin | (w.1, halfPath (w.2, e w.1)) ∈ S} = 0 := by
    rw [Measure.measure_prod_null hN]
    exact ae_of_all _ fun ω => measure_eq_zero_iff_ae_notMem.2 (halfPath_law (e ω) (h ω))
  exact measure_eq_zero_iff_ae_notMem.1 h0

/-- The physical path is the image of the half-plane path. -/
theorem branch_eq {x y : ℂ} (h : Ends (x, y)) (k : Fld dWin) :
    S10.branch dWin 0 (pt x) (pt y) k = (halfPath (k, (x, y))).map (discChord x y) := by
  have hf : fixEnds (x, y) = (x, y) := ite_eq_left h
  have h1 : S10.chordChart dWin (pt x) (pt y) = discChord x y := S10.chordChart_disc h.1 h.2.1
  unfold S10.branch halfPath halfRead chartOf
  simp only [h1, hf, zero_mul, neg_zero]

theorem ae_simple_chord : ∀ᵐ c ∂chordal 4 lineWord, c.Simple ∧ halfChord c :=
  N7_4.ae_simple_halfChord_legal (by norm_num [ordinary]) lineWord_legal

theorem ae_miss {t : ℝ} (ht : t ≠ 0) : ∀ᵐ c ∂chordal 4 lineWord, realPt t ∉ c.trace := by
  refine N62_1Fin.polar_of_crit (by norm_num) lineWord_legal (fun s r hr => ?_) ht
  have : lineWord.cum s r = -1 := by
    cases s
    · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ r then (-1 : ℝ) else 0) = -1
      simp [hr]
    · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ r then (-1 : ℝ) else 0) = -1
      simp [hr]
  rw [this]; norm_num [crit]

/-- What the image of a simple half-plane chord is in the disk. -/
theorem image_chord {x y : ℂ} (h : Ends (x, y)) {c : Curve} (hs : c.Simple) (hc : halfChord c) :
    (c.map (discChord x y)).Simple ∧ (c.map (discChord x y)).start = pt x ∧
      (c.map (discChord x y)).finish = pt y ∧
      (c.map (discChord x y)).trace ⊆ closure disc ∧
      (c.map (discChord x y)).trace = discChord x y '' c.trace := by
  obtain ⟨h1, h2, h3⟩ := h
  have hK : IsCompact (closure (half : Set Sph)) := isClosed_closure.isCompact
  have hcont := continuous_discChord h1 h2 h3
  have hinj := (injective_discChord h1 h2 h3).injOn (s := closure half)
  obtain ⟨hs0, hf0, hsub⟩ := hc
  have hne : ¬ c.trace.Subsingleton := fun hh => by
    have := hh (mem_image_of_mem c.run (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ unitInterval))
      (mem_image_of_mem c.run (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ unitInterval))
    exact OnePoint.coe_ne_infty 0 (hs0.symm.trans (this.trans hf0))
  obtain ⟨-, -, -, k0, k1, hrun, -⟩ :=
    N5_4.mapped_prefix_clock hK hsub hcont.continuousOn hinj hne
  have ht := N4_1.trace_map_compact hK hsub hcont.continuousOn
  refine ⟨N9_3Fin.simple_map' hK hs hsub hcont.continuousOn hinj, ?_, ?_, ?_, ht⟩
  · have := hrun 0
    rw [k0] at this
    exact this.trans ((congrArg _ hs0).trans (discChord_zero h1 h2 h3))
  · have := hrun 1
    rw [k1] at this
    exact this.trans ((congrArg _ hf0).trans (discChord_pole x y))
  · rw [ht]
    refine (image_mono hsub).trans ?_
    exact image_subset_iff.2 (((discChord_chart h1 h2 h3).1.1.2.2.1.mapsTo).closure hcont)

/-- The facts of the paths which do not concern pairs of paths. -/
def RawFan (x : ℂ) (y : ℕ → ℂ) (p : ℕ → Curve) : Prop :=
  ∀ i, (p i).Simple ∧ (p i).start = pt x ∧ (p i).finish = pt (y i) ∧
    (p i).trace ⊆ closure disc ∧ ∀ j, j ≠ i → pt (y j) ∉ (p i).trace

/-- A list of different points of the circle. -/
def GoodList (e : ℂ × (ℕ → ℂ)) : Prop :=
  ‖e.1‖ = 1 ∧ Function.Injective e.2 ∧ ∀ n, ‖e.2 n‖ = 1 ∧ e.2 n ≠ e.1

theorem GoodList.ends {e : ℂ × (ℕ → ℂ)} (h : GoodList e) (i : ℕ) : Ends (e.1, e.2 i) :=
  ⟨h.1, (h.2.2 i).1, (h.2.2 i).2.symm⟩

/-- **A random list of ends, independent of the field.** -/
theorem raw_fan (μ : Measure (ℂ × (ℕ → ℂ))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ e ∂μ, GoodList e) :
    ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)),
      RawFan w.1.1 w.1.2 (fun i => S10.branch dWin 0 (pt w.1.1) (pt (w.1.2 i)) w.2) := by
  have hy : ∀ i, Measurable fun e : ℂ × (ℕ → ℂ) => e.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hend : ∀ i, Measurable fun e : ℂ × (ℕ → ℂ) => (e.1, e.2 i) := fun i =>
    measurable_fst.prodMk (hy i)
  let N := toMeasurable (chordal 4 lineWord) {c | ¬ (c.Simple ∧ halfChord c)}
  have hN0 : chordal 4 lineWord N = 0 := (measure_toMeasurable _).trans (ae_iff.1 ae_simple_chord)
  have h1 : ∀ i, ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)),
      (halfPath (w.2, (w.1.1, w.1.2 i))).Simple ∧ halfChord (halfPath (w.2, (w.1.1, w.1.2 i))) := by
    intro i
    have := ae_random μ (hend i) (S := Prod.snd ⁻¹' N)
      (measurable_snd (measurableSet_toMeasurable _ _))
      fun ω => measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with w hw
    by_contra hn
    exact hw (subset_toMeasurable _ _ hn)
  let t : ℕ → ℕ → ℂ × (ℕ → ℂ) → ℝ := fun i j e => (chordCoord e.1 (e.2 i) (e.2 j)).re
  have ht : ∀ i j, Measurable (t i j) := by
    intro i j
    have h3 : Measurable fun e : ℂ × (ℕ → ℂ) => chordShift e.1 (e.2 i) := by
      unfold chordShift
      exact measurable_const.mul (measurable_const.sub
        ((hy i).mul (Complex.continuous_conj.measurable.comp measurable_fst)))
    exact Complex.measurable_re.comp ((h3.mul (measurable_fst.sub (hy j))).div ((hy j).sub (hy i)))
  have h2 : ∀ i j, ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)),
      t i j w.1 ≠ 0 → realPt (t i j w.1) ∉ (halfPath (w.2, (w.1.1, w.1.2 i))).trace := by
    intro i j
    let S : Set ((ℂ × (ℕ → ℂ)) × Curve) :=
      {q | t i j q.1 ≠ 0} ∩ {q | realPt (t i j q.1) ∈ q.2.trace}
    have hS : MeasurableSet S := by
      refine MeasurableSet.inter ?_ ?_
      · exact ((ht i j).comp measurable_fst) (measurableSet_singleton 0).compl
      · exact (measurable_snd.prodMk ((ht i j).comp measurable_fst)) N78_Mvc.meas_on
    have := ae_random μ (hend i) hS fun ω => by
      by_cases h0 : t i j ω = 0
      · exact ae_of_all _ fun c hc => hc.1 h0
      · exact (ae_miss h0).mono fun c hc hh => hc hh.2
    filter_upwards [this] with w hw h0 hm
    exact hw ⟨h0, hm⟩
  have hg : ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), GoodList w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun i => ae_all_iff.2 (h2 i), hg]
    with w k1 k2 hw i
  have hE := hw.ends i
  beta_reduce
  rw [branch_eq hE]
  obtain ⟨a1, a2, a3, a4, a5⟩ := image_chord hE (k1 i).1 (k1 i).2
  refine ⟨a1, a2, a3, a4, fun j hj hm => ?_⟩
  have hji : w.1.2 j ≠ w.1.2 i := fun h => hj (hw.2.1 h)
  obtain ⟨hn, hv⟩ := discChord_coord hE.1 hE.2.1 hE.2.2 hji
  have him := chordCoord_im hE.1 hE.2.1 hE.2.2 hji (hw.2.2 j).1
  have hre : pt (chordCoord w.1.1 (w.1.2 i) (w.1.2 j)) = realPt (t i j w.1) :=
    congrArg pt (Complex.ext (by simp [t]) (by simpa using him))
  rw [a5] at hm
  obtain ⟨u, hu, huv⟩ := hm
  have hu' : u = realPt (t i j w.1) := by
    rw [← hre]; exact injective_discChord hE.1 hE.2.1 hE.2.2 (huv.trans hv.symm)
  refine k2 i j (fun h0 => ?_) (hu' ▸ hu)
  have hz : chordCoord w.1.1 (w.1.2 i) (w.1.2 j) = 0 := Complex.ext h0 him
  have h5 : chordShift w.1.1 (w.1.2 i) ≠ 0 :=
    right_ne_zero_of_mul (chord_factor_ne hE.1 hE.2.1 hE.2.2)
  unfold chordCoord at hz
  rcases div_eq_zero_iff.1 hz with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact h5 h
    · exact (hw.2.2 j).2 (sub_eq_zero.1 h).symm
  · exact hji (sub_eq_zero.1 h)

end CriticalFK.P227
#print axioms CriticalFK.P227.raw_fan
