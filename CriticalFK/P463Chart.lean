import CriticalFK.P463Loops

/-! P463: **`S44.Q13_chart`** from `S43.U6_1a`: the trunk and the loops of the exploration, seen in the disk, are the level line and the
cells of the full layer of the field. For fixed marks: covariance and uniqueness; for random marks: Fubini, all relations being Borel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal NNReal Classical ComplexConjugate
namespace CriticalFK.P463
open S44 (GoodMarks chordField loopLayer toHalf)
open S10 (heightGap twoValued)
open S04 (DiskAut autMap)
open P110 (Mo)

/-- The image of the loops in the disk. -/
def push (q : ℂ × ℂ) (B : S10.Layer) : S10.Layer := P212.pushL (autMap (chartAut (mk_good q))) B

theorem pos_gap : 0 < 2 * heightGap := mul_pos two_pos S10.heightGap_pos
theorem two_gap : 2 * heightGap ≤ 2 * heightGap + 2 * heightGap := by linarith [pos_gap]

/-- **The loops for fixed marks.** -/
theorem loops_fixed (h1 : S43.U6_1a) (q : ℂ × ℂ) (c : ℝ) : ∀ᵐ J ∂S44.levelLaw (c * heightGap),
    SameL dWin (c * heightGap) (push q (loopLayer (chordField (c * heightGap) (mk q).1 (mk q).2 J))) (S10.fullLayer dWin c J) := by
  have hU := P227.disc_admissible
  have hF := (h1.2.1 dWin S10.round_isDirichletDomain 0 _ _ pos_gap pos_gap two_gap).1
  have hG := P211.up_map hU (c * heightGap) (P212.push_map (jordan_aut (chartAut (mk_good q))) hU hU hF)
  rw [zero_add] at hG
  have h := (h1.2.1 dWin S10.round_isDirichletDomain (c * heightGap) _ _ pos_gap pos_gap two_gap).2 _ hG.2
  refine (ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable h).mono fun J hJ => ?_
  unfold push S44.loopLayer
  rw [loop_field (mk_good q) (c * heightGap) J]
  exact ⟨hJ.1, hJ.2⟩

theorem measurable_loops (h1 : S43.U6_1a) : Measurable loopLayer :=
  (h1.2.1 dWin S10.round_isDirichletDomain 0 _ _ pos_gap pos_gap two_gap).1.1.comp
    (P213.measurable_pullAdd toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const)

theorem measurable_par : Measurable fun q : ℂ × ℂ => par (mk q).1 (mk q).2 := by
  have h1 : Measurable fun q : ℂ × ℂ => P101.mid (mk q).1 (mk q).2 := P101.measurable_mid.comp measurable_mk
  have h2 : Measurable fun q : ℂ × ℂ => (mk q).1 := measurable_mk.fst
  have h3 : Measurable fun q : ℂ × ℂ => conj (P101.mid (mk q).1 (mk q).2) := Complex.continuous_conj.measurable.comp h1
  unfold par
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_const.add h3).div (h3.sub measurable_const)
  · exact ((h2.mul h1).mul ((measurable_const.mul h1).sub measurable_const)).div (measurable_const.add h1)

theorem measurable_aut (z : ℂ) : Measurable fun q : ℂ × ℂ => autMap (chartAut (mk_good q)) z := by
  have h1 := measurable_par.fst
  have h2 := measurable_par.snd
  have h3 : Measurable fun q : ℂ × ℂ => conj (par (mk q).1 (mk q).2).1 := Complex.continuous_conj.measurable.comp h1
  exact (h2.mul (measurable_const.sub h1)).div (measurable_const.sub (h3.mul measurable_const))

theorem measurable_push {Ω : Type} [MeasurableSpace Ω] {X : Ω → ℂ × ℂ} (hX : Measurable X) {B : Ω → S10.Layer} (hB : Measurable B) :
    Measurable fun ω => push (X ω) (B ω) :=
  push_family (φ := fun ω => autMap (chartAut (mk_good (X ω)))) (fun _ => jordan_aut _) (fun z => (measurable_aut z).comp hX) hB

/-- **The loops for random marks.** -/
theorem loops_random (h1 : S43.U6_1a) (ν : Measure (ℂ × ℂ)) (c : ℝ) : ∀ᵐ w ∂ν.prod (S44.levelLaw (c * heightGap)),
    SameL dWin (c * heightGap) (push w.1 (loopLayer (chordField (c * heightGap) (mk w.1).1 (mk w.1).2 w.2))) (S10.fullLayer dWin c w.2) := by
  have := levelLaw_prob (c * heightGap)
  have m1 : Measurable fun w : (ℂ × ℂ) × Fld dWin => chordField (c * heightGap) (mk w.1).1 (mk w.1).2 w.2 :=
    measurable_chordMk.comp (f := fun w : (ℂ × ℂ) × Fld dWin => ((c * heightGap, w.1.1, w.1.2, w.2) : ℝ × ℂ × ℂ × Fld dWin)) (by fun_prop)
  have m2 := (measurable_loops h1).comp m1
  have m3 := measurable_push (X := fun w : (ℂ × ℂ) × Fld dWin => w.1) measurable_fst m2
  have m4 : Measurable fun w : (ℂ × ℂ) × Fld dWin => S10.fullLayer dWin c w.2 :=
    (h1.2.1 dWin S10.round_isDirichletDomain (c * heightGap) _ _ pos_gap pos_gap two_gap).1.1.comp measurable_snd
  exact ae_fub ν _ (measurable_same dWin (c * heightGap) m3 m4) fun q => loops_fixed h1 q c

/-! ## Almost sure facts of the field of `crit`, for random marks -/

/-- What holds for almost every half-plane field holds for the chord field of random marks. -/
theorem ae_chord {ν : Measure (ℂ × ℂ)} [SFinite ν] (c : ℝ) {p : HField → Prop} (h : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), p k) :
    ∀ᵐ w ∂ν.prod (S44.levelLaw c), p (chordField c (mk w.1).1 (mk w.1).2 w.2) := by
  have := S44.zeroLaw_prob
  have h1 := mark_field ν (X := fun q : ℂ × ℂ => q) measurable_id c
  exact h1.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae h)

theorem ae_half : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), (S44.line k).Simple ∧ halfChord (S44.line k) := by
  have ha := (N7_4Fin.ae_chordal (by norm_num : (0 : ℝ) < 4) P227.lineWord_legal.1).1 P227.ae_simple_chord
  rwa [P213.lineWord_field] at ha

theorem ae_inside (h1 : S43.U6_1a) : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), S10.ValidLayer dWin (loopLayer k) := by
  have hF := (h1.2.1 dWin S10.round_isDirichletDomain 0 _ _ pos_gap pos_gap two_gap).1
  have h := (P212.map_spec hF).1
  have ho : IsConformalBijection toHalf (dWin : Set ℂ) (hWin : Set ℂ) := by
    refine ⟨toHalf_conf.diff, toHalf_conf.maps, toHalf_conf.inj, fun z hz => ?_⟩
    have hz' : 0 < z.im := hz
    have h0 : z + 2 * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    refine ⟨_, ?_, S44.toHalf_inv h0⟩
    refine P88.mem_disk.2 ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith
  rw [← P213.map_pullAdd_zero ho IGBlueprint.Lib.N7_1F.hWin_adm] at h
  have hm : Measurable (pullAdd (U := hWin) dWin toHalf (fun _ => 0)) :=
    P213.measurable_pullAdd toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const
  exact (ae_of_ae_map hm.aemeasurable h).mono fun k hk => hk.1

theorem ae_cov (ν : Measure (ℂ × ℂ)) [SFinite ν] (c : ℝ) : ∀ᵐ w ∂ν.prod (S44.levelLaw c),
    Cov (Real.log (fac (mk w.1).1 (mk w.1).2), chordField c (mk w.1).1 (mk w.1).2 w.2) := by
  have := S44.zeroLaw_prob
  have hv : Measurable fun q : ℂ × ℂ => Real.log (fac (mk q).1 (mk q).2) := by
    have h1 : Measurable fun q : ℂ × ℂ => P101.mid (mk q).1 (mk q).2 := P101.measurable_mid.comp measurable_mk
    exact Real.measurable_log.comp (measurable_const.div (measurable_const.mul (Complex.measurable_im.comp h1)))
  exact (mark_field ν (X := fun q : ℂ × ℂ => q) measurable_id c).quasiMeasurePreserving.ae (ae_line_random ν hv)

/-! ## The theorem -/

theorem image_filling {x y : ℂ} (h : GoodMarks x y) (k : HField) (n : ℕ) :
    localCoord (S05.parentChart (S07.geometricMarks x y)) '' S44.filling k n =
      autMap (chartAut h) '' points (S10.cell dWin (loopLayer k) n) := by
  unfold S44.filling
  rw [image_image]
  refine image_congr fun w hw => ?_
  have hw' : w ∈ points dWin := P202.cell_le' _ _ _ hw
  rw [chart_value h (le_of_lt (show 0 < (toHalf w).im from toHalf_conf.maps hw')), chartAut_eq h (P88.mem_disk.1 hw')]

/-- **`S44.Q13_chart`.** -/
theorem Q13_chart_of (h1 : CriticalFK.S43.U6_1a) : CriticalFK.S44.Q13_chart := by
  intro c ν hν
  have := hν.1
  have := levelLaw_prob (c * heightGap)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν.2, loops_random h1 ν c, ae_chord (c * heightGap) ae_half,
    ae_chord (c * heightGap) (ae_inside h1), ae_cov ν (c * heightGap)] with w hg hl hh hi hc
  have hm : mk w.1 = (w.1.1, w.1.2) := ite_eq_left hg
  unfold push at hl
  constructor
  · rw [hm] at hh hc
    refine branch_of hg c w.2 ?_ hh.2.2.2
    unfold Cov at hc
    rwa [Real.exp_log (fac_pos hg)] at hc
  · have hj := jordan_aut (chartAut (mk_good w.1))
    have h2 := cells_eq hj (P212.inside_of_valid hi) hl
    have e : ∀ k n, localCoord (S05.parentChart (S07.geometricMarks w.1.1 w.1.2)) '' S44.filling k n =
        autMap (chartAut (mk_good w.1)) '' points (S10.cell dWin (loopLayer k) n) := fun k n => by
      rw [← image_filling (mk_good w.1), hm]
    have e2 : chordField (c * heightGap) (mk w.1).1 (mk w.1).2 w.2 = chordField (c * heightGap) w.1.1 w.1.2 w.2 := by rw [hm]
    rw [e2] at h2
    simp only [e]
    exact h2

end CriticalFK.P463
