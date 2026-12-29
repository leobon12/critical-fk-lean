import CriticalFK.P472Split
import CriticalFK.P472Mix

/-! P472, part 8b: **the side lengths of a critical surface as Borel functions of its field.** They are read in a random chart, so that the
value does not depend on the chart in which the field is given. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S04
open P88 (moved act autM autI)
open P104 (LM)
open P112 (Marks)
open P106 (Gen drv Wr)
open QuantumZipper (H fwdMapInv)

/-- The boundary measure in the chart `g`. -/
def Lg (p : DiskAut × HField) : FiniteMeasure ℂ := finiteVersion (LM 2 (moved 2 p.1 p.2))

theorem Lg_meas : Measurable Lg := by
  have h1 : Measurable fun k : HField => LM 2 k := (Measure.measurable_map _ P91.measurable_bd).comp P99.measurable_halfLength_two
  have h2 := P88.measurable_moved 2
  exact P91.measurable_finiteVersion.comp (Measurable.comp (g := fun k : HField => LM 2 k) (f := fun p : DiskAut × HField => moved 2 p.1 p.2) h1 h2)

theorem inv_meas (z : ℂ) : Measurable fun g : DiskAut => autMap (autI g) z :=
  Measurable.comp (g := fun p : DiskAut × ℂ => autMap p.1 p.2) (f := fun g : DiskAut => (autI g, z)) P88.measurable_autMap2
    (P88.measurable_autI.prodMk measurable_const)

/-- The arc from the end `0` to the end `∞`, and the whole length. -/
def Am (k : HField) : ℝ := (∫⁻ g, arcM (Lg (g, k), autMap (autI g) (-1), autMap (autI g) 1) ∂automorphismLaw).toReal
def Tm (k : HField) : ℝ := (∫⁻ g, (Lg (g, k) : Measure ℂ) univ ∂automorphismLaw).toReal
def Sp (k : HField) : S05.Split := (Am k, Tm k - Am k)

theorem Tm_meas : Measurable Tm := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  exact (Measurable.lintegral_prod_left' (f := fun p : DiskAut × HField => (Lg p : Measure ℂ) univ) (P91.measurable_mass.comp Lg_meas)).ennreal_toReal

theorem Am_meas : Measurable Am := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have h1 : Measurable fun p : DiskAut × HField => ((Lg p, autMap (autI p.1) (-1), autMap (autI p.1) 1) : FiniteMeasure ℂ × ℂ × ℂ) :=
    Lg_meas.prodMk (((inv_meas (-1)).comp measurable_fst).prodMk ((inv_meas 1).comp measurable_fst))
  exact (Measurable.lintegral_prod_left' (f := fun p : DiskAut × HField => arcM (Lg p, autMap (autI p.1) (-1), autMap (autI p.1) 1))
    (arcM_meas.comp h1)).ennreal_toReal

theorem Sp_meas : Measurable Sp := Am_meas.prodMk (Tm_meas.sub Am_meas)

/-- In almost every chart the boundary measure is the image of the own one. -/
theorem Lg_ae {k : HField} (F : Good4 k) (θ : DiskAut) :
    ∀ᵐ g ∂automorphismLaw, (Lg (g, moved 2 θ k) : Measure ℂ) = (LM 2 k).map (autMap (autI (autM θ g))) := by
  filter_upwards [(P88.qmp_left θ).ae F.cg] with g hg
  have e : moved 2 g (moved 2 θ k) = moved 2 (autM θ g) k := P88.moved_moved 2 θ g k
  have h1 := aut_measure F.ne (LM_point F.atom) hg.1 hg.2
  obtain ⟨s, hs, h⟩ := F.len
  have h2 : CircleLength (LM 2 (moved 2 (autM θ g) k)) s := by
    rw [h1]; exact CircleLength.aut ((good_iff hs).1 h) _
  show (finiteVersion (LM 2 (moved 2 g (moved 2 θ k))) : Measure ℂ) = _
  rw [e, finite_LM h2, h1]

theorem Tm_eq {k : HField} (F : Good4 k) (θ : DiskAut) : Tm (moved 2 θ k) = (LM 2 k univ).toReal := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  unfold Tm
  rw [lintegral_congr_ae (g := fun _ => LM 2 k univ) ((Lg_ae F θ).mono fun g hg => ?_), lintegral_const, hP.measure_univ, mul_one]
  show (Lg (g, moved 2 θ k) : Measure ℂ) univ = _
  rw [hg, Measure.map_apply (P88.measurable_autMap _) MeasurableSet.univ, preimage_univ]

theorem Am_eq {k : HField} (F : Good4 k) (θ : DiskAut) :
    Am (moved 2 θ k) = (arcMeasure (LM 2 k) (autMap θ (-1)) (autMap θ 1) univ).toReal := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have n1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have n2 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hne : autMap θ (-1) ≠ autMap θ 1 := fun e => by
    have := congrArg (autMap (autI θ)) e
    rw [P88.autI_autMap θ n1.le, P88.autI_autMap θ n2.le] at this
    norm_num at this
  unfold Am
  rw [lintegral_congr_ae (g := fun _ => arcMeasure (LM 2 k) (autMap θ (-1)) (autMap θ 1) univ) ((Lg_ae F θ).mono fun g hg => ?_), lintegral_const,
    hP.measure_univ, mul_one]
  have key : ∀ z : ℂ, ‖z‖ = 1 → autMap (autI g) z = autMap (autI (autM θ g)) (autMap θ z) := fun z hz => by
    have h1 : ‖autMap (autI g) z‖ = 1 := P88.autMap_circle _ hz
    rw [← P88.autI_autMap (autM θ g) h1.le, P88.autM_map θ g h1.le, P88.autMap_autI g hz.le]
  show arcMeasure (Lg (g, moved 2 θ k) : Measure ℂ) (autMap (autI g) (-1)) (autMap (autI g) 1) univ = _
  unfold arcMeasure
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hg, key _ n1, key _ n2]
  exact P104.arc_mass _ (LM_circle k) (P88.autMap_circle θ n1) (P88.autMap_circle θ n2) hne

variable {d : S05.MarkedD} {g : S05.Geometry}

/-- The field of a state with the marks of the chart. -/
theorem state_rep' (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    ∃ θ : DiskAut, chg 2 hWin (fwdMapInv (Wr g) s) (Kf d) = moved 2 θ (P114.kf 2 (S05.stateAt 2 d g s)) ∧
      autMap θ (-1) = (S05.stateAt 2 d g s).source ∧ autMap θ 1 = (S05.stateAt 2 d g s).target := by
  obtain ⟨a, b, hA⟩ := P114.exists_aff hd hg s
  have ht : ‖P114.tgt d g s‖ = 1 := (P114.tgt_spec hd hg.tame hg.full0 s).1
  obtain ⟨θ, hθ⟩ := exists_affine ht hA.pos b
  refine ⟨θ, ?_, ?_⟩
  · have hc : Conf (fwdMapInv (Wr g) s) hWin hWin := by
      have h := P106.conf g s
      exact ⟨h.1, h.2.injOn, fun z hz => (h.2.mapsTo hz).1⟩
    unfold Kf P88.moved
    rw [P114.kf_state hd hg.tame hg.full0, chg_comp 2 (Mb_conf _) hc, chg_comp 2 ((P114.conf_tch hd hg.tame hg.full0 s).comp P88.conf_cayley) (P88.conf_act θ)]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) _
    show Mb (d.1.2, d.2) (fwdMapInv (Wr g) s z) = P114.tch d g s (S04.cayley (act θ z))
    rw [act_map θ hz, hθ z hz, hA.map z hz, Mb_eq hd, P106.Wr_eq hg.ok]
  -- the boundary values
  have hr : ∀ x : ℝ, autMap θ (S04.cayley x) = P114.pp (P114.tgt d g s) (a * x + b) := fun x => by
    have t0 : Tendsto (fun y : ℝ => (x : ℂ) + y * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Continuous fun y : ℝ => (x : ℂ) + y * Complex.I := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    have c1 : ContinuousAt (autMap θ) (S04.cayley x) :=
      (P88.hasDeriv_aut θ (P88.one_sub_ne θ.2.1 (le_of_eq (P91.cayley_mem x : ‖_‖ = 1)))).continuousAt
    have t1 := (c1.tendsto.comp (P114.cayley_at x)).comp t0
    have t2 : Tendsto (fun y : ℝ => P114.tgt d g s * S04.cayley (a * ((x : ℂ) + y * Complex.I) + b)) (𝓝[>] 0) (𝓝 (P114.pp (P114.tgt d g s) (a * x + b))) := by
      have c2 : ContinuousAt (fun z : ℂ => P114.tgt d g s * S04.cayley (a * z + b)) (x : ℂ) := by
        refine continuousAt_const.mul (ContinuousAt.comp (g := S04.cayley) ?_ (by fun_prop))
        have := P114.cayley_at (a * x + b)
        push_cast at this; exact this
      have := c2.tendsto.comp t0
      unfold P114.pp; push_cast; exact this
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : (0 : ℝ) < y := hy
    exact hθ _ (show 0 < ((x : ℂ) + y * Complex.I).im by simpa using hy)
  have h0 : S04.cayley ((0 : ℝ) : ℂ) = -1 := by unfold S04.cayley; norm_num
  constructor
  · have := hr 0
    rw [h0, mul_zero, zero_add] at this
    rw [this, P114.tip_eq hd hg hA]
  · show autMap θ 1 = P114.tgt d g s
    by_contra hne
    obtain ⟨y, hy⟩ := P114.pp_surj ht (P88.autMap_circle θ (norm_one : ‖(1 : ℂ)‖ = 1)) hne
    have e : a * ((y - b) / a) + b = y := by field_simp [hA.pos.ne']; ring
    have h1 := hr ((y - b) / a)
    rw [e, hy] at h1
    have h2 := congrArg (autMap (autI θ)) h1
    rw [P88.autI_autMap θ (P91.cayley_mem _ : ‖_‖ = 1).le, P88.autI_autMap θ norm_one.le] at h2
    exact P114.cayley_ne _ h2

/-- The field of the state at the time `s`, as a function of the sample and the time. -/
def Fs (p : S07.CutSample × ℝ≥0) : HField := chg 2 hWin (fwdMapInv (Wr p.1.2) p.2) (Kf p.1.1)

theorem Fs_meas : Measurable Fs := by
  have h2 := MoT.S05M6.measurable_chg_family (Ω := S05.Geometry × ℝ≥0) 2 (U := hWin) (V := hWin)
    (F := fun q => fwdMapInv (Wr q.1) q.2) (fun q => by
      have h := P106.conf q.1 q.2
      exact ⟨h.1, h.2.injOn, fun z hz => (h.2.mapsTo hz).1⟩)
    (fun z hz => P106.minv_meas measurable_fst measurable_snd measurable_const fun _ => hz)
  have h3 : Measurable fun p : S07.CutSample × ℝ≥0 => (Kf p.1.1, (p.1.2, p.2)) :=
    (Kf_meas.comp measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact Measurable.comp (g := fun q : HField × (S05.Geometry × ℝ≥0) => chg 2 hWin (fwdMapInv (Wr q.2.1) q.2.2) q.1)
    (f := fun p : S07.CutSample × ℝ≥0 => (Kf p.1.1, (p.1.2, p.2))) h2 h3

/-- **The split of a good state, read from the field.** -/
theorem Sp_state (hd : Marks d) (hg : Gen g) {s : ℝ≥0} (F : Good4 (P114.kf 2 (S05.stateAt 2 d g s))) :
    Sp (Fs ((d, g), s)) = S05.splitAt 2 d g s := by
  obtain ⟨θ, e, e1, e2⟩ := state_rep' hd hg s
  have hb := (fine_boundary4 F).1
  show (Am (chg 2 hWin (fwdMapInv (Wr g) s) (Kf d)), Tm (chg 2 hWin (fwdMapInv (Wr g) s) (Kf d)) - Am (chg 2 hWin (fwdMapInv (Wr g) s) (Kf d))) = _
  rw [e, Am_eq F, Tm_eq F, e1, e2, ← hb]; rfl

end CriticalFK.P472
