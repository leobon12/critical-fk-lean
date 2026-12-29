import CriticalFK.P127Field
import QLE.GbMain
import QLE.GiGauss
import LQGMetric.Field.ExistGFF

/-! P127: the whole-plane field on the disk plus `1/√2` times the harmonic Gaussian series is a free field on
the disk with free boundary; the half-plane field in the disk chart is another one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT QLE.Skel
open scoped ENNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 MoT.Anc MoT.S03F1 MoT.S03S2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The harmonic part. -/
def hv (x : Seq) (z : ℂ) : ℝ := (√2)⁻¹ * Yf x z

/-- The field on the product space. -/
def Fs (h : Ω → PlaneField) (p : Ω × Seq) : Fld dWin := restrictField dWin (h p.1) + regular dWin (hv p.2)

theorem measurable_reg_hv : Measurable fun x : Seq => regular dWin (hv x) :=
  QLE.Gb.measurable_regular (M := hv) (measurable_const.mul QLE.Bj.measurable_Yf)

theorem cont_hv {x : Seq} (hx : QLE.Bj.Reg x) : ContinuousOn (hv x) (points dWin) :=
  continuousOn_const.mul (QLE.Gb.continuousOn_Yf hx)

theorem reg_hv {x : Seq} (hx : QLE.Bj.Reg x) (φ : Test dWin) :
    regular dWin (hv x) φ = regular dWin (Yf x) ((√2)⁻¹ • φ : Test dWin) := by
  rw [reg_apply (loc_cont (cont_hv hx)), QLE.Gb.regular_Yf hx]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (√2)⁻¹ * Yf x z * φ z = Yf x z * ((√2)⁻¹ * φ z)
  ring

theorem measurable_rest {h : Ω → PlaneField} (mh : Measurable h) : Measurable fun ω => restrictField dWin (h ω) :=
  (Lib.N2_3R.measurable_restrictField le_top).comp mh

theorem measurable_Fs {h : Ω → PlaneField} (mh : Measurable h) : Measurable (Fs h) :=
  meas_add ((measurable_rest mh).comp measurable_fst) (measurable_reg_hv.comp measurable_snd)

theorem free_Fs {h : Ω → PlaneField} (mh : Measurable h) (hh : IsFree ⊤ kerC P h) : IsFree dWin kerD (P.prod gam) (Fs h) := by
  have := hh.prob
  have h1 := hh.restrict (V := dWin) le_top
  refine ⟨inferInstance, (measurable_Fs mh).aemeasurable, fun φ hφ => ?_⟩
  have e : ∀ p : Ω × Seq, cis (Fs h p φ) = cis (restrictField dWin (h p.1) φ) * cis (regular dWin (hv p.2) φ) := fun p => by
    change cis (restrictField dWin (h p.1) φ + regular dWin (hv p.2) φ) = _
    rw [cis_eq, cis_eq, cis_eq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : ∫ x, cis (regular dWin (hv x) φ) ∂gam = charGaussian 0 ((√2)⁻¹ ^ 2 * pair QLE.Gb.kerY φ φ) := by
    rw [← pair_smul_smul QLE.Gb.ker_kerY, ← QLE.Gb.gauss_Yf.char]
    exact integral_congr_ae (QLE.Gb.growth_ae.mono fun x hx => by simp only [reg_hv hx φ])
  simp only [e]
  rw [integral_prod_mul (fun ω => cis (restrictField dWin (h ω) φ)) fun x => cis (regular dWin (hv x) φ), h1.char φ hφ, h2]
  simp only [charGaussian_zero, ← Complex.exp_add]
  have hk : pair QLE.Gb.kerY φ φ = 2 * pair kerD φ φ - 2 * pair kerC φ φ := by
    unfold pair
    have i1 := ker_kerD.int φ φ
    have i2 := (ker_kerC dWin).int φ φ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.integral_prod_left.const_mul 2) (i2.integral_prod_left.const_mul 2)]
    refine integral_congr_ae ?_
    filter_upwards [i1.prod_right_ae, i2.prod_right_ae] with z j1 j2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (j1.const_mul 2) (j2.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [QLE.Gb.kerY_eq]; ring
  rw [hk, inv_pow, Real.sq_sqrt zero_le_two]
  congr 1; push_cast; ring

theorem conf_incl {U V : Window} (h : V ≤ U) : Conf id V U := ⟨differentiableOn_id, injOn_id _, h⟩

theorem loc_rest {U V : Window} (hVU : V ≤ U) {μ : Measure (Fld U)} (H : LocGFF U μ) : LocGFF V (μ.map (restrictField V)) := by
  have := locGFF_chg 2 (conf_incl hVU) H
  rwa [show (chg 2 V id : Fld U → Fld V) = restrictField V from funext fun h => chg_incl 2 hVU h] at this

theorem loc_rest' {h : Ω → PlaneField} (mh : Measurable h) (hh : IsFree ⊤ kerC P h) :
    LocGFF dWin (P.map fun ω => restrictField dWin (h ω)) := by
  have := loc_rest (V := dWin) le_top (loc_free .plane hh)
  rwa [Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) mh] at this

theorem map_fst' [SFinite P] {S : Type} [MeasurableSpace S] {g : Ω → S} (mg : Measurable g) :
    (P.prod gam).map (fun p => g p.1) = P.map g := by
  rw [show (fun p : Ω × Seq => g p.1) = g ∘ Prod.fst from rfl, ← Measure.map_map mg measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

theorem loc_fst {h : Ω → PlaneField} (mh : Measurable h) (hh : IsFree ⊤ kerC P h) :
    LocGFF dWin ((P.prod gam).map fun p => restrictField dWin (h p.1)) := by
  have := hh.prob
  rw [map_fst' (measurable_rest mh)]; exact loc_rest' mh hh

theorem reg_ae [SFinite P] : ∀ᵐ p ∂P.prod gam, QLE.Bj.Reg p.2 := Measure.quasiMeasurePreserving_snd.ae QLE.Gb.growth_ae

theorem loc_Fs {h : Ω → PlaneField} (mh : Measurable h) (hh : IsFree ⊤ kerC P h) : LocGFF dWin ((P.prod gam).map (Fs h)) := by
  have := hh.prob
  exact locGFF_add (u := fun p : Ω × Seq => hv p.2) ((measurable_rest mh).comp measurable_fst).aemeasurable
    (fun z => (measurable_const.mul (QLE.Bj.measurable_Yf.comp (measurable_id.prodMk measurable_const))).comp measurable_snd)
    (reg_ae.mono fun p hp => cont_hv hp) (loc_fst mh hh)

/-- A field read in a chart, without the derivative term. -/
theorem loc_comp {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {h : Ω → Fld U} [IsProbabilityMeasure P] (mh : Measurable h)
    (H : LocGFF U (P.map h)) : LocGFF V (P.map fun ω => S03F1.comp V f (h ω)) := by
  have mc : Measurable (chg 2 V f : Fld U → Fld V) := by
    rw [show (chg 2 V f : Fld U → Fld V) = fun h => S03F1.comp V f h + regular V (corr 2 f) from funext fun h => chg_eq 2 hf h]
    exact meas_add (measurable_comp hf) measurable_const
  have h1 := locGFF_chg 2 hf H
  rw [Measure.map_map mc mh] at h1
  have h2 := locGFF_add (u := fun _ : Ω => fun z => -corr 2 f z) (mc.comp mh).aemeasurable (fun _ => measurable_const)
    (Eventually.of_forall fun _ => (hf.corr_cont 2).neg) h1
  refine (congrArg (fun k => LocGFF V (P.map k)) (funext fun ω => ?_)).mp h2
  show chg 2 V f (h ω) + _ = _
  rw [chg_eq 2 hf, reg_neg (loc_cont (hf.corr_cont 2)), add_neg_cancel_right]

theorem mob_eq : CriticalFK.S04.uncayley = fun z => (Complex.I - star Complex.I * z) / (1 - z) := by
  funext z
  show Complex.I * (1 + z) / (1 - z) = _
  rw [show star Complex.I = -Complex.I from Complex.conj_I]
  congr 1; ring

theorem conf_unc : Conf CriticalFK.S04.uncayley dWin hWin := by
  rw [mob_eq]; exact conf_mob

theorem free_unc {h : Ω → HField} (hh : IsFree hWin kerH P h) :
    IsFree dWin kerD P fun ω => S03F1.comp dWin CriticalFK.S04.uncayley (h ω) := by
  rw [mob_eq]; exact free_half_disk (a := Complex.I) (by simp) hh

end CriticalFK.P127
