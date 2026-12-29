import CriticalFK.P610Marked
import CriticalFK.P610Normalize
import CriticalFK.P467Ker

/-! P610: integration of the mark and the conditional disk mean. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

def areaMean (g : S49.MDuo → ℝ≥0∞) (x : Duo) : ℝ≥0∞ := ∫⁻ z, g (x, z) ∂area 2 x.1

theorem measurable_areaMean {g : S49.MDuo → ℝ≥0∞} (hg : Measurable g) : Measurable (areaMean g) :=
  Measurable.lintegral_kernel_prod_right' (κ := areaKernel) hg

theorem measurable_gauge : Measurable (S49.gauge : HField → ℝ≥0∞) :=
  (measurable_const.add ((Measure.measurable_coe MeasurableSet.univ).comp measurable_area)).inv

def kernelVersion (v : ℝ) (q : ℝ × ℝ) (f : Duo → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ ψ, f (P281.markedVer 2 d, ψ) ∂(heights v v).law ∂S05.J 2 (q.2, q.1)

theorem measurable_kernelVersion (v : ℝ) {f : Duo → ℝ≥0∞} (mf : Measurable f) :
    Measurable (fun q => kernelVersion v q f) :=
  P281.measurable_J (mf.lintegral_prod_right'.comp (P281.measurable_markedVer 2))

theorem kernelVersion_eq (v : ℝ) {q : ℝ × ℝ} (hq : q ∈ quadrant) (f : Duo → ℝ≥0∞) :
    kernelVersion v q f = cellKernel v q f := by
  unfold kernelVersion cellKernel
  rw [const_law]
  apply lintegral_congr_ae
  filter_upwards [P281.J_marks P149.local_chaos hq] with d hd
  rw [P281.marked_ver hd]

def meanVersion (g : S49.MDuo → ℝ≥0∞) (q : ℝ × ℝ) : ℝ≥0∞ := kernelVersion 0 q (areaMean g)

theorem measurable_meanVersion {g : S49.MDuo → ℝ≥0∞} (hg : Measurable g) :
    Measurable (meanVersion g) := measurable_kernelVersion 0 (measurable_areaMean hg)

theorem meanVersion_eq {q : ℝ × ℝ} (hq : q ∈ quadrant) (g : S49.MDuo → ℝ≥0∞) :
    meanVersion g q = S49.cellMean q g := kernelVersion_eq 0 hq _

def refreshVersion (g : S49.MDuo → ℝ≥0∞) (p : S49.MDuo) : ℝ≥0∞ :=
  S49.gauge p.1.1 / meanVersion (fun p' => S49.gauge p'.1.1) (sideLens 2 p.1.1) *
    meanVersion g (sideLens 2 p.1.1)

theorem measurable_refreshVersion {g : S49.MDuo → ℝ≥0∞} (hg : Measurable g) : Measurable (refreshVersion g) :=
  ((measurable_gauge.comp measurable_fst.fst).div
    ((measurable_meanVersion (measurable_gauge.comp measurable_fst.fst)).comp
      (measurable_sl.comp measurable_fst.fst))).mul
    ((measurable_meanVersion hg).comp (measurable_sl.comp measurable_fst.fst))

theorem refreshVersion_eq {p : S49.MDuo} (hp : sideLens 2 p.1.1 ∈ quadrant) (g : S49.MDuo → ℝ≥0∞) :
    refreshVersion g p = S49.refreshCell g p := by
  simp only [refreshVersion, S49.refreshCell, meanVersion_eq hp]

def GA : Set HField := (P291.exists_fine 2).choose

theorem meas_GA : MeasurableSet GA := (P291.exists_fine 2).choose_spec.1
theorem good_GA {h : HField} (hh : h ∈ GA) : P47.CriticalGood h :=
  ((P291.exists_fine 2).choose_spec.2.1 h hh).ag
theorem ae_GA : ∀ᵐ h ∂D2, h ∈ GA := (P291.exists_fine 2).choose_spec.2.2.1
theorem dl_GA {a : ℝ} (ha : 0 < a) {h : HField} : dl a h ∈ GA ↔ h ∈ GA :=
  (P291.exists_fine 2).choose_spec.2.2.2.1 a ha h

theorem area_dil {h : HField} (hh : P47.CriticalGood h) {a : ℝ} (ha : 0 < a) :
    (area 2 (dl a h)).map (mulChart a) = area 2 h := by
  simp only [P291.area_two]
  exact P468.critical_area_map hh (S13P2.confOnto_mul ha)

theorem mass_dil {h : HField} (hh : P47.CriticalGood h) {a : ℝ} (ha : 0 < a) :
    area 2 (dl a h) univ = area 2 h univ := by
  have hm : Measurable (mulChart (a : ℂ)) := by unfold mulChart; fun_prop
  have e := congrArg (fun μ : Measure ℂ => μ univ) (area_dil hh ha)
  simpa only [Measure.map_apply hm MeasurableSet.univ, preimage_univ] using e

def GF : Set HField := GA ∩ {h | 0 < area 2 h univ ∧ area 2 h univ < ⊤}

theorem meas_GF : MeasurableSet GF := by
  have m := (Measure.measurable_coe MeasurableSet.univ).comp measurable_area
  exact meas_GA.inter ((measurableSet_lt measurable_const m).inter (measurableSet_lt m measurable_const))

theorem ae_GF : ∀ᵐ h ∂D2, h ∈ GF := ae_GA.and P291.area_fin

theorem dl_GF {a : ℝ} (ha : 0 < a) {h : HField} : dl a h ∈ GF ↔ h ∈ GF := by
  constructor
  · rintro ⟨hg, hm⟩
    have h0 := (dl_GA ha).1 hg
    exact ⟨h0, by simpa only [mem_setOf_eq, mass_dil (good_GA h0) ha] using hm⟩
  · rintro ⟨hg, hm⟩
    exact ⟨(dl_GA ha).2 hg, by simpa only [mem_setOf_eq, mass_dil (good_GA hg) ha] using hm⟩

theorem areaMean_dil {g : S49.MDuo → ℝ≥0∞} (hg : Measurable g)
    (hi : ∀ x u (a : ℝ), 0 < a → g (S49.dilDuo a x, u / a) = g (x, u))
    {x : Duo} (hx : P47.CriticalGood x.1) {a : ℝ} (ha : 0 < a) :
    areaMean g (dd a x) = areaMean g x := by
  have hm : Measurable (mulChart (a : ℂ)) := by unfold mulChart; fun_prop
  have hgz : Measurable (fun z => g (x, z)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [areaMean, areaMean, ← area_dil hx ha, lintegral_map hgz hm]
  apply lintegral_congr
  intro z
  have e := hi x ((a : ℂ) * z) a ha
  simpa only [S49.dilDuo, dd, dl, dp, mulChart, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ha.ne')] using e

def safeMean (g : S49.MDuo → ℝ≥0∞) (x : Duo) : ℝ≥0∞ :=
  (Prod.fst ⁻¹' GF).indicator (areaMean g) x

theorem measurable_safeMean {g : S49.MDuo → ℝ≥0∞} (hg : Measurable g) : Measurable (safeMean g) :=
  (measurable_areaMean hg).indicator (measurable_fst meas_GF)

theorem invariant_safeMean {g : S49.MDuo → ℝ≥0∞} (hg : Measurable g)
    (hi : ∀ x u (a : ℝ), 0 < a → g (S49.dilDuo a x, u / a) = g (x, u)) :
    DuoInvariant (safeMean g) := by
  intro x a ha
  change safeMean g (dd a x) = safeMean g x
  by_cases hx : x.1 ∈ GF
  · have h1 : dd a x ∈ Prod.fst ⁻¹' GF := (dl_GF ha).2 hx
    have h2 : x ∈ Prod.fst ⁻¹' GF := hx
    rw [safeMean, safeMean, indicator_of_mem h1, indicator_of_mem h2]
    exact areaMean_dil hg hi (good_GA hx.1) ha
  · have h1 : dd a x ∉ Prod.fst ⁻¹' GF := fun h => hx ((dl_GF ha).1 h)
    have h2 : x ∉ Prod.fst ⁻¹' GF := hx
    rw [safeMean, safeMean, indicator_of_notMem h1, indicator_of_notMem h2]

def zeroLevel (v : ℝ) (x : Duo) : Duo := (x.1, aff true (-v) x.2)
theorem measurable_zeroLevel (v : ℝ) : Measurable (zeroLevel v) :=
  measurable_fst.prodMk ((measurable_aff true (-v)).comp measurable_snd)

theorem zeroLevel_law (v : ℝ) : (heights v v).law.map (aff true (-v)) = (heights 0 0).law :=
  aff_law true (-v) v v 0 0 (by simp) (by simp)

theorem kernel_zeroLevel (v : ℝ) (q : ℝ × ℝ) {f : Duo → ℝ≥0∞} (mf : Measurable f) :
    cellKernel v q (fun y => f (zeroLevel v y)) = cellKernel 0 q f := by
  unfold cellKernel
  simp only [← const_law]
  apply lintegral_congr
  intro d
  rw [← zeroLevel_law v]
  exact (lintegral_map (show Measurable (fun ψ => f (markedField 2 d, ψ)) from
    mf.comp (measurable_const.prodMk measurable_id)) (measurable_aff true (-v))).symm

end CriticalFK.P610

#print axioms CriticalFK.P610.kernel_zeroLevel
