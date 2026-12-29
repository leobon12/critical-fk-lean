import CriticalFK.P106Prime

/-! P463: a measurable family of simply connected regions of the disk: the selected chart, its boundary
values, its inverse and the disk pulled back along it depend measurably on the parameter. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P463
open CriticalFK.S05
open MoT.S05M2 (rmap rinv Disky cpt)

variable {Y : Type} [MeasurableSpace Y]

/-- A measurable family of regions with good charts. -/
structure Rgn (U : Y → Set ℂ) : Prop where
  op : ∀ y, IsOpen (U y)
  conn : ∀ y, IsConnected (U y)
  meas : Measurable fun y => win (U y)
  cht : ∀ y, P112.Cht (U y) (componentChart (U y))
  simply : ∀ y, IsSimplyConnected (U y)
  sub : ∀ y, U y ⊆ IGBlueprint.D

namespace Rgn
variable {U : Y → Set ℂ} (h : Rgn U)
include h

omit h in
/-- the base point of the chart -/
def _root_.CriticalFK.P463.bp (U : Y → Set ℂ) (y : Y) : ℂ := rationalPoint (firstProbe (U y))

theorem pts (y : Y) : points (win (U y)) = U y := (h.op y).interior_eq

theorem comp {Z : Type} [MeasurableSpace Z] {f : Z → Y} (hf : Measurable f) : Rgn fun z => U (f z) :=
  ⟨fun _ => h.op _, fun _ => h.conn _, h.meas.comp hf, fun _ => h.cht _, fun _ => h.simply _, fun _ => h.sub _⟩

theorem bp_mem (y : Y) : bp U y ∈ U y := by
  have hx := P112.exists_probe (h.op y) (h.conn y).nonempty
  unfold bp firstProbe
  rw [dite_eq_left hx]
  exact Nat.find_spec hx

theorem mem_meas {Z : Y → ℂ} (hZ : Measurable Z) : MeasurableSet {y | Z y ∈ U y} := by
  have h1 : Measurable fun y => (win (U y), Z y) := h.meas.prodMk hZ
  have := h1 MoT.S05M2.meas_mem
  convert this using 1
  ext y
  show _ ↔ Z y ∈ points (win (U y))
  rw [h.pts]; rfl

theorem probe_meas : Measurable fun y => firstProbe (U y) := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun y => firstProbe (U y)) ⁻¹' {n} = {y | rationalPoint n ∈ U y} ∩ ⋂ m, ⋂ _ : m < n, {y | rationalPoint m ∈ U y}ᶜ := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl
      have := h.bp_mem y
      exact ⟨this, (P106.probe_iff this).1 rfl⟩
    · rintro ⟨h1, h2⟩
      exact ((P106.probe_iff h1).2 h2).symm
  rw [e]
  exact (h.mem_meas measurable_const).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (h.mem_meas measurable_const).compl)

theorem bp_meas : Measurable (bp U) := (measurable_from_nat (f := rationalPoint)).comp h.probe_meas

theorem cpt_eq (y : Y) : points (cpt (win (U y)) (bp U y)) = U y := by
  show connectedComponentIn (points (win (U y))) (bp U y) = _
  rw [h.pts]
  exact (h.conn y).isPreconnected.connectedComponentIn (h.bp_mem y)

theorem disky (y : Y) : Disky (win (U y)) (bp U y) := by
  refine ⟨by rw [h.pts]; exact h.bp_mem y, by rw [h.cpt_eq]; exact h.simply y, ?_⟩
  rw [h.cpt_eq]; intro e
  have := h.sub y (e ▸ mem_univ (1 : ℂ))
  simp [IGBlueprint.D] at this

/-- The selected chart is the normalized Riemann map. -/
theorem chart_eq (y : Y) : EqOn (componentChart (U y)) (rmap (win (U y)) (bp U y)) (Metric.ball 0 1) := by
  have hC := h.cht y
  refine MoT.S05M2.rmap_unique (h.disky y) ⟨⟨hC.diff, ?_⟩, ?_⟩
  · rw [h.cpt_eq]; exact hC.bij
  · have hx : ∃ f : ℂ → ℂ, IsComponentChart (U y) f ∧ f 0 = rationalPoint (firstProbe (U y)) ∧
        (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := by
      by_contra hn
      have h0 : componentChart (U y) = fun _ => 0 := dite_eq_right hn
      have hi := hC.bij.injOn
      rw [h0] at hi
      have := hi (Metric.mem_ball_self one_pos) (show (1 / 2 : ℂ) ∈ Metric.ball 0 1 by
        rw [mem_ball_zero_iff]; norm_num) rfl
      norm_num at this
    have e1 : componentChart (U y) = radialExtension hx.choose := dite_eq_left hx
    obtain ⟨-, h2, h3, h4⟩ := hx.choose_spec
    have hE := P112.radial_ball hx.choose
    rw [e1]
    constructor
    · rw [hE (Metric.mem_ball_self one_pos), h2]; rfl
    · have : radialExtension hx.choose =ᶠ[𝓝 0] hx.choose := hE.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos)
      rw [this.deriv_eq]
      exact Complex.pos_iff.2 ⟨h4, h3.symm⟩

theorem rmap_meas {Z : Y → ℂ} (hZ : Measurable Z) : Measurable fun y => rmap (win (U y)) (bp U y) (Z y) :=
  MoT.S05M2.measurable_rmap.comp (f := fun y => (win (U y), bp U y, Z y)) (h.meas.prodMk (h.bp_meas.prodMk hZ))

omit h in
/-- the chart on the closed disk, by radial limits -/
def _root_.CriticalFK.P463.CB (U : Y → Set ℂ) (y : Y) (z : ℂ) : ℂ := limUnder atTop fun k : ℕ =>
  rmap (win (U y)) (bp U y) (((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z)

theorem CB_meas {Z : Y → ℂ} (hZ : Measurable Z) : Measurable fun y => CB U y (Z y) :=
  measurable_limUnder fun _ => h.rmap_meas (measurable_const.mul hZ)

theorem CB_eq (y : Y) {z : ℂ} (hz : ‖z‖ ≤ 1) : componentChart (U y) z = CB U y z := by
  have hC := (h.cht y).cont
  have ht : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_sub 1
  have h1 : ∀ k : ℕ, ‖((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z‖ < 1 := fun k => by
    have a : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have b : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc _ ≤ (1 - 1 / ((k : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hz (by linarith)
      _ < 1 := by linarith
  have h2 : Tendsto (fun k : ℕ => ((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z) atTop (𝓝[Metric.closedBall 0 1] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := ((Complex.continuous_ofReal.tendsto 1).comp ht).mul_const z
      simpa using this
    · exact mem_closedBall_zero_iff.2 (h1 k).le
  have h3 := (hC z (mem_closedBall_zero_iff.2 hz)).tendsto.comp h2
  exact (h3.congr fun k => h.chart_eq y (mem_ball_zero_iff.2 (h1 k))).limUnder_eq.symm

/-- The chart at a point of the closed disk. -/
theorem chart_meas {Z : Y → ℂ} (hZ : Measurable Z) (h1 : ∀ y, ‖Z y‖ ≤ 1) : Measurable fun y => componentChart (U y) (Z y) := by
  have e : (fun y => componentChart (U y) (Z y)) = fun y => CB U y (Z y) := funext fun y => h.CB_eq y (h1 y)
  rw [e]; exact h.CB_meas hZ

omit h in
/-- the chart in strip coordinates -/
def _root_.CriticalFK.P463.strip (U : Y → Set ℂ) (y : Y) : ℂ → ℂ :=
  (Complex.log ∘ S04.uncayley) ∘ rmap (win (U y)) (bp U y) ∘ S04.compactify

theorem strip_conf (y : Y) : Conf (rmap (win (U y)) (bp U y) ∘ S04.compactify) quantumStrip dWin ∧
    Conf (strip U y) quantumStrip quantumStrip := by
  have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
  have c1 : Conf (rmap (win (U y)) (bp U y)) dWin dWin := by
    obtain ⟨⟨h1, h2⟩, -⟩ := MoT.S05M2.rmap_isNorm (h.disky y)
    refine ⟨?_, ?_, ?_⟩
    · rw [hb]; exact h1
    · rw [hb]; exact h2.injOn
    · rw [hb]; exact fun z hz => h.sub y (by have k := h2.mapsTo hz; rwa [h.cpt_eq] at k)
  have c2 := c1.comp P107.conf_compactify
  exact ⟨c2, P107.conf_expand.comp c2⟩

theorem strip_meas (z : ℂ) : Measurable fun y => strip U y z :=
  Complex.measurable_log.comp (P106.uncayley_meas.comp (h.rmap_meas (measurable_const (a := S04.compactify z))))

theorem disk_eq (γ : ℝ) (d : S04.DiskState) (y : Y) :
    pulledDisk γ d (componentChart (U y)) = S04.diskState γ (chg γ quantumStrip (strip U y) d.1) := by
  have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
  have k1 := chg_comp γ P107.conf_expand (h.strip_conf y).1 d.1
  have k2 : chg γ quantumStrip (componentChart (U y) ∘ S04.compactify) (unitField γ d) =
      chg γ quantumStrip (rmap (win (U y)) (bp U y) ∘ S04.compactify) (unitField γ d) :=
    S03S2.chg_congr' γ (fun u hu => h.chart_eq y (hb ▸ P107.conf_compactify.maps hu)) _
  unfold pulledDisk
  rw [k2]
  exact congrArg _ k1

omit h in
theorem _root_.CriticalFK.P463.fam_meas (γ : ℝ) {V W : Window} {F : Y → ℂ → ℂ} (hc : ∀ y, Conf (F y) V W)
    (hF : ∀ z, Measurable fun y => F y z) {k : Y → Fld W} (hk : Measurable k) :
    Measurable fun y => chg γ V (F y) (k y) := by
  have h3 := MoT.S05M6.measurable_chg_family γ hc fun z _ => hF z
  exact h3.comp (hk.prodMk measurable_id)

/-- The disk pulled back along the chart. -/
theorem disk_meas (γ : ℝ) {d : Y → S04.DiskState} (hd : Measurable fun y => (d y).1) :
    Measurable fun y => pulledDisk γ (d y) (componentChart (U y)) := by
  have e : (fun y => pulledDisk γ (d y) (componentChart (U y))) =
      fun y => S04.diskState γ (chg γ quantumStrip (strip U y) (d y).1) := funext fun y => h.disk_eq γ (d y) y
  rw [e]
  have h3 := fam_meas γ (fun y => (h.strip_conf y).2) h.strip_meas hd
  exact (P101.measurable_diskState γ).comp h3

theorem circle_cont (y : Y) : ContinuousOn (fun a => CB U y (S04.circleFrom 1 a)) (Icc 0 1) := by
  have k := (h.cht y).cont.comp (P106.circleFrom_cont.continuousOn (s := Icc 0 1))
    fun a _ => mem_closedBall_zero_iff.2 (by rw [show ‖S04.circleFrom 1 a‖ = 1 by unfold S04.circleFrom; rw [one_mul, Complex.norm_exp_ofReal_mul_I]])
  exact k.congr fun a _ => (h.CB_eq y (by unfold S04.circleFrom; rw [one_mul, Complex.norm_exp_ofReal_mul_I])).symm

/-- The first preimage on the circle. -/
theorem prime_meas {v : Y → ℂ} (hv : Measurable v) : Measurable fun y => primePreimage (componentChart (U y)) (v y) := by
  have k := P106.circleFrom_cont.measurable.comp (P106.first_meas (f := fun y a => CB U y (S04.circleFrom 1 a))
    h.circle_cont (fun _ _ => h.CB_meas measurable_const) hv)
  convert k using 1
  funext y
  unfold primePreimage P106.first
  simp only [Function.comp_apply]
  congr 2
  ext a
  refine and_congr_right fun _ => ?_
  rw [h.CB_eq y (by unfold S04.circleFrom; rw [one_mul, Complex.norm_exp_ofReal_mul_I])]

/-- Exactly one preimage on the circle. -/
theorem one_meas {v : Y → ℂ} (hv : Measurable v) :
    MeasurableSet {y | ∃! q, q ∈ S04.boundaryCircle ∧ componentChart (U y) q = v y} := by
  have k := P106.unique_meas (C := fun y => CB U y) h.circle_cont (fun _ _ => h.CB_meas measurable_const) hv
  convert k using 1
  ext y
  refine existsUnique_congr fun q => and_congr_right fun hq => ?_
  rw [h.CB_eq y (le_of_eq hq)]

/-- The inverse of the chart at a point of the region. -/
theorem inv_meas {Z : Y → ℂ} (hZ : Measurable Z) (h1 : ∀ y, Z y ∈ U y) :
    Measurable fun y => inverseChart (componentChart (U y)) (Z y) := by
  have e : (fun y => inverseChart (componentChart (U y)) (Z y)) = fun y => rinv (win (U y)) (bp U y) (Z y) := by
    funext y
    have hF : IsComponentChart (U y) (componentChart (U y)) := ⟨(h.cht y).diff, (h.cht y).bij⟩
    obtain ⟨k1, k2⟩ := P112.inv_spec hF (h1 y)
    obtain ⟨i1, i2, i3⟩ := MoT.S05M2.rinv_spec (h.disky y)
    have k3 := i2 _ k1
    rw [← h.chart_eq y k1] at k3
    rw [← k3, k2]
  rw [e]
  exact MoT.S05M2.measurable_rinv.comp (f := fun y => (win (U y), bp U y, Z y)) (h.meas.prodMk (h.bp_meas.prodMk hZ))

end Rgn
end CriticalFK.P463
