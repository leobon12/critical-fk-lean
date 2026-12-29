import CriticalFK.P106Region
import CriticalFK.P107Geo
import CriticalFK.P101DiskLaw
import MoT.S05M6

/-! P106: the chart of a cut and the disk pulled back along it. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)

theorem Gen.fair {g : Geometry} (h : Gen g) : P107.Fair g := ⟨h.tame, h.full0⟩

/-- The window whose component is the cut region. -/
def WW (q : ℂ) (g : Geometry) : Window := win (CW g (ct q g))
theorem WW_meas (q : ℂ) : Measurable (WW q) := CW_meas measurable_id (ct_meas q)

theorem comp_cut {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) :
    P112.Cut (parentTrace d0 g) (ct (rationalPoint n) g) (bornRegion d0 g (rationalPoint n))
      (targetComponent d0 g (ct (rationalPoint n) g)) := by
  have h := (Vd_iff hg n).1 hv
  have := P112.birth_cut (P107.marks 0) hg.tame hg.full0 h.1 h.2.2.1 h.2.2.2.2
  unfold ct
  rw [← BT_eq hg h.1]
  exact this

theorem cut_chart {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) :
    P112.Cht (bornRegion d0 g (rationalPoint n)) (componentChart (bornRegion d0 g (rationalPoint n))) := by
  have cut := comp_cut hg hv
  refine P112.comp_chart (P103.pathTo d0 hg.tame (ct (rationalPoint n) g)) ?_
    (by rw [P103.range_pathTo]; exact cut.hU)
  show ‖parentTrace d0 g (0 * _)‖ = 1
  rw [zero_mul]; exact P112.trace_zero (P107.marks 0) hg.tame hg.full0

theorem cut_simply {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) :
    IsSimplyConnected (bornRegion d0 g (rationalPoint n)) := by
  have cut := comp_cut hg hv
  refine P112.simply (P103.pathTo d0 hg.tame (ct (rationalPoint n) g)) ?_
    (by rw [P103.range_pathTo]; exact cut.hU)
  show ‖parentTrace d0 g (0 * _)‖ = 1
  rw [zero_mul]; exact P112.trace_zero (P107.marks 0) hg.tame hg.full0

theorem cut_sub (g : Geometry) (q : ℂ) : bornRegion d0 g q ⊆ IGBlueprint.D :=
  (connectedComponentIn_subset _ _).trans sdiff_subset

theorem cut_disky {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) :
    MoT.S05M2.Disky (WW (rationalPoint n) g) (rationalPoint n) := by
  have e : points (MoT.S05M2.cpt (WW (rationalPoint n) g) (rationalPoint n)) =
    bornRegion d0 g (rationalPoint n) := BW_eq hg hv.1
  refine ⟨connectedComponentIn_subset _ _ (show _ ∈ points (BW _ g) from hv.2.2.1), ?_, ?_⟩
  · rw [e]; exact cut_simply hg hv
  · rw [e]; intro h
    have := cut_sub g (rationalPoint n) (h ▸ mem_univ (1 : ℂ))
    simp [IGBlueprint.D] at this

/-- The selected chart is the normalized Riemann map. -/
theorem chart_eq {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) :
    EqOn (componentChart (bornRegion d0 g (rationalPoint n)))
      (MoT.S05M2.rmap (WW (rationalPoint n) g) (rationalPoint n)) (Metric.ball 0 1) := by
  set U := bornRegion d0 g (rationalPoint n) with hU
  have e : points (MoT.S05M2.cpt (WW (rationalPoint n) g) (rationalPoint n)) = U := BW_eq hg hv.1
  have hC := cut_chart hg hv
  have hp : rationalPoint (firstProbe U) = rationalPoint n := by
    rw [← ((Vd_iff hg n).1 hv).2.2.2.1]
  refine MoT.S05M2.rmap_unique (cut_disky hg hv) ⟨⟨hC.diff, ?_⟩, ?_⟩
  · rw [e]; exact hC.bij
  · have hx : ∃ f : ℂ → ℂ, IsComponentChart U f ∧ f 0 = rationalPoint (firstProbe U) ∧
        (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := by
      by_contra hn
      have h0 : componentChart U = fun _ => 0 := dite_eq_right hn
      have hi := hC.bij.injOn
      rw [h0] at hi
      have := hi (Metric.mem_ball_self one_pos) (show (1 / 2 : ℂ) ∈ Metric.ball 0 1 by
        rw [mem_ball_zero_iff]; norm_num) rfl
      norm_num at this
    have e1 : componentChart U = radialExtension hx.choose := dite_eq_left hx
    obtain ⟨-, h2, h3, h4⟩ := hx.choose_spec
    have hE := P112.radial_ball hx.choose
    rw [e1]
    constructor
    · rw [hE (Metric.mem_ball_self one_pos), h2, hp]
    · have : radialExtension hx.choose =ᶠ[𝓝 0] hx.choose :=
        hE.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos)
      rw [this.deriv_eq]
      exact Complex.pos_iff.2 ⟨h4, h3.symm⟩

/-- Good probes. -/
def Gd (n : ℕ) (g : Geometry) : Prop :=
  Vd n g ∧ MoT.S05M2.Disky (WW (rationalPoint n) g) (rationalPoint n)
theorem Gd_meas (n : ℕ) : MeasurableSet {g | Gd n g} :=
  (Vd_meas n).inter (((WW_meas _).prodMk measurable_const) MoT.S05M2.measurableSet_disky)
theorem Gd_iff {g : Geometry} (hg : Gen g) (n : ℕ) : Gd n g ↔ Vd n g :=
  ⟨fun h => h.1, fun h => ⟨h, cut_disky hg h⟩⟩

/-- The chart of the cut in strip coordinates; the identity if the probe gives no cut. -/
def fc (n : ℕ) (g : Geometry) (u : ℂ) : ℂ :=
  if Gd n g then Complex.log (S04.uncayley (MoT.S05M2.rmap (WW (rationalPoint n) g) (rationalPoint n)
    (S04.compactify u))) else u

theorem fc_conf (n : ℕ) (g : Geometry) : Conf (fc n g) quantumStrip quantumStrip := by
  by_cases h : Gd n g
  · have e : fc n g = (Complex.log ∘ S04.uncayley) ∘
        (MoT.S05M2.rmap (WW (rationalPoint n) g) (rationalPoint n)) ∘ S04.compactify := by
      ext u; unfold fc; rw [ite_eq_left h]; rfl
    rw [e]
    obtain ⟨⟨h1, h2⟩, -⟩ := MoT.S05M2.rmap_isNorm h.2
    have hs : points (MoT.S05M2.cpt (WW (rationalPoint n) g) (rationalPoint n)) ⊆ points dWin := by
      refine (connectedComponentIn_subset _ _).trans ?_
      exact interior_mono sdiff_subset
    have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
    refine P107.conf_expand.comp (Conf.comp ⟨?_, ?_, ?_⟩ P107.conf_compactify)
    · rw [hb]; exact h1
    · rw [hb]; exact h2.injOn
    · rw [hb]; exact fun z hz => hb ▸ hs (h2.mapsTo hz)
  · have e : fc n g = id := by ext u; unfold fc; rw [ite_eq_right h]; rfl
    rw [e]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩

theorem uncayley_meas : Measurable S04.uncayley := by unfold S04.uncayley; fun_prop

theorem fc_meas (n : ℕ) (u : ℂ) : Measurable fun g => fc n g u := by
  refine Measurable.ite (Gd_meas n) ?_ measurable_const
  refine Complex.measurable_log.comp (uncayley_meas.comp ?_)
  have h : Measurable fun g : Geometry => (WW (rationalPoint n) g, rationalPoint n, S04.compactify u) :=
    (WW_meas _).prodMk measurable_const
  exact MoT.S05M2.measurable_rmap.comp h

/-- The disk of a cut. -/
def FD (γ : ℝ) (n : ℕ) (p : S04.StripField × Geometry) : S04.DiskState :=
  S04.diskState γ (chg γ quantumStrip (fc n p.2) p.1)

theorem cutField_meas (γ : ℝ) (n : ℕ) : Measurable fun p : S04.StripField × Geometry =>
    chg γ quantumStrip (fc n p.2) p.1 :=
  MoT.S05M6.measurable_chg_family γ (U := quantumStrip) (V := quantumStrip) (F := fc n) (fc_conf n)
    fun z _ => fc_meas n z

theorem FD_meas (γ : ℝ) (n : ℕ) : Measurable (FD γ n) :=
  (P101.measurable_diskState γ).comp (cutField_meas γ n)

theorem FD_eq (γ : ℝ) {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) (h : S04.StripField) :
    pulledDisk γ (h, 0, 0) (componentChart (bornRegion d0 g (rationalPoint n))) = FD γ n (h, g) := by
  have hC := cut_chart hg hv
  have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
  have c1 : Conf (componentChart (bornRegion d0 g (rationalPoint n))) dWin dWin := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb]; exact hC.diff
    · rw [hb]; exact hC.bij.injOn
    · rw [hb]; exact fun z hz => cut_sub g _ (hC.bij.mapsTo hz)
  have c2 := c1.comp P107.conf_compactify
  unfold pulledDisk FD
  congr 1
  have e : unitField γ (h, 0, 0) = chg γ dWin (Complex.log ∘ S04.uncayley) h := rfl
  rw [e, chg_comp γ P107.conf_expand c2]
  refine S03S2.chg_congr' γ (fun u hu => ?_) h
  have hu' : S04.compactify u ∈ Metric.ball (0 : ℂ) 1 := hb ▸ P107.conf_compactify.maps hu
  unfold fc
  rw [ite_eq_left ((Gd_iff hg n).2 hv), ← chart_eq hg hv hu']
  rfl

/-- The perimeter of a cut. -/
def FL (γ : ℝ) (n : ℕ) (p : S04.StripField × Geometry) : ℝ :=
  (((FD γ n p).2.2 : Measure ℂ) univ).toReal
theorem FL_meas (γ : ℝ) (n : ℕ) : Measurable (FL γ n) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtype_coe.comp (FD_meas γ n).snd.snd)).ennreal_toReal

end CriticalFK.P106
