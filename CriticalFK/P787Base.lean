import CriticalFK.P787Chart
import MoT.S05M6

/-! P787: the disk by the absolute height, the discarded samples; everything is measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P787
open S49 P605
open P616 (dil)

/-- Paths, field, height. -/
abbrev Smp := Rad × PField × ℝ

/-- The painted zoom by `T`, measurable in everything (the zoom is stopped at `K`). -/
def seen (K : ℝ) (w : Rad) (G : PField) (h T : ℝ) : ℝ × Fld (coreWin K) :=
  (h, chg 0 (coreWin K) (dil (max K T)) G + radF K (w, h))

theorem measurable_dil (z : ℂ) : Measurable fun s : ℝ => dil s z := by
  unfold P616.dil; fun_prop

theorem measurable_seen (K : ℝ) :
    Measurable fun p : (Rad × PField) × ℝ × ℝ => seen K p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h1 : Measurable fun q : PField × ℝ => chg 0 (coreWin K) (dil (max K q.2)) q.1 :=
    S05M6.measurable_chg_family 0 (fun s => P616.conf_core (le_max_left K s))
      fun z _ => (measurable_dil z).comp (measurable_const.max measurable_id)
  exact measurable_snd.fst.prodMk (measurable_addF.comp
    ((h1.comp (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
      ((measurable_radF K).comp (measurable_fst.fst.prodMk measurable_snd.fst))))

/-- Distance of the maximum from the circle, in terms of the height. -/
def away (b : Collar → ℝ) (l : ℝ) (x : Smp) : ℝ := lastTime x.1 (x.2.2 - edge b l (collar x.2.1))

section
variable {b : Collar → ℝ} (hb : Measurable b) (K l R : ℝ)
include hb

theorem measurable_edge : Measurable fun x : Smp => edge b l (collar x.2.1) :=
  measurable_const.sub (hb.comp (measurable_collar.comp measurable_snd.fst))

theorem measurable_away : Measurable (away b l) := by
  have h : Measurable fun x : Smp => (x.1, x.2.2 - edge b l (collar x.2.1)) :=
    measurable_fst.prodMk (measurable_snd.snd.sub (measurable_edge hb l))
  have hT := measurable_lastTime.comp h
  exact hT

/-- The centred disk by height. -/
def disk (b : Collar → ℝ) (K l : ℝ) (x : Smp) : ℝ × Fld (coreWin K) :=
  if K < away b l x then seen K x.1 x.2.1 x.2.2 (away b l x) else (x.2.2, 0)

theorem measurable_disk : Measurable (disk b K l) := by
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_away hb l)) ?_
    (measurable_snd.snd.prodMk measurable_const)
  exact (measurable_seen K).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk
    (measurable_snd.snd.prodMk (measurable_away hb l)))

end

/-- From the height above the circle to the absolute height. -/
def up (b : Collar → ℝ) (l : ℝ) (p : PolarSample) : Smp := (p.1, p.2.1, edge b l (collar p.2.1) + p.2.2)

theorem measurable_up {b : Collar → ℝ} (hb : Measurable b) (l : ℝ) : Measurable (up b l) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((measurable_edge hb l).add measurable_snd.snd))

/-! ## The three integrals on one space -/

def base (m : ℝ) : Measure Smp := radLaw.prod (halfLat.prod (volume.restrict (Icc (-m) m)))

/-- The painted integrand: samples below the circle do not occur. -/
def full (b : Collar → ℝ) (K l : ℝ) (F : ℝ × Fld (coreWin K) → ℝ≥0∞) (x : Smp) : ℝ≥0∞ :=
  if edge b l (collar x.2.1) < x.2.2 then F (disk b K l x) else 0
def bad (b : Collar → ℝ) (l R : ℝ) (x : Smp) : ℝ≥0∞ :=
  if good b l R (x.1, x.2.2) (collar x.2.1) then 0 else 1
def kept (b : Collar → ℝ) (K l R : ℝ) (F : ℝ × Fld (coreWin K) → ℝ≥0∞) (x : Smp) : ℝ≥0∞ :=
  if good b l R (x.1, x.2.2) (collar x.2.1) then F (disk b K l x) else 0

section
variable {b : Collar → ℝ} (hb : Measurable b) {K : ℝ} (l R m : ℝ) {F : ℝ × Fld (coreWin K) → ℝ≥0∞}
include hb

theorem measurable_full (hF : Measurable F) : Measurable (full b K l F) :=
  Measurable.ite (measurableSet_lt (measurable_edge hb l) measurable_snd.snd)
    (hF.comp (measurable_disk hb K l)) measurable_const

theorem measurableSet_good' : MeasurableSet {x : Smp | good b l R (x.1, x.2.2) (collar x.2.1)} :=
  ((measurable_fst.prodMk measurable_snd.snd).prodMk (measurable_collar.comp measurable_snd.fst))
    (measurableSet_good b hb l R)

theorem measurable_bad : Measurable (bad b l R) :=
  Measurable.ite (measurableSet_good' hb l R) measurable_const measurable_const

theorem measurable_kept (hF : Measurable F) : Measurable (kept b K l R F) :=
  Measurable.ite (measurableSet_good' hb l R) (hF.comp (measurable_disk hb K l)) measurable_const

end

end CriticalFK.P787
