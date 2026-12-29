import CriticalFK.P719Plan
import MoT.Pf.S23_T1a
import MoT.S05M6
import MoT.S26TR11H

/-! Exact continuous-function codes for punctured closed-disk charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical ENNReal

namespace CriticalFK.P891
open S49 ST3

def chartDomain : Set ℂ := ring 0 ∪ S04.boundaryCircle

instance chartDomain_locallyCompact : LocallyCompactSpace chartDomain := by
  unfold chartDomain
  rw [P615.ring_union_circle (by norm_num : (0 : ℝ) < 1)]
  exact ((isOpen_lt continuous_const continuous_norm).isLocallyClosed.inter
    (isClosed_le continuous_norm continuous_const).isLocallyClosed).locallyCompactSpace

abbrev ChartCode := C(chartDomain, ℂ)

instance : MeasurableSpace ChartCode := borel _
instance : BorelSpace ChartCode := ⟨rfl⟩

theorem chartCode_standard : StandardBorelSpace ChartCode := by infer_instance

def chart (f : ChartCode) : ℂ → ℂ := Pf.S23_T1.ext f

theorem chart_coe (f : ChartCode) (z : chartDomain) : chart f z = f z :=
  Pf.S23_T1.ext_coe f z

theorem chart_cont (f : ChartCode) : ContinuousOn (chart f) chartDomain := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun z => (chart_coe f z).symm

theorem chart_eval (z : ℂ) : Measurable fun f : ChartCode => chart f z := by
  by_cases hz : z ∈ chartDomain
  · simpa only [chart, Pf.S23_T1.ext, dite_eq_left hz] using
      (continuous_eval_const (⟨z, hz⟩ : chartDomain)).measurable
  · simpa only [chart, Pf.S23_T1.ext, dite_eq_right hz] using
      (measurable_const : Measurable fun _ : ChartCode => (0 : ℂ))

/-- Regular chart codes mapping into the punctured unit disk. -/
def chartGood : Set ChartCode := {f |
  DifferentiableOn ℂ (chart f) (ring 0) ∧ Function.Injective f ∧
    MapsTo (chart f) (ring 0) (ring 0)}

def imageMatch (L : Loop) (f : ChartCode) : Prop :=
  chart f '' ring 0 = inside L ∧
    chart f '' S04.boundaryCircle = flat L.trace

theorem chart_conf {f : ChartCode} (hf : f ∈ chartGood) :
    Conf (chart f) pWin pWin := by
  constructor <;> rw [P615.points_ringWin]
  · exact hf.1
  · exact ((Pf.S23_T1.injOn_ext_iff f).2 hf.2.1).mono subset_union_left
  · exact hf.2.2

theorem chart_ringChart {f : ChartCode} (hf : f ∈ chartGood)
    {L : Loop} (hL : imageMatch L f) :
    RingChart 0 (inside L) (flat L.trace) (chart f 1) (chart f) :=
  ⟨by norm_num, hf.1, chart_cont f,
    (Pf.S23_T1.injOn_ext_iff f).2 hf.2.1, hL.1, hL.2, rfl⟩

/-- This guarded predicate agrees with the desired presentation on eligible loops.
The guard makes every code a genuine conformal map into the field window. -/
def codedPresentation (G : Set HField) (h : PField) (L : Loop) : Prop :=
  ∃ (f : ChartCode) (k : HField) (w : ℂ), f ∈ chartGood ∧
    imageMatch L f ∧ k ∈ G ∧ w ∈ H ∧
      chg 2 pWin (chart f) h = chg 2 pWin (rootH w) k

theorem codedPresentation_imp {G : Set HField} {h : PField} {L : Loop}
    (hp : codedPresentation G h L) : P719.Presentation G h L := by
  obtain ⟨f, k, w, hf, hL, hk, hw, he⟩ := hp
  exact ⟨k, w, chart f 1, chart f, hk, hw, chart_ringChart hf hL, he⟩

theorem codedPresentation_iff {G : Set HField} {h : PField} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) :
    codedPresentation G h L ↔ P719.Presentation G h L := by
  refine ⟨codedPresentation_imp, ?_⟩
  rintro ⟨k, w, p, b, hk, hw, hb, he⟩
  let f : ChartCode := Pf.S23_T1.res b hb.cont
  have heq : EqOn (chart f) b chartDomain := Pf.S23_T1.eqOn_ext_res hb.cont
  have hr : EqOn (chart f) b (ring 0) := heq.mono subset_union_left
  have hf : f ∈ chartGood := by
    refine ⟨hb.hol.congr hr, ?_, ?_⟩
    · intro z z' hz
      exact Subtype.ext (hb.inj z.property z'.property hz)
    · intro z hz
      rw [hr hz]
      simpa only [P615.points_ringWin] using
        P626.disk_inside_subset hs hsub (hb.image ▸ mem_image_of_mem b hz)
  refine ⟨f, k, w, hf, ⟨?_, ?_⟩, hk, hw, ?_⟩
  · exact (image_congr hr).trans hb.image
  · exact (image_congr (heq.mono subset_union_right)).trans hb.edge
  · exact (S03S2.chg_congr' 2 (by simpa only [P615.points_ringWin] using hr) h).trans he

end CriticalFK.P891

#print axioms CriticalFK.P891.codedPresentation_iff
