import CriticalFK.P1097Interfaces
import CriticalFK.P1134Cut
import CriticalFK.P206PointRead
import IGBlueprint.Lib.N21_2KernelMean

/-! P1134: two measurable random distributions which agree on each fixed test
inside a random open set agree there on all tests at once; and a jointly
measurable point reading of a harmonic distribution. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1134
open P201 (fu)
open Lib.N21_2 (exists_comb_tendsto_all)
open LQGMetric (comb CoordJ)
open Lib.N25_5BankProbe (meanTest tsupport_meanTest integral_meanTest)

/-- A compact set in an open set lies in a finite union of basic balls. -/
theorem exists_fu_cover (W : Window) {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ points W) :
    ∃ s : Finset ℕ, K ⊆ points (fu s) ∧ fu s ≤ W := by
  obtain ⟨s, h1, h2, h3⟩ := P201.exists_fu W
  obtain ⟨k, hk⟩ := hK.elim_directed_cover (fun k => points (fu (s k)))
    (fun k => (fu (s k)).isOpen) (hKW.trans (by rw [show (⋃ k, points (fu (s k))) = points W from h3]))
    (h1.directed_le)
  exact ⟨s k, hk, h2 k⟩

theorem agree_all {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {G : Set Ω}
    {k g : Ω → Fld U} {W : Ω → Window}
    (h : ∀ φ : Test U, ∀ᵐ ω ∂P, ω ∈ G → tsupport φ ⊆ points (W ω) → k ω φ = g ω φ) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ φ : Test U, tsupport φ ⊆ points (W ω) → k ω φ = g ω φ := by
  have hall : ∀ᵐ ω ∂P, ∀ (s : Finset ℕ) (j : CoordJ), ω ∈ G →
      tsupport (asTest U (comb (fu s ⊓ U) j) : Test U) ⊆ points (W ω) →
        k ω (asTest U (comb (fu s ⊓ U) j)) = g ω (asTest U (comb (fu s ⊓ U) j)) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun j => h _
  filter_upwards [hall] with ω hω hG φ hφ
  obtain ⟨s, h1, h2⟩ := exists_fu_cover (W ω) φ.hasCompactSupport.isCompact hφ
  let V : Window := fu s ⊓ U
  have hVU : V ≤ U := inf_le_right
  have hφV : tsupport φ ⊆ points V := fun z hz => ⟨h1 hz, φ.tsupport_subset hz⟩
  have e1 : asTest U (asTest V φ) = φ := by
    ext z
    rw [Lib.N2_3.coe_asTest _ ((asTest V φ).tsupport_subset.trans hVU), Lib.N2_3.coe_asTest φ hφV]
  obtain ⟨c, hc⟩ := exists_comb_tendsto_all (asTest V φ)
  have l1 := ((restrictField V (k ω)).continuous.tendsto _).comp hc
  have l2 := ((restrictField V (g ω)).continuous.tendsto _).comp hc
  have e2 : ∀ n, restrictField V (k ω) (comb V (c n)) = restrictField V (g ω) (comb V (c n)) := fun n => by
    rw [Lib.N2_3R.restrictField_apply hVU, Lib.N2_3R.restrictField_apply hVU]
    refine hω s (c n) hG ?_
    rw [Lib.N2_3.coe_asTest _ ((comb V (c n)).tsupport_subset.trans hVU)]
    exact (comb V (c n)).tsupport_subset.trans fun z hz => h2 hz.1
  have e3 := tendsto_nhds_unique (l1.congr fun n => e2 n) l2
  have f1 := Lib.N2_3R.restrictField_apply hVU (k ω) (asTest V φ)
  have f2 := Lib.N2_3R.restrictField_apply hVU (g ω) (asTest V φ)
  rw [e1] at f1 f2
  exact f1.symm.trans (e3.trans f2)

/-! ### Point readings -/

variable {U : Window}

def probe (U : Window) (w : ℂ) (n : ℕ) : Test U :=
  if hB : closedBall w (1 / ((n : ℝ) + 1)) ⊆ points U then
    meanTest w (by positivity : 0 < 1 / ((n : ℝ) + 1)) hB else 0

/-- The reading at a point, and its jointly measurable version. -/
def rdPt (T : Fld U) (w : ℂ) : ℝ := limUnder atTop fun n => T (probe U w n)

def dy (k : ℕ) : SimpleFunc ℂ ℂ := (stronglyMeasurable_id (α := ℂ)).approx k

def rdJ (T : Fld U) (z : ℂ) : ℝ := limUnder atTop fun k => rdPt T (dy k z)

theorem rdPt_measurable (w : ℂ) : Measurable fun T : Fld U => rdPt T w :=
  (StronglyMeasurable.limUnder fun n =>
    (LQGMetric.measurable_distOn_apply (probe U w n)).stronglyMeasurable).measurable

theorem rdJ_measurable : Measurable fun q : Fld U × ℂ => rdJ q.1 q.2 := by
  refine (StronglyMeasurable.limUnder fun k => Measurable.stronglyMeasurable ?_).measurable
  have hfin : Countable (range (dy k)) := (dy k).finite_range.countable.to_subtype
  exact comp_idx (f := fun (w : range (dy k)) (q : Fld U × ℂ) => rdPt q.1 w.1)
    (fun w => (rdPt_measurable w.1).comp measurable_fst)
    (κ := fun q => ⟨dy k q.2, mem_range_self q.2⟩)
    (((dy k).measurable.comp measurable_snd).subtype_mk)

theorem rdPt_eq {T : Fld U} {W : Window} (hW : W ≤ U) {m : ℂ → ℝ} (hm : Harmonic (points W) m)
    (hr : ∀ φ : Test U, tsupport φ ⊆ points W → T φ = ∫ z, m z * φ z) {w : ℂ} (hw : w ∈ points W) :
    rdPt T w = m w := by
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [P206.meanProbe_eventually_inside W.isOpen hw] with n hn
  have hU : closedBall w (1 / ((n : ℝ) + 1)) ⊆ points U := hn.trans hW
  have e : probe U w n = meanTest w (by positivity : 0 < 1 / ((n : ℝ) + 1)) hU := dite_eq_left hU
  rw [e, hr _ ((tsupport_meanTest w _ hU).trans hn)]
  exact (integral_meanTest (V := W) hm w (by positivity) hn).symm

theorem rdJ_eq {T : Fld U} {W : Window} (hW : W ≤ U) {m : ℂ → ℝ} (hm : Harmonic (points W) m)
    (hr : ∀ φ : Test U, tsupport φ ⊆ points W → T φ = ∫ z, m z * φ z) {z : ℂ} (hz : z ∈ points W) :
    rdJ T z = m z := by
  apply Filter.Tendsto.limUnder_eq
  have h1 : Tendsto (fun k => dy k z) atTop (𝓝 z) := (stronglyMeasurable_id (α := ℂ)).tendsto_approx z
  have h2 : Tendsto (fun k => m (dy k z)) atTop (𝓝 (m z)) := ((hm z hz).1.continuousAt.tendsto).comp h1
  refine h2.congr' ?_
  filter_upwards [h1.eventually (W.isOpen.mem_nhds hz)] with k hk
  exact (rdPt_eq hW hm hr hk).symm

end CriticalFK.P1134
