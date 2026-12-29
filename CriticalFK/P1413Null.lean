import CriticalFK.P1413Tie
import CriticalFK.P1413Class
import CriticalFK.P02LocalMetric

/-! P1413: the tie event has probability zero for the ordinary field with a free height. The events for different
amplitudes of the bump are almost surely disjoint, so one amplitude has probability zero, and the class of the
field does not feel the bump. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1413
open MoT.S03S2

/-- The bump of amplitude a. -/
def hill (c : ℂ) {r : ℝ} (hr : 0 < r) (a : ℝ) (z : ℂ) : ℝ :=
  a * (⟨2 * r, 3 * r, by linarith, by linarith⟩ : ContDiffBump c) z

theorem hill_smooth (c : ℂ) {r : ℝ} (hr : 0 < r) (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (hill c hr a) :=
  contDiff_const.mul (ContDiffBump.contDiff _)

theorem hill_in (c : ℂ) {r : ℝ} (hr : 0 < r) (a : ℝ) {z : ℂ} (hz : z ∈ Metric.closedBall c (2 * r)) :
    hill c hr a z = a := by
  unfold hill; rw [ContDiffBump.one_of_mem_closedBall _ hz, mul_one]

theorem hill_out (c : ℂ) {r : ℝ} (hr : 0 < r) (a : ℝ) {z : ℂ} (hz : z ∉ Metric.closedBall c (3 * r)) :
    hill c hr a z = 0 := by
  unfold hill
  rw [ContDiffBump.zero_of_le_dist _ (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le, mul_zero]

theorem hill_support {V : Window} {c : ℂ} {r : ℝ} (hr : 0 < r) (a : ℝ)
    (hV : Metric.closedBall c (3 * r) ⊆ (V : Set ℂ)) : S16.smoothInteriorShift V (hill c hr a) := by
  have hs : tsupport (hill c hr a) ⊆ Metric.closedBall c (3 * r) := closure_minimal (fun z hz => by
    by_contra h
    exact hz (hill_out c hr a h)) Metric.isClosed_closedBall
  exact ⟨hill_smooth c hr a, (isCompact_closedBall c (3 * r)).of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hV⟩

theorem hill_add (V : Window) (c : ℂ) {r : ℝ} (hr : 0 < r) (a b : ℝ) (k : Fld V) :
    bump V (hill c hr a) k + regular V (hill c hr (b - a)) = bump V (hill c hr b) k := by
  unfold bump
  rw [add_assoc, ← reg_add (loc_cont (hill_smooth c hr a).continuous.continuousOn)
    (loc_cont (hill_smooth c hr (b - a)).continuous.continuousOn)]
  congr 2
  funext z
  unfold hill; ring

theorem tie_null {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {V : Window} (ρ : Test V)
    (hK : IsCompact (closure (points V))) (hV : closure (points V) ⊆ points deletedPlane) (hρ : (∫ z : ℂ, ρ z) = 1)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : Metric.closedBall c (3 * r) ⊆ (V : Set ℂ)) {e : ℕ → V} (he : DenseRange e)
    {p q : V} (hp : (p : ℂ) ∉ Metric.closedBall c (3 * r)) :
    ∀ᵐ k ∂S15.ordinaryHeightLaw V ρ, S02.localMetric ξ D V k ∉ tieSet e c r p q := by
  have hM := (P02.L2_10_of.2 ξ D hD).1
  obtain ⟨hQ, hac⟩ := class_locallyAC ρ hρ
  let E : ℝ → Set (Fld V) := fun a => {k | S02.localMetric ξ D V (bump V (hill c hr a) k) ∈ tieSet e c r p q}
  have mM : MeasurableSet {k : Fld V | S02.localMetric ξ D V k ∈ tieSet e c r p q} :=
    hM.measurable V (measurableSet_tieSet e c r p q)
  have mE : ∀ a, MeasurableSet (E a) := fun a => measurable_bump V _ mM
  have hlac : ∀ a, P02.LocallyAC V (S15.ordinaryHeightLaw V ρ) (bump V (hill c hr a)) := fun a =>
    P02.locallyAC_add_smooth _ id hac _ (hill_smooth c hr a)
  have hlt : ∀ a b, a < b → AEDisjoint (S15.ordinaryHeightLaw V ρ) (E a) (E b) := by
    intro a b hab
    have h1 := hM.weyl _ V _ (hlac a) (hill c hr (b - a)) (hill_smooth c hr (b - a))
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h1, hM.local_length _ V _ (hlac a), hM.local_length _ V _ (hlac b)] with k hw hd hd' hk
    rw [hill_add] at hw
    exact tie_exclusive ξ.2 (sub_pos.2 hab) (hill_smooth c hr (b - a)).continuous
      (fun z => mul_nonneg (sub_nonneg.2 hab.le) (ContDiffBump.nonneg _)) hr (fun z hz => hill_in c hr _ hz)
      (fun z hz => hill_out c hr _ hz) hc hd hw hp ((mem_tieSet he hd).1 hk.1) ((mem_tieSet he hd').1 hk.2)
  have hdis : Pairwise (Function.onFun (AEDisjoint (S15.ordinaryHeightLaw V ρ)) E) := fun a b hab => by
    rcases hab.lt_or_gt with h | h
    · exact hlt a b h
    · exact (hlt b a h).symm
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := S15.ordinaryHeightLaw V ρ)
    (fun a => (mE a).nullMeasurableSet) hdis
  obtain ⟨a, ha⟩ : ∃ a, S15.ordinaryHeightLaw V ρ (E a) = 0 := by
    by_contra h
    push Not at h
    refine Cardinal.not_countable_real ?_
    convert hcount
    exact (eq_univ_of_forall fun a => pos_iff_ne_zero.2 (h a)).symm
  have h2 : (S15.ordinaryHeightLaw V ρ).map (bump V (hill c hr a)) {k | S02.localMetric ξ D V k ∈ tieSet e c r p q} = 0 := by
    rw [Measure.map_apply (measurable_bump V _) mM]; exact ha
  exact measure_eq_zero_iff_ae_notMem.1 (ac_bump ρ hK hV hρ hK hV (hill_support hr a hc) h2)

end CriticalFK.P1413
