import CriticalFK.P616Gaps
import CriticalFK.P613Count
import CriticalFK.P170Loops
import CriticalFK.P99Limit
import CriticalFK.P47Kernel
import CriticalFK.P616Area
import CriticalFK.P615Chart

/-! P940: the area of the outside within a loop, and the number of loops with a large area, are measurable functions of the outside. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P940
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem measurable_area (U : Window) : Measurable (S41.area 2 : Fld U → Measure ℂ) := by
  rw [show (S41.area 2 : Fld U → Measure ℂ) = S01.criticalChaos from funext P616.area_eq]
  exact P47.measurable_criticalChaos U

def areaKernel (U : Window) : Kernel (Fld U) ℂ := ⟨S41.area 2, measurable_area U⟩

instance (U : Window) : IsSFiniteKernel (areaKernel U) := by
  obtain ⟨F, hF, hs, hU, hmono⟩ := U.isOpen.exists_iUnion_isClosed
  have hK : ∀ n : ℕ, IsCompact (F n ∩ Metric.closedBall 0 n) := fun n => (isCompact_closedBall _ _).inter_left (hF n)
  have hKs : ∀ n : ℕ, F n ∩ Metric.closedBall 0 n ⊆ points U := fun n => inter_subset_left.trans (hs n)
  have cover : points U ⊆ ⋃ n : ℕ, (F n ∩ Metric.closedBall 0 n : Set ℂ) := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((Set.ext_iff.1 hU z).2 hz)
    obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
    refine mem_iUnion.2 ⟨max n m, ?_, ?_⟩
    · exact hmono (le_max_left _ _) hn
    · rw [mem_closedBall_zero_iff]; exact hm.trans (by exact_mod_cast le_max_right n m)
  refine P47.kernel_sfinite_of_exhaustion _ (measurable_area U)
    (disjointed fun n : ℕ => (F n ∩ Metric.closedBall 0 n : Set ℂ)) (MeasurableSet.disjointed fun n => (hK n).measurableSet)
    (disjoint_disjointed _) ?_ ?_
  · intro h
    rw [iUnion_disjointed, P616.area_eq]
    exact measure_mono_null (compl_subset_compl.2 cover) (P99.chaos_off h)
  · intro h n
    rw [P616.area_eq]
    exact (measure_mono (disjointed_subset _ n)).trans_lt ((P47.criticalChaos_local h).2 _ (hK n) (hKs n))

/-- Area of the outside `O` within the loop `M`. -/
def part (O : Rim) (M : Loop) : ℝ≥0∞ :=
  ⨆ n, if ‖O.1‖ ≤ radius n then S41.area 2 (O.2.1 n) (flat (loopInterior M)) else 0

theorem measurable_part : Measurable fun q : Rim × Loop => part q.1 q.2 := by
  refine Measurable.iSup fun n => Measurable.ite (measurableSet_le measurable_fst.fst.norm measurable_const) ?_ measurable_const
  have hf : Measurable fun q : Rim × Loop => q.1.2.1 n := (measurable_pi_apply n).comp measurable_fst.snd.fst
  have ht : MeasurableSet {x : (Rim × Loop) × ℂ | pt x.2 ∈ loopInterior x.1.2} :=
    P170.measurableSet_inner.preimage (measurable_fst.snd.prodMk (OnePoint.continuous_coe.measurable.comp measurable_snd))
  exact Kernel.measurable_kernel_prodMk_left (κ := (areaKernel (ringWin (radius n))).comap _ hf) ht

/-- Loops around 0 with area at least `a` within. -/
def big (a : ℝ) : Set (Rim × Loop) := {q | S08.surroundsZero q.2 ∧ ENNReal.ofReal a ≤ part q.1 q.2}

theorem measurableSet_big (a : ℝ) : MeasurableSet (big a) :=
  (P170.measurableSet_surrounds.preimage measurable_snd).inter (measurableSet_le measurable_const measurable_part)

def number (a : ℝ) (O : Rim) : ℝ≥0∞ := ∫⁻ M, (big a).indicator (1 : Rim × Loop → ℝ≥0∞) (O, M) ∂S08.loopCounting O.2.2

theorem measurable_number (a : ℝ) : Measurable (number a) :=
  Measurable.lintegral_kernel_prod_right' (κ := P170.countingKernel.comap (fun O : Rim => O.2.2) measurable_snd.snd)
    (measurable_one.indicator (measurableSet_big a))

theorem number_eq (a : ℝ) (O : Rim) :
    number a O = ({i : Occurrence O.2.2 | (O, occurrenceLoop i) ∈ big a}.encard : ℝ≥0∞) := by
  have hm : Measurable fun M : Loop => (big a).indicator (1 : Rim × Loop → ℝ≥0∞) (O, M) :=
    (measurable_one.indicator (measurableSet_big a)).comp measurable_prodMk_left
  rw [number, P170.count_sum hm, ← ENNReal.tsum_set_one]
  exact (tsum_subtype _ (fun _ : Occurrence O.2.2 => (1 : ℝ≥0∞))).symm

theorem measurable_rimArea : Measurable rimArea := by
  refine Measurable.iSup fun n => Measurable.ite (measurableSet_le measurable_fst.norm measurable_const) ?_ measurable_const
  exact ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_area _)).comp ((measurable_pi_apply n).comp measurable_snd.fst)

/-- The rings `radius n < |u| < 1` with `r ≤ radius n` fill the ring `r < |u| < 1`. -/
theorem ring_fill {r : ℝ} (r0 : 0 ≤ r) {u : ℂ} (hu : u ∈ ring r) : ∃ n, r ≤ radius n ∧ u ∈ ring (radius n) := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hu.1
  obtain ⟨n, hn⟩ := radius_surj q (by exact_mod_cast r0.trans h1.le) (by exact_mod_cast h2.trans hu.2)
  exact ⟨n, by rw [hn]; exact h1.le, by rw [hn]; exact ⟨h2, hu.2⟩⟩

/-- **Areas of the surface are read in the rings.** -/
theorem sup_area {W : Window} {h : Fld W} {O : Rim} {a : ℂ → ℂ} (r0 : 0 ≤ ‖O.1‖) (hc : ContinuousOn a (ring ‖O.1‖))
    (hA : ∀ n, ‖O.1‖ ≤ radius n → (S41.area 2 (O.2.1 n)).map a = (S41.area 2 h).restrict (a '' ring (radius n)))
    {S T : Set ℂ} (hS : MeasurableSet S) (hST : ∀ u ∈ ring ‖O.1‖, a u ∈ S ↔ u ∈ T) :
    (⨆ n, if ‖O.1‖ ≤ radius n then S41.area 2 (O.2.1 n) T else 0) = S41.area 2 h (S ∩ a '' ring ‖O.1‖) := by
  set A : ℕ → Set ℂ := fun n => if ‖O.1‖ ≤ radius n then S ∩ a '' ring (radius n) else ∅ with hAd
  have key : ∀ n, (if ‖O.1‖ ≤ radius n then S41.area 2 (O.2.1 n) T else 0) = S41.area 2 h (A n) := by
    intro n
    by_cases hn : ‖O.1‖ ≤ radius n
    · simp only [hAd, ite_eq_left hn]
      have hsub : ring (radius n) ⊆ ring ‖O.1‖ := fun z hz => ⟨hn.trans_lt hz.1, hz.2⟩
      have hm : MeasurableSet (ring (radius n)) := (P615.isOpen_ring _).measurableSet
      have h0 : S41.area 2 (O.2.1 n) (ring (radius n))ᶜ = 0 := by
        have := P99.chaos_off (O.2.1 n)
        rwa [P615.points_ringWin, ← P616.area_eq] at this
      have hae : ∀ᵐ z ∂S41.area 2 (O.2.1 n), z ∈ ring (radius n) := by rwa [ae_iff]
      have hr : (S41.area 2 (O.2.1 n)).restrict (ring (radius n)) = S41.area 2 (O.2.1 n) := Measure.restrict_eq_self_of_ae_mem hae
      have ham : AEMeasurable a (S41.area 2 (O.2.1 n)) := hr ▸ (hc.mono hsub).aemeasurable hm
      rw [← Measure.restrict_apply hS, ← hA n hn, Measure.map_apply_of_aemeasurable ham hS]
      refine measure_congr ?_
      filter_upwards [hae] with z hz
      exact propext (hST z (hsub hz)).symm
    · simp only [hAd, ite_eq_right hn, measure_empty]
  simp_rw [key]
  have hd : Directed (· ⊆ ·) A := by
    have sub : ∀ n m, ‖O.1‖ ≤ radius m → radius m ≤ radius n → A n ⊆ A m := by
      intro n m hm hmn
      simp only [hAd, ite_eq_left hm, ite_eq_left (hm.trans hmn)]
      exact inter_subset_inter_right _ (image_mono fun z hz => ⟨hmn.trans_lt hz.1, hz.2⟩)
    intro n m
    by_cases hn : ‖O.1‖ ≤ radius n
    · by_cases hm : ‖O.1‖ ≤ radius m
      · rcases le_total (radius n) (radius m) with hh | hh
        · exact ⟨n, subset_rfl, sub m n hn hh⟩
        · exact ⟨m, sub n m hm hh, subset_rfl⟩
      · exact ⟨n, subset_rfl, by simp only [hAd, ite_eq_right hm]; exact empty_subset _⟩
    · exact ⟨m, by simp only [hAd, ite_eq_right hn]; exact empty_subset _, subset_rfl⟩
  rw [← hd.measure_iUnion]
  congr 1
  ext z; constructor
  · intro hz
    obtain ⟨n, hz⟩ := mem_iUnion.1 hz
    by_cases hn : ‖O.1‖ ≤ radius n
    · simp only [hAd, ite_eq_left hn] at hz
      have hsub : ring (radius n) ⊆ ring ‖O.1‖ := fun z hz => ⟨hn.trans_lt hz.1, hz.2⟩
      exact ⟨hz.1, image_mono hsub hz.2⟩
    · simp only [hAd, ite_eq_right hn] at hz; exact hz.elim
  · rintro ⟨hz, u, hu, rfl⟩
    obtain ⟨n, hn, hun⟩ := ring_fill r0 hu
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [hAd, ite_eq_left hn]
    exact ⟨hz, u, hun, rfl⟩

#print axioms sup_area
#print axioms number_eq
end CriticalFK.P940
