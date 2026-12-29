import CriticalFK.P1836Sample
import CriticalFK.P1836Law
import CriticalFK.P539Read

/-! P1836: the mean share of the loops below a level is the chance (with cut-off) that the central loop is below it, exactly, at every
stage (`rest_mean`); and the finite weights are Borel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1836
open I01 P704 P1830 ST3

theorem ring_continuous (k : ℕ) (c : ST1.F (ST4.size k)) (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) :
    Continuous fun p : ST1.MarkTriple (ST1.representative c).1.val => ringAt ⟨k,⟨c,p⟩⟩ i := by
  have h : Continuous fun p : ST1.MarkTriple (ST1.representative c).1.val =>
      loopOf (P266.ring (ST1.representative c).1 (ST1.representative c).2 p i) :=
    loopOf_continuous.comp ((ContinuousMap.continuous_precomp _).comp (P266.family_continuous (ST1.representative c).1))
  exact h

theorem cut_ring (m k : ℕ) (c : ST1.F (ST4.size k)) (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) :
    Measurable fun p : ST1.MarkTriple (ST1.representative c).1.val => cut m (ringAt ⟨k,⟨c,p⟩⟩ i).diameter :=
  ((cut_continuous m).comp (P140.loop_diameter_continuous.comp (ring_continuous k c i))).measurable

theorem above_measurable (P : ℝ) (m : ℕ) : Measurable (above P m) := by
  refine P191.measurable_sigma_out _ fun k => P191.measurable_sigma_out _ fun c => ?_
  change Measurable fun p : ST1.MarkTriple (ST1.representative c).1.val =>
    ∑ i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2,
      heft P (S03.bluePerimeter (ST1.representative c) i) (S03.redPerimeter (ST1.representative c) i) * cut m (ringAt ⟨k,⟨c,p⟩⟩ i).diameter
  exact Finset.measurable_sum _ fun i _ => (cut_ring m k c i).const_mul _

theorem total_measurable (P : ℝ) : Measurable (totalAt P) := by
  refine P191.measurable_sigma_out _ fun k => P191.measurable_sigma_out _ fun c => ?_
  change Measurable fun _ : ST1.MarkTriple (ST1.representative c).1.val =>
    ∑ i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2,
      heft P (S03.bluePerimeter (ST1.representative c) i) (S03.redPerimeter (ST1.representative c) i)
  exact measurable_const

/-- The loop of the flag is below the level m. -/
def below (m : ℕ) : FlagFun := fun b t => ENNReal.ofReal (1 - cut m (ringAt b (loopThrough b t)).diameter)

theorem below_borel (m : ℕ) : Borel (below m) := fun k t => by
  refine P191.measurable_sigma_out _ fun c => ?_
  exact (measurable_const.sub (cut_ring m k c
    ((ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t))).ennreal_ofReal

theorem average_below {P : ℝ} (hP : 1 < P) (m : ℕ) {b : Bare} (h : massAt P b ≠ 0) :
    average P (below m) b = ENNReal.ofReal (1 - above P m b / totalAt P b) := by
  have hc := common_pos hP b.1
  have h0 (i : Loops b) : 0 ≤ heftAt P b i := heft_nonneg (by linarith) _ _
  have ht : 0 < totalAt P b := total_pos hP h
  have h1 : massAt P b = ENNReal.ofReal (common P b.1 * totalAt P b) := by
    rw [massAt, ← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b), totalAt, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc.le (h0 i)]
    exact Finset.sum_congr rfl fun i _ => loop_mass hP b i
  have hu (i : Loops b) : 0 ≤ 1 - cut m (ringAt b i).diameter := sub_nonneg.2 (cut_le _ _)
  have h2 : ∑ t, weightAt P b t * below m b t = ENNReal.ofReal (common P b.1 * (totalAt P b - above P m b)) := by
    have e : totalAt P b - above P m b = ∑ i : Loops b, heftAt P b i * (1 - cut m (ringAt b i).diameter) := by
      rw [totalAt, above, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b), e, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc.le (mul_nonneg (h0 i) (hu i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∑ t with loopThrough b t = i, weightAt P b t * below m b t =
        ∑ t with loopThrough b t = i, weightAt P b t * ENNReal.ofReal (1 - cut m (ringAt b i).diameter) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : loopThrough b t = i := (Finset.mem_filter.1 ht).2
      rw [below, ht']
    rw [e1, ← Finset.sum_mul, loop_mass hP b i, ← ENNReal.ofReal_mul (mul_nonneg hc.le (h0 i)), mul_assoc]
  rw [average, h1, h2, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (mul_pos hc ht), mul_div_mul_left _ _ hc.ne',
    sub_div, div_self ht.ne']

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem central_cut_measurable (hx : IsSurface κ x) (m j : ℕ) :
    Measurable fun ω => 1 - cut m (P539.centralRead (x.primary.finite j ω)).diameter :=
  measurable_const.sub ((cut_continuous m).measurable.comp (P140.loop_diameter_continuous.measurable.comp
    (P539.centralRead_measurable.comp (finite_measurable hx j))))

/-- **The mean share of the small loops.** -/
theorem rest_mean (hx : IsSurface κ x) (m j : ℕ) (hP : 1 < x.primary.scale j) :
    ∫ ω, (1 - above (x.primary.scale j) m (bare x j ω) / totalAt (x.primary.scale j) (bare x j ω)) ∂x.primary.law =
      ∫ ω, (1 - cut m (P539.centralRead (x.primary.finite j ω)).diameter) ∂x.primary.law := by
  have hb := bare_measurable hx j
  have m1 : Measurable fun ω => 1 - above (x.primary.scale j) m (bare x j ω) / totalAt (x.primary.scale j) (bare x j ω) :=
    measurable_const.sub (((above_measurable _ m).comp hb).div ((total_measurable _).comp hb))
  have b1 (ω) : 0 ≤ 1 - above (x.primary.scale j) m (bare x j ω) / totalAt (x.primary.scale j) (bare x j ω) := by
    have := above_bounds (by linarith : 0 ≤ x.primary.scale j) m (bare x j ω)
    exact sub_nonneg.2 (div_le_one_of_le₀ this.2 (this.1.trans this.2))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall b1) m1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sub_nonneg.2 (cut_le _ _))
      (central_cut_measurable hx m j).aestronglyMeasurable]
  congr 1
  refine Eq.trans (lintegral_congr_ae ?_) (stage_mean (below_borel m) hx j).symm
  filter_upwards [mass_ae hx] with ω hω
  exact (average_below hP m (hω j)).symm

end CriticalFK.P1836
