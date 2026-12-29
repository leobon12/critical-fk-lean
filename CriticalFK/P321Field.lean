import CriticalFK.S14StatementsTransfer
import CriticalFK.P321Law

/-! P321, part 4: the refreshed field and its difference to the old field, for every sample. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P321
open S01 S14

/-- Where the direction starts, for a translation `s`. -/
def start (b : ℝ) (n : ℤ) : ℝ := Real.exp (2 * b - 2 * n)

/-- The sample: translation, shape, fresh amplitude. -/
abbrev base : Measure (ℝ × ShapeSample × ℝ) := gam.prod (shapeLaw.prod gam)

/-- Moved shape, old constant, translation. -/
def refresh (b : ℝ) (x : ℝ × ShapeSample × ℝ) : (ShapeSample × ℝ) × ℝ :=
  ((move (bump (start b ⌊x.1⌋)) x.2.2 x.2.1, oldC x.2.1), x.1)

theorem measurable_moved (b : ℝ) :
    Measurable (fun x : ℝ × ShapeSample × ℝ => move (bump (start b ⌊x.1⌋)) x.2.2 x.2.1) := by
  have h : Measurable (fun q : ℤ × (ShapeSample × ℝ) => move (bump (start b q.1)) q.2.2 q.2.1) :=
    measurable_from_prod_countable_right fun n => measurable_move (bump_cont (start b n))
  have h1 : Measurable (fun x : ℝ × ShapeSample × ℝ => (⌊x.1⌋, x.2)) :=
    (Int.measurable_floor.comp measurable_fst).prodMk measurable_snd
  have h2 := h.comp h1
  exact h2

theorem measurable_refresh (b : ℝ) : Measurable (refresh b) := by
  have h1 : Measurable (fun x : ℝ × ShapeSample × ℝ => oldC x.2.1) :=
    measurable_oldC.comp measurable_snd.fst
  have h2 := ((measurable_moved b).prodMk h1).prodMk (measurable_fst (α := ℝ) (β := ShapeSample × ℝ))
  exact h2

/-- The field of a shape, a constant and a translation. -/
def fieldAt (p : (ShapeSample × ℝ) × ℝ) : CylinderField :=
  translateCylinder p.2 (shift (cylinderShape 0 p.1.1) p.1.2)

theorem measurable_shifted :
    Measurable (fun p : (ShapeSample × ℝ) × ℝ => shift (cylinderShape 0 p.1.1) p.1.2) := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  simp only [Lib.N25_2Pin.shift_apply]
  have h1 : Measurable (fun p : (ShapeSample × ℝ) × ℝ => cylinderShape 0 p.1.1) :=
    (P47.measurable_cylinderShape 0).comp measurable_fst.fst
  have h2 := (LQGMetric.measurable_distOn_apply φ).comp h1
  exact h2.add (measurable_fst.snd.mul_const _)

theorem measurable_fieldAt : Measurable fieldAt := by
  have h := P50.measurable_translate.comp (measurable_shifted.prodMk measurable_snd)
  exact h

theorem measurable_translatedCritical : Measurable translatedCriticalField := by
  have h1 : Measurable (fun x : ShapeSample × ℝ => (criticalCylinderField x.1, x.2)) :=
    ((P47.measurable_criticalCylinderField P47.measurable_lateralCritical).comp measurable_fst).prodMk
      measurable_snd
  have h := P50.measurable_translate.comp h1
  exact h

/-- The difference of the two fields. -/
def diffFun (b : ℝ) (x : ℝ × ShapeSample × ℝ) (z : ℂ) : ℝ :=
  x.2.2 * bump (start b ⌊x.1⌋) ((Real.exp (-x.1) : ℂ) * z)

theorem fieldAt_refresh (b : ℝ) (x : ℝ × ShapeSample × ℝ) :
    fieldAt (refresh b x) =
      exteriorWeyl (diffFun b x) (translatedCriticalField (x.2.1, x.1)) := by
  have hg := bump_cont (start b ⌊x.1⌋)
  have e : shift (cylinderShape 0 (move (bump (start b ⌊x.1⌋)) x.2.2 x.2.1)) (oldC x.2.1) =
      criticalCylinderField x.2.1 +
        regular deletedPlane (fun z => x.2.2 * bump (start b ⌊x.1⌋) z) := by
    rw [cylinderShape_move hg]
    unfold criticalCylinderField shift oldC
    abel
  change translateCylinder x.1 (shift (cylinderShape 0
    (move (bump (start b ⌊x.1⌋)) x.2.2 x.2.1)) (oldC x.2.1)) = _
  rw [e]
  exact MoT.S03S2.comp_add (P50.conf_translate x.1) _ (continuous_const.mul hg).continuousOn

theorem scale_norm (s : ℝ) (z : ℂ) : ‖(Real.exp (-s) : ℂ) * z‖ = Real.exp (-s) * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem diffFun_zero {b : ℝ} {x : ℝ × ShapeSample × ℝ} {z : ℂ}
    (hz : (Real.exp (-x.1) * ‖z‖) ^ 2 ≤ start b ⌊x.1⌋ + 1) : diffFun b x z = 0 := by
  unfold diffFun
  rw [bump_apply, bumpFun_zero (Or.inl (by rwa [scale_norm])), mul_zero]

theorem diffFun_slab {a b : ℝ} (x : ℝ × ShapeSample × ℝ) {z : ℂ} (hz : z ∈ cylinderSlab a b) :
    diffFun b x z = 0 := by
  refine diffFun_zero ?_
  have h1 : ‖z‖ ≤ Real.exp b := (Real.log_le_iff_le_exp (norm_pos_iff.2 hz.1)).1 hz.2.2
  have h2 : Real.exp (-x.1) * ‖z‖ ≤ Real.exp (b - x.1) := by
    rw [sub_eq_neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h3 : (Real.exp (-x.1) * ‖z‖) ^ 2 ≤ Real.exp (b - x.1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : Real.exp (b - x.1) ^ 2 ≤ start b ⌊x.1⌋ := by
    rw [← Real.exp_nat_mul]
    unfold start
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith [Int.floor_le x.1]
  linarith

theorem diffFun_smooth (b : ℝ) (x : ℝ × ShapeSample × ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (diffFun b x) :=
  contDiff_const.mul ((bumpFun_smooth _).comp (contDiff_const.mul contDiff_id))

theorem diffFun_compact (b : ℝ) (x : ℝ × ShapeSample × ℝ) : HasCompactSupport (diffFun b x) := by
  have ha : (Real.exp (-x.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact ((bumpFun_compact (start b ⌊x.1⌋)).comp_homeomorph (Homeomorph.mulLeft₀ _ ha)).mul_left

theorem diffFun_origin (b : ℝ) (x : ℝ × ShapeSample × ℝ) : (0 : ℂ) ∉ tsupport (diffFun b x) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  have hc : Continuous fun z : ℂ => (Real.exp (-x.1) * ‖z‖) ^ 2 := by fun_prop
  have h := hc.tendsto 0
  have h1 : (Real.exp (-x.1) * ‖(0 : ℂ)‖) ^ 2 < start b ⌊x.1⌋ + 1 := by
    have : 0 < start b ⌊x.1⌋ := Real.exp_pos _
    simp only [norm_zero, mul_zero]
    linarith [this, show (0 : ℝ) ^ 2 = 0 by norm_num]
  filter_upwards [h.eventually (gt_mem_nhds h1)] with z hz
  exact diffFun_zero (le_of_lt hz)

theorem admissible_of_compact {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    AdmissibleWeyl f := by
  refine ⟨hf, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hc
    exact ⟨M, hM⟩
  · have h1 : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 :=
      (hf.continuous_fderiv (by simp)).norm.pow 2
    refine h1.integrable_of_hasCompactSupport ?_
    exact (hc.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] ℝ => ‖T‖ ^ 2) (by simp)

theorem slab_agree {a b : ℝ} {f : ℂ → ℝ} (hf : Continuous f) (h0 : ∀ z ∈ cylinderSlab a b, f z = 0)
    (h : CylinderField) : SlabAgreement a b h (exteriorWeyl f h) := by
  have hV := P50.slab_le_deleted a b
  unfold SlabAgreement exteriorWeyl
  rw [MoT.S03S2.rest_add hV, MoT.S03S2.rest_reg hV (MoT.S03S2.loc_cont hf.continuousOn),
    MoT.S03S2.reg_congr (g := fun _ => 0), Lib.N25_2.regular_zero, add_zero]
  intro z hz
  have h1 : z ∈ {z : ℂ | z ≠ 0 ∧ Real.log ‖z‖ ∈ Ioo a b} := interior_subset hz
  exact h0 z ⟨h1.1, Ioo_subset_Icc_self h1.2⟩

end CriticalFK.P321
