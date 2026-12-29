import CriticalFK.P1083Plan
import CriticalFK.P38RadiusOccupation
import CriticalFK.P1146Sum

/-! The second moment of the number of generations of the branch of a fixed
point whose conformal radius lies in a fixed multiplicative interval. The
square is bounded by ordered pairs of visits; at the first visit of a pair the
branch restarts in a fresh disk, where the first-moment bound applies. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1146
open S10 P38

/-- The indicator of the radius interval, as a function of a fresh disk. -/
def band (z : ℂ) (a b : ℝ) : (V : Window) → ℝ → Fld V → ℝ≥0∞ :=
  localEventFunction (RadiusBand z a b)

/-- The number of visits of the interval, written as a sum over the whole tree:
this form is jointly measurable in the domain, the height and the field. -/
def visits (z : ℂ) (a b : ℝ) (V : Window) (c : ℝ) (k : Fld V) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' s : TreeLevel n, nodeFunction (pointGuard z (band z a b)) s.1 V c k

theorem measurable_band (z : ℂ) (a b : ℝ) : MeasurableLocalFunction (band z a b) :=
  measurable_localEventFunction (measurable_radiusBand z a b)

theorem measurable_visits (hF : TwoValuedFamilySpec twoValuedFamily) (z : ℂ) (a b : ℝ) :
    MeasurableLocalFunction (visits z a b) := by
  intro W
  have hm : Measurable (fun p : Window × ℝ × Fld W => ∑' n : ℕ, ∑' s : TreeLevel n,
      if p.1 ≤ W then nodeFunction (pointGuard z (band z a b)) s.1 p.1 p.2.1
        (restrictField p.1 p.2.2) else 0) :=
    Measurable.tsum fun n => Measurable.tsum fun s =>
      measurable_nodeFunction hF (measurable_pointGuard z (measurable_band z a b)) s.1 W
  convert hm using 1
  funext p
  by_cases hp : p.1 ≤ W
  · simp only [ite_eq_left hp, visits]
  · simp only [ite_eq_right hp, tsum_zero]

theorem measurable_band_visits (hF : TwoValuedFamilySpec twoValuedFamily) (z : ℂ) (a b : ℝ) :
    MeasurableLocalFunction (fun V c k => band z a b V c k * visits z a b V c k) := by
  intro W
  convert (measurable_band z a b W).mul (measurable_visits hF z a b W) using 1
  funext p
  by_cases hp : p.1 ≤ W
  · simp only [ite_eq_left hp, Pi.mul_apply]
  · simp only [ite_eq_right hp, Pi.mul_apply, mul_zero]

theorem measurable_pointFunction (hF : TwoValuedFamilySpec twoValuedFamily)
    {f : (V : Window) → ℝ → Fld V → ℝ≥0∞} (hf : MeasurableLocalFunction f)
    (z : ℂ) (n : ℕ) (U : Window) (c : ℝ) : Measurable (pointFunction f z n U c) := by
  have hm := (measurable_pointState hF U n).comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const :
      Measurable fun k : Fld U => ((c, k), z))
  have he := (hf U).comp (hm.fst.prodMk (hm.snd.prodMk measurable_id))
  convert he using 1
  funext k
  exact (ite_eq_left (node_domain_subset_root U c k (pointAddress U c k z n))).symm

theorem visits_eq {V : Window} {c : ℝ} {k : Fld V} {z : ℂ} (a b : ℝ)
    (hv : ∀ n, ActiveNode V c k (pointAddress V c k z n) ∧
      z ∈ points (pointState V c k z n).1) :
    visits z a b V c k = ∑' n, pointFunction (band z a b) z n V c k :=
  tsum_congr fun n => (pointFunction_eq_levelSum (band z a b) (hv n)).symm

/-- The branch seen from its generation `m` is valid when the whole branch is. -/
theorem valid_shift {U : Window} {c : ℝ} {k : Fld U} {z : ℂ}
    (hv : ∀ n, ActiveNode U c k (pointAddress U c k z n) ∧
      z ∈ points (pointState U c k z n).1) (m n : ℕ) :
    ActiveNode (pointState U c k z m).1 (pointState U c k z m).2
        (restrictField (pointState U c k z m).1 k)
        (pointAddress (pointState U c k z m).1 (pointState U c k z m).2
          (restrictField (pointState U c k z m).1 k) z n) ∧
      z ∈ points (pointState (pointState U c k z m).1 (pointState U c k z m).2
        (restrictField (pointState U c k z m).1 k) z n).1 := by
  have h := hv (n + m)
  rw [pointState_add, pointAddress_add, activeNode_append] at h
  exact ⟨h.1.2, h.2⟩

theorem band_shift (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) (a b : ℝ) (m n : ℕ) :
    pointFunction (band z a b) z n (pointState U c k z m).1 (pointState U c k z m).2
        (restrictField (pointState U c k z m).1 k) =
      pointFunction (band z a b) z (n + m) U c k := by
  have h := congrArg (fun p => conformalRadius p.1 z) (pointState_add U c k z n m)
  change conformalRadius (pointState U c k z (n + m)).1 z = conformalRadius
    (pointState (pointState U c k z m).1 (pointState U c k z m).2
      (restrictField (pointState U c k z m).1 k) z n).1 z at h
  refine if_congr ?_ rfl rfl
  change (a ≤ conformalRadius _ z ∧ conformalRadius _ z < b) ↔
    (a ≤ conformalRadius _ z ∧ conformalRadius _ z < b)
  rw [h]

theorem occupation_eq {U : Window} {z : ℂ} (hz : z ∈ points U) (c a b : ℝ) (k : Fld U) :
    P1083.occupation U c z a b k = ∑' n, pointFunction (band z a b) z n U c k := by
  rw [P1083.occupation, ite_eq_left hz]
  refine tsum_congr fun n => ?_
  simp only [pointFunction, band, localEventFunction, RadiusBand, P1083.branchRadius]
  congr

theorem lintegral_band (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (c : ℝ) (z : ℂ) (a b : ℝ) (n : ℕ) (C : ℝ≥0∞) :
    (∫⁻ k, pointFunction (fun V d l => C * band z a b V d l) z n U c k
        ∂gffLaw U (fun _ => c)) =
      C * (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z n k ∧
        pointRadius U c z n k < b} := by
  rw [← pointEvent_radiusBand]
  exact lintegral_pointEventFunction hF (measurable_radiusBand z a b) z n U c C _

theorem Gap1_of : P1083.Gap1 := by
  intro h
  obtain ⟨q, hq0, hq1, p, hp0, -, ho⟩ := exists_uniform_scale_occupation h
  refine ⟨q, hq0, hq1, 2 * (p⁻¹ * p⁻¹), ?_, ?_⟩
  · have hp : p⁻¹ < ∞ := ENNReal.inv_lt_top.2 hp0
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hp hp)
  intro U hU c z a b _ hab
  by_cases hz : z ∈ points U
  swap
  · simp [P1083.occupation, hz]
  have hfirst (V : Window) (hV : S43.BoundedDisk V) (hzV : z ∈ points V) (d : ℝ) :
      (∫⁻ k, visits z a b V d k ∂gffLaw V (fun _ => d)) ≤ p⁻¹ := by
    refine le_trans (le_of_eq ?_) (ho V hV z hzV d a b hab)
    rw [lintegral_congr_ae ((ae_pointAddress_valid h.1 hV d hzV).mono
      fun k hk => visits_eq a b hk), lintegral_tsum fun n => ?_]
    · refine tsum_congr fun n => ?_
      simpa only [one_mul] using lintegral_band h.1 V d z a b n 1
    · exact (measurable_const.indicator
        (measurableSet_pointEvent h.1 (measurable_radiusBand z a b) z n V d)).aemeasurable
  have hstep (m : ℕ) :
      (∫⁻ k, pointFunction (fun V d l => band z a b V d l * visits z a b V d l) z m U c k
        ∂gffLaw U (fun _ => c)) ≤
      p⁻¹ * (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z m k ∧
        pointRadius U c z m k < b} := by
    rw [← lintegral_band h.1]
    refine pointFunction_expectation_le h.1 (measurable_band_visits h.1 z a b)
      (measurableLocalFunction_mul (measurable_band z a b) p⁻¹) (B := U) ?_ hU le_rfl c hz m
    intro V hV _ hzV d
    by_cases hr : a ≤ conformalRadius V z ∧ conformalRadius V z < b
    · have : IsProbabilityMeasure (gffLaw V (fun _ => d)) :=
        P202.isProbability_gff (P201.adm hV.2) d
      simpa only [band, localEventFunction, RadiusBand, hr, and_self, ite_true, one_mul,
        mul_one, lintegral_const, measure_univ] using hfirst V hV hzV d
    · have h0 (k : Fld V) : band z a b V d k = 0 := ite_eq_right hr
      simp only [h0, zero_mul, mul_zero, le_refl]
  calc
    (∫⁻ k, P1083.occupation U c z a b k ^ 2 ∂gffLaw U (fun _ => c)) ≤
        ∫⁻ k, 2 * ∑' m, pointFunction
          (fun V d l => band z a b V d l * visits z a b V d l) z m U c k
          ∂gffLaw U (fun _ => c) := by
      apply lintegral_mono_ae
      filter_upwards [ae_pointAddress_valid h.1 hU c hz] with k hk
      rw [occupation_eq hz]
      refine (sq_tsum_le _).trans (le_of_eq ?_)
      congr 1
      refine tsum_congr fun m => ?_
      change _ = band z a b _ _ _ * visits z a b _ _ _
      rw [visits_eq a b (valid_shift hk m)]
      simp_rw [band_shift]
      rfl
    _ = 2 * ∑' m, ∫⁻ k, pointFunction
          (fun V d l => band z a b V d l * visits z a b V d l) z m U c k
          ∂gffLaw U (fun _ => c) := by
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum fun m => ?_]
      exact (measurable_pointFunction h.1 (measurable_band_visits h.1 z a b)
        z m U c).aemeasurable
    _ ≤ 2 * ∑' m, p⁻¹ * (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z m k ∧
        pointRadius U c z m k < b} := by gcongr with m; exact hstep m
    _ ≤ 2 * (p⁻¹ * p⁻¹) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact ho U hU z hz c a b hab

#print axioms Gap1_of

end CriticalFK.P1146
