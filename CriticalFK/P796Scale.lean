import CriticalFK.P796Refresh
import CriticalFK.S49Statements3

/-! P796: homogeneity of the weighted perimeter law, from a map which preserves the cut law and
adds `log s` to the fields of both sides. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P796
open S49

/-- Indicator of a set of lengths. -/
def ind (A : Set ℝ) (l : ℝ) : ℝ≥0∞ := A.indicator (fun _ => 1) l

theorem measurable_ind {A : Set ℝ} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator hA

/-- The weighted mass of a set of perimeters. -/
def pairMass (J : Measure (Rec deletedPlane)) (A : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ r, ind A (plen r.core) * (weight r.rim.core * weight r.core) ∂J

theorem measurable_core {W : Window} : Measurable (fun r : Rec W => r.core) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

theorem measurable_rimCore : Measurable Rim.core :=
  ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)

theorem measurable_sideCore {W : Window} : Measurable (fun r : Rec W => r.rim.core) :=
  measurable_rimCore.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))

theorem pairMass_scale (hI : S49.E3_inversion) (hM : S49.E1_marks) (hG : S49.E1_gauge)
    {J : Measure (Rec deletedPlane)} (H : SphereCut J) (hF : InsideFree J)
    (hgood : ∀ᵐ r ∂J, 0 < plen r.core ∧ plen r.rim.core = plen r.core)
    {s : ℝ} (hs : 0 < s) {T : Rec deletedPlane → Rec deletedPlane} (hT : Measurable T)
    (hJ : J.map T = J)
    (hside : ∀ᵐ r ∂J, (T r).rim.core = (shift r.rim.core.1 (Real.log s), r.rim.core.2) ∧
      (T r).core = (shift r.core.1 (Real.log s), r.core.2))
    {A : Set ℝ} (hA : MeasurableSet A) :
    pairMass J A = (ENNReal.ofReal (s ^ 2))⁻¹ * (ENNReal.ofReal (s ^ 2))⁻¹ *
      pairMass J ((fun l => s * l) ⁻¹' A) := by
  set k : ℝ≥0∞ := (ENNReal.ofReal (s ^ 2))⁻¹ with hk
  let w' : Core → ℝ≥0∞ := fun I => weight (shift I.1 (Real.log s), I.2)
  let χ : ℝ → ℝ≥0∞ := fun l => ind A (s * l)
  have mw : Measurable weight := measurable_weight hM
  have mw' : Measurable w' := mw.comp
    (((P230.measurable_shift_const _).comp measurable_fst).prodMk measurable_snd)
  have mχ : Measurable χ := (measurable_ind hA).comp (measurable_id.const_mul s)
  have mχp : Measurable fun I : Core => χ (plen I) := mχ.comp measurable_plen
  -- one use of the free inside
  have refr (F : Core → ℝ≥0∞) (mF : Measurable F) :
      ∫⁻ r, F r.rim.core * w' r.core ∂J = ∫⁻ r, F r.rim.core * (weight r.core * k) ∂J := by
    refine (hF (fun O => F O.core) w' (mF.comp measurable_rimCore) mw').trans ?_
    apply lintegral_congr_ae
    filter_upwards [hgood] with r hr
    exact congrArg (F r.rim.core * ·) (refresh_weight hM hG hs hr.1)
  calc
    pairMass J A = ∫⁻ r, ind A (plen (T r).core) *
        (weight (T r).rim.core * weight (T r).core) ∂J := by
      have hm : Measurable fun r : Rec deletedPlane =>
          ind A (plen r.core) * (weight r.rim.core * weight r.core) :=
        ((measurable_ind hA).comp (measurable_plen.comp measurable_core)).mul
          ((mw.comp measurable_sideCore).mul (mw.comp measurable_core))
      have h := lintegral_map (μ := J) hm hT
      rw [hJ] at h
      exact h
    _ = ∫⁻ r, (χ (plen r.rim.core) * w' r.rim.core) * w' r.core ∂J := by
      apply lintegral_congr_ae
      filter_upwards [hgood, hside] with r hr ht
      rw [ht.1, ht.2, plen_shift, Real.exp_log hs, ← hr.2, mul_assoc]
    _ = ∫⁻ r, (χ (plen r.rim.core) * w' r.rim.core) * (weight r.core * k) ∂J :=
      refr (fun I => χ (plen I) * w' I) (mχp.mul mw')
    _ = ∫⁻ r, (χ (plen r.core) * w' r.core) * (weight r.rim.core * k) ∂J :=
      hI J H (fun p => (χ (plen p.1) * w' p.1) * (weight p.2 * k))
        (((mχp.mul mw').comp measurable_fst).mul ((mw.comp measurable_snd).mul_const k))
    _ = ∫⁻ r, (χ (plen r.rim.core) * (weight r.rim.core * k)) * w' r.core ∂J := by
      apply lintegral_congr_ae
      filter_upwards [hgood] with r hr
      rw [hr.2]; ring
    _ = ∫⁻ r, (χ (plen r.rim.core) * (weight r.rim.core * k)) * (weight r.core * k) ∂J :=
      refr (fun I => χ (plen I) * (weight I * k)) (mχp.mul (mw.mul_const k))
    _ = ∫⁻ r, k * k * (χ (plen r.core) * (weight r.rim.core * weight r.core)) ∂J := by
      apply lintegral_congr_ae
      filter_upwards [hgood] with r hr
      rw [hr.2]; ring
    _ = _ := lintegral_const_mul _ ((mχp.comp measurable_core).mul
        ((mw.comp measurable_sideCore).mul (mw.comp measurable_core)))

end CriticalFK.P796
