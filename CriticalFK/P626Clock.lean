import CriticalFK.P626Circle
import InteractingSLE.Foundations.OrientationWinding
import Mathlib.Topology.Order.IntermediateValue

/-! The two possible clocks of an injective rooted circle map. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical Real

namespace CriticalFK.P626
open S04

theorem circleFrom_one_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleFrom 1 t = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro he
    rcases ht.2.lt_or_eq with h | h
    · left
      exact P91.circleFrom_inj norm_one ⟨ht.1, h⟩ (by simp)
        (he.trans (P91.circleFrom_zero 1).symm)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact P91.circleFrom_zero _
    · exact P91.circleFrom_one _

private theorem endpoint_ne_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc (0 : ℝ) 1)) (hi : InjOn f (Ico (0 : ℝ) 1))
    (hp : f 0 < f (1/2)) : f 0 ≠ f 1 := by
  intro he
  let y := (f 0 + f (1/2)) / 2
  have h0 : y ∈ Ioo (f 0) (f (1/2)) := by dsimp [y]; constructor <;> linarith
  have h1 : y ∈ Ioo (f 1) (f (1/2)) := he ▸ h0
  obtain ⟨u, hu, hue⟩ := intermediate_value_Ioo (a := (0 : ℝ)) (b := 1/2)
    (by norm_num) (hc.mono (Icc_subset_Icc le_rfl (by norm_num))) h0
  obtain ⟨v, hv, hve⟩ := intermediate_value_Ioo' (a := (1/2 : ℝ)) (b := 1)
    (by norm_num) (hc.mono (Icc_subset_Icc (by norm_num) le_rfl)) h1
  have huv := hi ⟨hu.1.le, by linarith [hu.2]⟩ ⟨by linarith [hv.1], hv.2⟩
    (hue.trans hve.symm)
  linarith [hu.2, hv.1]

theorem endpoint_ne_of_injOn_Ico {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc (0 : ℝ) 1)) (hi : InjOn f (Ico (0 : ℝ) 1)) :
    f 0 ≠ f 1 := by
  have hn : f 0 ≠ f (1/2) := hi.ne (by simp) (by norm_num) (by norm_num)
  rcases lt_or_gt_of_ne hn with hp | hp
  · exact endpoint_ne_pos hc hi hp
  · have h := endpoint_ne_pos hc.neg (fun x hx y hy hxy => hi hx hy (neg_injective hxy))
      (neg_lt_neg hp)
    exact fun he => h (congrArg Neg.neg he)

/-- A real lift, based at zero, of a rooted circle embedding. -/
theorem circle_lift {f : ℂ → ℂ}
    (hc : ContinuousOn f boundaryCircle) (hm : MapsTo f boundaryCircle boundaryCircle)
    (hr : f 1 = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (0 : ℝ) 1) ∧ θ 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, circleFrom 1 (θ t) = f (circleFrom 1 t) := by
  have hpath : ContinuousOn (fun t => f (circleFrom 1 t)) (Icc (0 : ℝ) 1) :=
    hc.comp (P91.continuous_circleFrom 1).continuousOn
      (fun t _ => P91.circleFrom_mem norm_one t)
  obtain ⟨L, hL, he⟩ := InteractingSLE.Orientation.exists_lift (w := 0) hpath
    (fun t _ => P91.circle_ne (hm (P91.circleFrom_mem norm_one t)))
  have hz : Complex.exp (L 0) = 1 := by
    simpa only [sub_zero, P91.circleFrom_zero, hr] using he 0 (by simp)
  have hre (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (L t).re = 0 := by
    have hn := congrArg norm (he t ht)
    rw [sub_zero, Complex.norm_exp, show ‖f (circleFrom 1 t)‖ = 1 from
      hm (P91.circleFrom_mem norm_one t)] at hn
    exact (Real.exp_eq_one_iff _).1 hn
  refine ⟨fun t => ((L t).im - (L 0).im) / (2 * π),
    ((Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const).div_const _,
    by simp, fun t ht => ?_⟩
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have hl (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ((L s).im : ℂ) * Complex.I = L s := by
    have hh := Complex.re_add_im (L s)
    simpa only [hre s hs, Complex.ofReal_zero, zero_add] using hh
  simp only [circleFrom, one_mul, mul_div_cancel₀ _ hp]
  rw [Complex.ofReal_sub, sub_mul, hl t ht, hl 0 (by simp), Complex.exp_sub, hz, div_one]
  simpa only [sub_zero, circleFrom, one_mul] using he t ht

theorem circle_lift_injective {f : ℂ → ℂ} {θ : ℝ → ℝ}
    (hi : InjOn f boundaryCircle) (hc : ContinuousOn θ (Icc (0 : ℝ) 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, circleFrom 1 (θ t) = f (circleFrom 1 t)) :
    InjOn θ (Icc (0 : ℝ) 1) := by
  have hi0 : InjOn θ (Ico (0 : ℝ) 1) := by
    intro x hx y hy hxy
    apply P91.circleFrom_inj norm_one hx hy
    apply hi (P91.circleFrom_mem norm_one x) (P91.circleFrom_mem norm_one y)
    rw [← he x ⟨hx.1, hx.2.le⟩, ← he y ⟨hy.1, hy.2.le⟩, hxy]
  have hne := endpoint_ne_of_injOn_Ico hc hi0
  intro x hx y hy hxy
  have hE : circleFrom 1 x = circleFrom 1 y := by
    apply hi (P91.circleFrom_mem norm_one x) (P91.circleFrom_mem norm_one y)
    rw [← he x hx, ← he y hy, hxy]
  by_cases hx1 : x = 1
  · subst x
    have hy1 : circleFrom 1 y = 1 := hE.symm.trans (P91.circleFrom_one 1)
    rcases (circleFrom_one_iff hy).1 hy1 with rfl | rfl
    · exact (hne hxy.symm).elim
    · rfl
  by_cases hy1 : y = 1
  · subst y
    have hx0 : circleFrom 1 x = 1 := hE.trans (P91.circleFrom_one 1)
    rcases (circleFrom_one_iff hx).1 hx0 with rfl | rfl
    · exact (hne hxy).elim
    · rfl
  exact P91.circleFrom_inj norm_one ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩ hE

theorem circleFrom_neg (t : ℝ) : circleFrom 1 (-t) = star (circleFrom 1 t) := by
  simp only [circleFrom, one_mul]
  change Complex.exp ((2 * π * (-t) : ℝ) * Complex.I) =
    (starRingEnd ℂ) (Complex.exp ((2 * π * t : ℝ) * Complex.I))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.ofReal_neg, neg_mul]

theorem circle_lift_end {f : ℂ → ℂ} {θ : ℝ → ℝ}
    (hi : InjOn f boundaryCircle) (hr : f 1 = 1)
    (hc : ContinuousOn θ (Icc (0 : ℝ) 1)) (h0 : θ 0 = 0)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, circleFrom 1 (θ t) = f (circleFrom 1 t))
    (hmono : StrictMonoOn θ (Icc (0 : ℝ) 1)) : θ 1 = 1 := by
  have hp : 0 < θ 1 := by
    rw [← h0]
    exact hmono (by simp) (by simp) zero_lt_one
  have hle : θ 1 ≤ 1 := by
    by_contra! h
    obtain ⟨t, ht, het⟩ := intermediate_value_Ioo (a := (0 : ℝ)) (b := 1)
      zero_le_one hc (show (1 : ℝ) ∈ Ioo (θ 0) (θ 1) by rw [h0]; exact ⟨zero_lt_one, h⟩)
    have hf : f (circleFrom 1 t) = f 1 := by
      rw [← he t ⟨ht.1.le, ht.2.le⟩, het, P91.circleFrom_one, hr]
    have ht1 : circleFrom 1 t = 1 := hi (P91.circleFrom_mem norm_one t) norm_one hf
    rcases (circleFrom_one_iff ⟨ht.1.le, ht.2.le⟩).1 ht1 with h | h <;> linarith [ht.1, ht.2]
  have hend : circleFrom 1 (θ 1) = 1 := by rw [he 1 (by simp), P91.circleFrom_one, hr]
  exact ((circleFrom_one_iff ⟨hp.le, hle⟩).1 hend).resolve_left hp.ne'

/-- The sign of the clock is the only possible orientation of a circle embedding. -/
theorem circle_lift_direction {f : ℂ → ℂ}
    (hc : ContinuousOn f boundaryCircle) (hm : MapsTo f boundaryCircle boundaryCircle)
    (hi : InjOn f boundaryCircle) (hr : f 1 = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (0 : ℝ) 1) ∧ θ 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, circleFrom 1 (θ t) = f (circleFrom 1 t)) ∧
      ((StrictMonoOn θ (Icc (0 : ℝ) 1) ∧ θ 1 = 1) ∨
       (StrictAntiOn θ (Icc (0 : ℝ) 1) ∧ θ 1 = -1)) := by
  obtain ⟨θ, hθ, h0, he⟩ := circle_lift hc hm hr
  refine ⟨θ, hθ, h0, he, ?_⟩
  rcases hθ.strictMonoOn_of_injOn_Icc' zero_le_one (circle_lift_injective hi hθ he) with h | h
  · exact Or.inl ⟨h, circle_lift_end hi hr hθ h0 he h⟩
  · right
    refine ⟨h, ?_⟩
    have hi' : InjOn (fun z => star (f z)) boundaryCircle :=
      fun z hz w hw heq => hi hz hw (star_injective heq)
    have he' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        circleFrom 1 (-θ t) = star (f (circleFrom 1 t)) := by
      rw [circleFrom_neg, he t ht]
    have hend := circle_lift_end hi' (by simp [hr]) hθ.neg (by simp [h0]) he'
      (fun x hx y hy hxy => neg_lt_neg (h hx hy hxy))
    change -θ 1 = 1 at hend
    linarith

end CriticalFK.P626

#print axioms CriticalFK.P626.circle_lift
#print axioms CriticalFK.P626.circle_lift_injective
#print axioms CriticalFK.P626.circle_lift_direction
