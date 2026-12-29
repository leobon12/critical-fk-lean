import CriticalFK.P1712Homotopy
import CriticalFK.P481Label
import CriticalFK.P1700Plan

/-! P1712: `P1700.Gap3` (`TurnDirect`). The angle between the labels of two regular disks is a continuous function on the circle. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CriticalFK.P1712
open CriticalFK.S04 P91

/-- A continuous function of the label with equal values at 0 and 1 is a continuous function on the circle. -/
theorem descend {ν : Measure ℂ} {x : ℂ} (H : CircleLength ν 1) (hx : x ∈ boundaryCircle) {f : ℝ → ℝ} (hf : Continuous f)
    (h01 : f 0 = f 1) : ∃ b : C(ℂ, ℝ), ∀ t ∈ Icc (0:ℝ) 1, b (boundaryLabel ν x t) = f t := by
  have h1 := zero_lt_one (α := ℝ)
  let S : Set ℂ := Metric.sphere (0:ℂ) 1
  let q : Icc (0:ℝ) 1 → S := fun t => ⟨boundaryLabel ν x t, mem_sphere_zero_iff_norm.2 (label_mem ν hx t)⟩
  have hq : Continuous q := ((label_cont h1 H hx).comp continuous_subtype_val).subtype_mk _
  have sq : Function.Surjective q := fun z => by
    have hz : z.1 ∈ boundaryCircle := mem_sphere_zero_iff_norm.1 z.2
    have ht := turn_mem x z.1
    exact ⟨⟨_, cdf_mem h1 H ⟨ht.1, ht.2.le⟩⟩, Subtype.ext (label_cdf_turn h1 H hx hz)⟩
  let g : S → ℝ := fun z => f (cdf ν 1 x (turn x z.1))
  have hg : ∀ t, g (q t) = f t := by
    rintro ⟨t, ht⟩
    change f (cdf ν 1 x (turn x (boundaryLabel ν x t))) = f t
    rcases ht.2.lt_or_eq with h | h
    · rw [turn_label h1 H hx ⟨ht.1, h⟩]
    · have e := label_add_one ν x 0
      rw [zero_add] at e
      rw [h, e, turn_label h1 H hx ⟨le_rfl, h1⟩, h01]
  have cg : Continuous g := (hq.isClosedMap.isQuotientMap hq sq).continuous_iff.2 (by
    have : g ∘ q = fun t => f t.1 := funext hg
    rw [this]; exact hf.comp continuous_subtype_val)
  obtain ⟨b, hb⟩ := ContinuousMap.exists_restrict_eq (Metric.isClosed_sphere (x := (0:ℂ)) (ε := 1)) (⟨g, cg⟩ : C(S, ℝ))
  exact ⟨b, fun t ht => (DFunLike.congr_fun hb (q ⟨t, ht⟩)).trans (hg ⟨t, ht⟩)⟩

/-- **The goal.** -/
theorem Gap3_of : CriticalFK.P1700.Gap3 := by
  intro y y' hy hy' G k hG hk
  have hx : y.1.2 ∈ boundaryCircle := mem_sphere_zero_iff_norm.1 hy.1
  have hx' : y'.1.2 ∈ boundaryCircle := mem_sphere_zero_iff_norm.1 hy'.1
  obtain ⟨l, cl, l0, l1, -, -, hl⟩ := P481.label_clock hy.2.1 hx
  obtain ⟨l', cl', l0', l1', -, -, hl'⟩ := P481.label_clock hy'.2.1 hx'
  let β := turn y.1.2 y'.1.2
  obtain ⟨b, hb⟩ := descend hy.2.1 hx (f := fun t => 2 * Real.pi * (β + l' t - l t)) (by fun_prop) (by simp [l0, l1, l0', l1'])
  refine (homotopic_of_angle k (fun p => ?_) b fun z hz => ?_).symm
  · constructor
    · rintro ⟨w, hw, e⟩
      obtain ⟨u, hu⟩ := G.surjective ⟨w, hw⟩
      have h1 := hk u
      rw [hu] at h1
      rw [← k.injective (h1.trans e)]
      exact ⟨u.1, u.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [hk ⟨w, hw⟩]
      exact ⟨_, (G ⟨w, hw⟩).2, rfl⟩
  · have ht := turn_mem y.1.2 z
    have hT := cdf_mem (x := y.1.2) one_pos hy.2.1 ⟨ht.1, ht.2.le⟩
    have e : y.label (cdf y.length 1 y.1.2 (turn y.1.2 z)) = z := label_cdf_turn one_pos hy.2.1 hx hz
    set t := cdf y.length 1 y.1.2 (turn y.1.2 z)
    have hw : z ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have h2 : b z = 2 * Real.pi * (β + l' t - l t) := by rw [← hb t hT]; exact congrArg b e.symm
    have h3 : z = circleFrom y.1.2 (l t) := e.symm.trans (hl t hT)
    have h4 : y'.label t = circleFrom y'.1.2 (l' t) := hl' t hT
    have h5 : circleFrom y.1.2 β = y'.1.2 := circleFrom_turn hx hx'
    rw [hk ⟨z, hw⟩, hG t ⟨z, hw⟩ e.symm, h4, h2]
    congr 1
    rw [← h5]
    conv_rhs => rw [h3]
    simp only [circleFrom]
    rw [mul_assoc y.1.2, mul_assoc y.1.2, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast; ring

end CriticalFK.P1712
#print axioms CriticalFK.P1712.Gap3_of
