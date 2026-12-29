import CriticalFK.P541Code
import CriticalFK.P542Tests
import CriticalFK.P1383Main

/-! P1386: the length profiles of the tests with bounded support determine the rectangle readings, up to a small change of
the size; so charts with the profiles of the round sphere have the directional readings of the round sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1386
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P541 CriticalFK.P703

/-- Extremal length of one test in one chart. -/
def val (f : ST1.Sphere ≃ₜ ST1.Sphere) (q k : ℕ) : ℝ≥0∞ :=
  extremalLength (X := ST2.Sphere) roundArea (testFamily f q k)

/-- One test between two rectangles, with every buffer on one side, and with bounded support. -/
theorem exists_test (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r r' L L' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hL' : 0 < L') (hLL : r' * L' < r * L) :
    ∃ q : ℕ, (∃ n : ℕ, testSupport q ⊆ Metric.closedBall 0 n) ∧
      (∀ k (f : ST1.Sphere ≃ₜ ST1.Sphere), val f q k ≤ S16.imageEL f (S16.rectangleFamily x r L v)) ∧
      ∃ k, ∀ f : ST1.Sphere ≃ₜ ST1.Sphere, S16.imageEL f (S16.rectangleFamily x r' L' v) ≤ val f q k := by
  have hr' : 0 < r' := hr.trans hrr
  have hL : 0 < L := by
    by_contra h
    have := mul_pos hr' hL'
    nlinarith
  obtain ⟨c₀, c₁, cU, k, ⟨h₀, h₁, hU⟩, h₀', h₁', hU'⟩ := exists_regions x hv (r := r)
    (L := L) (l := r' * L' / (2 * r)) (c := r' / (2 * r)) hr hL
    (by rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith)
    (by rw [div_lt_div_iff₀ two_pos (by positivity)]; linarith)
  refine ⟨Encodable.encode (([c₀, c₁], cU, []) : TestCode), ?_, ?_, k, fun f => outer_le hv hr hr' hL' h₀' h₁' hU' f⟩
  · have hb : Bornology.IsBounded (box x r v (-L) L (r' / (2 * r))) := (isCompact_box x hr hv _ _ _).isBounded
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨n, (iInter_subset _ k).trans ?_⟩
    rw [tests_two]
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro w hw
    obtain ⟨w', hw', e⟩ := hU' hw
    obtain rfl : w' = w := OnePoint.coe_injective e
    exact Metric.closedBall_subset_closedBall hn (hR ⟨hw'.1.le, hw'.2.1.le, hw'.2.2.le⟩)
  · intro k f
    have hf : S16.imageEL f (S16.rectangleFamily x r L v) =
      extremalLength (X := ST2.Sphere) roundArea (S16.mappedFamily f (S16.rectangleFamily x r L v)) := EL_metric _ _
    rw [hf]
    refine P30.extremalLength_anti _ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    change (tests _ k).Accepts _
    have e : (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp
        ((⟨f, f.continuous⟩ : C(ST2.Sphere, ST2.Sphere)).comp γ) = γ := by
      ext t; exact f.symm_apply_apply _
    rw [e, tests_two]
    exact inner_accepts hv hr hL h₀ h₁ hU k hγ

/-- The lower length profile of a test. -/
def low (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) (q : ℕ) : ℝ≥0∞ := ⨆ k, liminf (fun j => val (f j) q k) atTop

/-- The value on the round sphere. -/
def round (q : ℕ) : ℝ≥0∞ := ⨆ k, val (Homeomorph.refl _) q k

/-- All tests with bounded support have the values of the round sphere. -/
def IsRound (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) : Prop :=
  ∀ q, (∃ n : ℕ, testSupport q ⊆ Metric.closedBall 0 n) → low f q = round q

def Conv (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) : Prop := ∀ q k, ∃ c, Tendsto (fun j => val (f j) q k) atTop (𝓝 c)

variable {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere}

/-- The upper limits of the rectangle readings, against those of the round sphere. -/
theorem rect_le (hc : Conv f) (hf : IsRound f) (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r r' L L' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hL' : 0 < L') (hLL : r' * L' < r * L) :
    limsup (fun j => S16.imageEL (f j) (S16.rectangleFamily x r' L' v)) atTop ≤
      S16.imageEL (Homeomorph.refl _) (S16.rectangleFamily x r L v) := by
  obtain ⟨q, hq, h1, k, h2⟩ := exists_test x hv hr hrr hL' hLL
  obtain ⟨c, hk⟩ := hc q k
  calc _ ≤ limsup (fun j => val (f j) q k) atTop := limsup_le_limsup (Eventually.of_forall fun j => h2 (f j))
    _ = liminf (fun j => val (f j) q k) atTop := hk.limsup_eq.trans hk.liminf_eq.symm
    _ ≤ low f q := le_iSup (fun k => liminf (fun j => val (f j) q k) atTop) k
    _ = round q := hf q hq
    _ ≤ _ := iSup_le fun k => h1 k _

theorem le_rect (hc : Conv f) (hf : IsRound f) (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r r' L L' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hL' : 0 < L') (hLL : r' * L' < r * L) :
    S16.imageEL (Homeomorph.refl _) (S16.rectangleFamily x r' L' v) ≤
      limsup (fun j => S16.imageEL (f j) (S16.rectangleFamily x r L v)) atTop := by
  obtain ⟨q, hq, h1, k, h2⟩ := exists_test x hv hr hrr hL' hLL
  calc _ ≤ val (Homeomorph.refl _) q k := h2 _
    _ ≤ round q := le_iSup (fun k => val (Homeomorph.refl _) q k) k
    _ = low f q := (hf q hq).symm
    _ ≤ _ := iSup_le fun k => by
      obtain ⟨c, hk⟩ := hc q k
      rw [hk.liminf_eq, ← hk.limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun j => h1 k (f j))

end CriticalFK.P1386
