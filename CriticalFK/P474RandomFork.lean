import CriticalFK.P474RandomTargets

/-! The capacity-time fork statement for arbitrary random lists of marks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

def ForkAtMarks (c : ℝ) (e : ℂ × ℂ × ℂ) (J : Fld dWin) : Prop :=
  let d := geometricMarks e.1 e.2.1
  let g := S44.geo c e.1 e.2.1 J
  ∃ n ch, S05.rawCut 2 d g n = some ch ∧ ch.positive = false ∧
    S44.Free (S44.signedExploration c e.1 e.2.1 J) ch.time ∧
    ∃ t, S44.SameUntil e.1 e.2.1 e.2.2 g (S44.geo c e.1 e.2.2 J) ch.time t ∧
      S44.Continues c J e.1 e.2.2 (S44.geo c e.1 e.2.2 J) t ch.chart
        (S05.incomingPrime d g ch) (S05.primePreimage ch.chart e.2.2)

theorem fork_on_random_marks (hf : S44.Q13_fork)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) {marks : Ω → ℂ × ℂ × ℂ} (hm : Measurable marks)
    (hg : ∀ᵐ ω ∂μ, S44.GoodMarks (marks ω).1 (marks ω).2.1 ∧
      S44.GoodMarks (marks ω).1 (marks ω).2.2) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), (marks w.1).2.1 ≠ (marks w.1).2.2 →
      ForkAtMarks c (marks w.1) w.2 := by
  have := field_prob c
  have H := ae_twoTargets_pullback μ c hm (P := ForkAtMarks c)
    (fun ν hν => hf c ν hν)
  filter_upwards [H, Measure.quasiMeasurePreserving_fst.ae hg] with w hw hgw hne
  exact hw ⟨hgw.1, hgw.2, hne⟩

theorem fork_on_random_list (hf : S44.Q13_fork)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) {X : Ω → ℂ} {Y : Ω → ℕ → ℂ}
    (hx : Measurable X) (hy : Measurable Y)
    (hg : ∀ᵐ ω ∂μ, ∀ n, S44.GoodMarks (X ω) (Y ω n)) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), ∀ i j, Y w.1 i ≠ Y w.1 j →
      ForkAtMarks c (X w.1, Y w.1 i, Y w.1 j) w.2 := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  exact fork_on_random_marks hf μ c (marks := fun ω => (X ω, Y ω i, Y ω j))
    (hx.prodMk (((measurable_pi_apply i).comp hy).prodMk
      ((measurable_pi_apply j).comp hy))) (hg.mono fun _ hw => ⟨hw i, hw j⟩)

end CriticalFK.P474
