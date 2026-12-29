import CriticalFK.P05BoundaryDisk
import CriticalFK.P05CeilingBasic
import CriticalFK.S32StatementsCircles

noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint

namespace CriticalFK.P05

/-- Strict critical ceilings on real compacts exhaust probability one.
The dimension-one first-crossing estimate is proved at slope √2. Exact
increment-law transfer and raw-circle continuity supply the disk version,
so no additional named-statement hypotheses are needed. -/
theorem D1_Ceilings_of : CriticalFK.S32.D1_Ceilings := by
  intro z r hr K hK hKD
  let U := S01.diskWindow z r
  let Kc : Set ℂ := (fun x : ℝ => (x : ℂ)) '' K
  have hKc : IsCompact Kc := hK.image Complex.continuous_ofReal
  have hline : ∀ x ∈ Kc, x.im = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rfl
  have hKcU : Kc ⊆ points U := by
    rintro _ ⟨x, hx, rfl⟩
    have hi := hKD hx
    change z - r < x ∧ x < z + r at hi
    change dist (x : ℂ) (z : ℂ) < r
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hU : Bornology.IsBounded (points U) := isBounded_ball
  obtain ⟨e, he, hballs⟩ := compact_circle_collar U hKc hKcU
  have hb := Boundary.bounded_window_ceiling U hU hKc hline he hballs
  letI : IsProbabilityMeasure (S01.diskLaw z r) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_isBounded hU) locallyIntegrableOn_zero
  let X : Kc × Ioo (0 : ℝ) e → Fld U → ℝ := fun p g =>
    quantumCircle g p.1 p.2 - Boundary.slope * Real.log (1 / (p.2 : ℝ))
  have hb' : ∀ᵐ g ∂S01.diskLaw z r, ∃ C : ℝ, ∀ p, X p g ≤ C := by
    filter_upwards [hb] with g hg
    obtain ⟨C, hC⟩ := hg
    exact ⟨C, fun p => hC _ p.1.2 _ p.2.2⟩
  have hlim : Tendsto (fun C : ℝ => S01.diskLaw z r
      {g | ∀ x ∈ Kc, ∀ ε ∈ Ioo (0 : ℝ) e,
        quantumCircle g x ε - Boundary.slope * Real.log (1 / ε) ≤ C})
      atTop (𝓝 1) := by
    simpa only [X, Prod.forall, Subtype.forall] using tendsto_ceiling_probability X hb'
  obtain ⟨t, ht⟩ := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
    (gt_mem_nhds (show 0 < e / 2 from half_pos he.1)) |>.exists
  let t₀ := max 1 t
  have hexp : Real.exp (-t₀) < e / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right 1 t))).trans_lt ht
  have hsmall : ∀ s ≥ t₀, Real.exp (-s) ∈ Ioo (0 : ℝ) e := by
    intro s hs
    refine ⟨Real.exp_pos _, ?_⟩
    exact ((Real.exp_le_exp.mpr (neg_le_neg hs)).trans_lt hexp).trans
      (by linarith [he.1])
  refine ⟨t₀, ⟨hr, hK, hKD, le_max_left _ _, ?_⟩, ?_⟩
  · intro x hx
    exact (closedBall_subset_closedBall (by linarith : 2 * Real.exp (-t₀) ≤ e)).trans
      (hballs (x : ℂ) (mem_image_of_mem _ hx))
  · have hshift : Tendsto (fun b : ℝ => b - 1) atTop atTop := by
      refine tendsto_atTop.2 fun a => ?_
      filter_upwards [eventually_ge_atTop (a + 1)] with b hb
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim.comp hshift)
      tendsto_const_nhds ?_ ?_
    · intro b
      apply measure_mono
      intro g hg x hx s hs
      have hg' := hg (x : ℂ) (mem_image_of_mem _ hx) (Real.exp (-s)) (hsmall s hs)
      have heq : Real.log (1 / Real.exp (-s)) = s := by
        rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      simp only [heq] at hg'
      change quantumCircle g (x : ℂ) (Real.exp (-s)) < Boundary.slope * s + b
      linarith
    · intro b
      exact prob_le_one

end CriticalFK.P05
