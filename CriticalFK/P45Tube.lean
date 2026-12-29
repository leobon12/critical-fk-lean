import CriticalFK.P45High
import InteractingSLE.Stochastic.BrownianSupport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31 MoT.S04L1

lemma tube_high_probability {a R H : ℝ} (ha : 1 ≤ a)
    (hR : barrier a + 1 ≤ R) (hH : 0 ≤ H) :
    0 < brownLaw (brownGood 0 a (a+1) R ∩
      {w | H ≤ brownRho 0 a R w (a+1)}) := by
  let f : ℝ≥0 → ℝ := fun t => barrier a - barrier (a+t) - H*t
  have hf : Continuous f := by
    dsimp [f, barrier]
    fun_prop (disch := norm_num)
  have hf0 : f 0 = 0 := by simp [f]
  have hB : IsBrownianReal (fun t (w : MoT.HalfPath) => w t) brownLaw := by
    exact ⟨isPreBrownianReal_wiener, ae_of_all _ fun w => w.continuous⟩
  have hp := InteractingSLE.BrownianSupport.measure_forall_abs_sub_lt_pos hB
    measurable_eval hf hf0 (1 : ℝ≥0) (by norm_num : (0 : ℝ) < 1/2)
  refine hp.trans_le (measure_mono fun w hw => ?_)
  have hpoint : ∀ s ∈ Icc a (a+1),
      barrier s + 1/2 + H*(s-a) ≤ brownRho 0 a R w s := by
    intro s hs
    have ht : (s-a).toNNReal ≤ (1 : ℝ≥0) := by
      exact Real.toNNReal_le_iff_le_coe.mpr (by norm_num; linarith [hs.2])
    have hh := (abs_lt.mp (hw (s-a).toNNReal ht)).2
    change w (s-a).toNNReal -
      (barrier a - barrier (a + ((s-a).toNNReal : ℝ)) - H*((s-a).toNNReal : ℝ)) < 1/2 at hh
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.1)] at hh
    have he : a+(s-a) = s := by ring
    rw [he] at hh
    simp only [brownRho, zero_mul, add_zero]
    linarith
  constructor
  · intro s hs
    have hp0 : 0 ≤ H*(s-a) := mul_nonneg hH (sub_nonneg.mpr hs.1)
    linarith [hpoint s hs]
  · have hp0 := barrier_nonneg (show 0 ≤ a+1 by linarith)
    have hh := hpoint (a+1) ⟨by linarith, le_rfl⟩
    change H ≤ brownRho 0 a R w (a+1)
    linarith

end CriticalFK.P45
