import LQGMetric.Metric.CurveNatural
import QuantumZipper.Proofs.Complex.TopoDegree

/-! Constant-speed parametrization with its continuous clock retained.
Keeping the clock is needed to preserve the winding of a rectifiable loop. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem exists_lipschitz_reparam
    {X : Type*} [EMetricSpace X] {x y : X} (γ : Path x y)
    (hpos : 0 < pathLength γ) (hfin : pathLength γ < ∞) :
    ∃ δ : Path x y, pathLength δ = pathLength γ ∧ range δ ⊆ range γ ∧
      LipschitzWith (pathLength γ).toNNReal δ ∧
      ∃ θ : C(I, I), θ 0 = 0 ∧ θ 1 = 1 ∧ ∀ t, δ (θ t) = γ t := by
  let P : ℝ → X := γ.extend
  let L : ℝ := (pathLength γ).toReal
  have hL : 0 < L := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hPc : ContinuousOn P (Icc 0 1) := γ.continuous_extend.continuousOn
  have hLf : curveLength P 0 1 ≠ ∞ := hfin.ne
  let Q := lengthParam P 0 1
  let clockFn := variationOnFromTo P (Icc 0 1) 0
  have hclockFnrange : clockFn '' Icc 0 1 = Icc 0 L :=
    variationOnFromTo_image_Icc zero_le_one hPc hLf
  have hclockFnmem (t : I) : clockFn t ∈ Icc 0 L := by
    rw [← hclockFnrange]
    exact mem_image_of_mem clockFn t.2
  have hclockFn0 : clockFn 0 = 0 := variationOnFromTo.self _ _ _
  have hclockFn1 : clockFn 1 = L := by
    dsimp [clockFn, L]
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
    rfl
  have hclockFnc : ContinuousOn clockFn (Icc 0 1) := fun t ht =>
    ((boundedVariationOn_of_curveLength_ne_top hLf).continuousWithinAt_variationOnFromTo_iff
      (by simp) ht).mpr (hPc t ht)
  have hQP (t : I) : Q (clockFn t) = γ t :=
    (lengthParam_variationOnFromTo hLf t.2).trans (Path.extend_apply γ t.2)
  have hQ0 : Q 0 = x := by
    have hh := hQP 0
    simpa only [Icc.coe_zero, hclockFn0, Path.source] using hh
  have hQ1 : Q L = y := by
    have hh := hQP 1
    simpa only [Icc.coe_one, hclockFn1, Path.target] using hh
  have hmaps (t : I) : L * (t : ℝ) ∈ Icc 0 L :=
    ⟨mul_nonneg hL.le t.2.1, mul_le_of_le_one_right hL.le t.2.2⟩
  have hlip := lipschitzOnWith_lengthParam zero_le_one hPc hLf
  have hlipI : LipschitzWith (pathLength γ).toNNReal (fun t : I => Q (L * t)) := by
    intro s t
    refine (hlip (hmaps s) (hmaps t)).trans (le_of_eq ?_)
    rw [ENNReal.coe_one, one_mul, ENNReal.coe_toNNReal hfin.ne,
      edist_dist, edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg hL.le, ENNReal.ofReal_mul hL.le, Subtype.dist_eq, Real.dist_eq,
      show ENNReal.ofReal L = pathLength γ from ENNReal.ofReal_toReal hfin.ne]
  let δ : Path x y :=
    { toFun := fun t => Q (L * t)
      continuous_toFun := hlipI.continuous
      source' := by simpa using hQ0
      target' := by simpa using hQ1 }
  let θ : C(I, I) :=
    ⟨fun t => ⟨clockFn t / L, div_nonneg (hclockFnmem t).1 hL.le,
      (div_le_one hL).mpr (hclockFnmem t).2⟩,
      (hclockFnc.comp_continuous continuous_subtype_val (fun t => t.2)).div_const L |>.subtype_mk _⟩
  refine ⟨δ, ?_, ?_, hlipI, θ, ?_, ?_, ?_⟩
  · unfold pathLength
    rw [curveLength_congr (Q := Q ∘ fun s => L * s) (fun t ht => by
      simp [δ, Path.extend_apply _ ht])]
    rw [curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one (by fun_prop)
      (fun s _ t _ hst => mul_le_mul_of_nonneg_left hst hL.le)]
    simpa only [mul_zero, mul_one, Q, L, P, pathLength] using
      curveLength_lengthParam zero_le_one hPc hLf
  · rintro _ ⟨s, rfl⟩
    have hm := hmaps s
    rw [← hclockFnrange] at hm
    obtain ⟨t, ht, he⟩ := hm
    exact ⟨⟨t, ht⟩, (hQP ⟨t, ht⟩).symm.trans (congrArg Q he)⟩
  · apply Subtype.ext
    change clockFn 0 / L = 0
    rw [hclockFn0, zero_div]
  · apply Subtype.ext
    change clockFn 1 / L = 1
    rw [hclockFn1, div_self hL.ne']
  · intro t
    change Q (L * (clockFn t / L)) = γ t
    rw [mul_div_cancel₀ _ hL.ne']
    exact hQP t

theorem loopDeg_comp_clock (γ : C(I, ℂ)) (hγ : ∀ t, γ t ≠ 0)
    (hc : γ 0 = γ 1) (θ : C(I, I)) (h0 : θ 0 = 0) (h1 : θ 1 = 1) :
    QuantumZipper.CA.Topo.loopDeg (γ.comp θ) (fun t => hγ (θ t)) =
      QuantumZipper.CA.Topo.loopDeg γ hγ := by
  obtain ⟨L, hL⟩ := QuantumZipper.CA.Topo.exists_lift_exp γ hγ
  apply QuantumZipper.CA.Topo.loopDeg_unique _ _
    (by simpa only [ContinuousMap.comp_apply, h0, h1] using hc)
    (L := fun t => L (θ t)) (L.continuous.comp θ.continuous) (fun t => hL (θ t))
  simpa only [h0, h1] using
    QuantumZipper.CA.Topo.loopDeg_eq_of_lift γ hγ hc L.continuous hL

end CriticalFK.P03
