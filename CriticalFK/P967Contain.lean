import CriticalFK.P967Query

/-! P967: compact containment of the path of one node, uniformly in the perimeter, from the three
query statements. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

theorem constant_continuous : Continuous (fun v : EuclideanSpace ℝ (Fin 2) =>
    (GMCTilings.stepPath (d := 2) 0 fun _ => v : S12.SidePath)) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  refine GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.2 fun ε hε T => ?_
  filter_upwards [Metric.ball_mem_nhds v hε] with w hw
  refine ⟨OrderIso.refl _, fun t => by simp [hε.le], fun t _ => ?_⟩
  rw [P1162.stepPath_const, P1162.stepPath_const]
  exact (Metric.mem_ball.1 hw).le

theorem boxPaths_compact (R : ℝ) : IsCompact (boxPaths R) :=
  (isCompact_closedBall _ _).image constant_continuous

theorem route_nil {P R : ℝ} (hP : 0 < P) {b : S08.SideLengths} (hb : (b.perimeter:ℝ) ≤ R * P) :
    routePath P (b,[]) ∈ boxPaths R := by
  refine ⟨WithLp.toLp 2 ![(b.left:ℝ) / P,(b.right:ℝ) / P], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h1 : (0:ℝ) ≤ (b.left:ℝ) / P := by positivity
    have h2 : (0:ℝ) ≤ (b.right:ℝ) / P := by positivity
    have h3 : (b.left:ℝ) / P + (b.right:ℝ) / P ≤ R := by
      rw [← add_div, div_le_iff₀ hP]
      refine le_trans ?_ hb
      unfold S08.SideLengths.perimeter
      push_cast
      linarith
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  · refine GMCTilings.CadlagPath.ext (funext fun t => ?_)
    change (GMCTilings.stepPath 0 fun _ => _) t = _
    unfold routePath P661.sidesPath
    simp only [List.take_nil, S08.runLengths, Option.getD_some]
    rw [P1162.stepPath_const]
    exact (P1162.stepPath_const _ _ t).symm

theorem QueryPaths_of (h1 : RoutesTight) (h2 : WordsDominated) (h3 : SizesGood) :
    QueryPaths := by
  intro P hP hl K k a η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨M, L, h3⟩ := h3 k a (η/2) hη2
  obtain ⟨C, hC, h2⟩ := h2 k a M
  let R : ℝ := L * (|K| + 1)
  have hθ : 0 < η / 2 / (C+1) := ENNReal.div_pos hη2.ne' (by finiteness)
  obtain ⟨S, hS, h1⟩ := h1 P hP hl R L _ hθ
  refine ⟨S ∪ boxPaths R ∪ {restPath}, (hS.union (boxPaths_compact R)).union isCompact_singleton, ?_⟩
  filter_upwards [h1, hl.eventually_ge_atTop 1] with j hj hj1 n hn
  let A : Set (S08.SideLengths × List F14.Step) :=
    {r | ((r.1.perimeter:ℝ) ≤ R * P j ∧ ∀ s, r.1.perimeter ≤ L * (r.1.get s + 1)) ∧ routePath (P j) r ∉ S}
  have hA := h2 n A (η / 2 / (C+1)) fun b => by
    by_cases hb : (b.perimeter:ℝ) ≤ R * P j ∧ ∀ s, b.perimeter ≤ L * (b.get s + 1)
    · exact (measure_mono fun s hs => hs.2).trans (hj b hb.1 hb.2)
    · have : {s : S08.PeelingSequence | (b,S48.stopWord s) ∈ A} = ∅ :=
        eq_empty_of_forall_notMem fun s hs => hb hs.1
      rw [this, measure_empty]
      exact zero_le
  refine (measure_mono (t := _ ∪ _) fun x hx => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h3 n) (hA.trans ?_)).trans (ENNReal.add_halves η).le))
  · by_cases hg : SurvivorAbove x k a M ∨ ∃ t r, nodeRecord x k a = some (t,r) ∧
        (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)
    · exact Or.inl hg
    · push Not at hg
      right
      rw [mem_ofPred_eq, diskTree_path] at hx
      cases hr : nodeRecord x k a with
      | none => simp [hr] at hx
      | some q =>
        obtain ⟨t, r⟩ := q
        simp only [hr, Option.map_some, Option.getD_some, mem_union, not_or] at hx
        have g1 := (hg.2 t r hr).1
        have hsize : (r.1.perimeter:ℝ) ≤ R * P j := by
          have e1 : (r.1.perimeter:ℝ) ≤ L * (n+1) := by exact_mod_cast g1
          refine e1.trans ?_
          have e2 : (n:ℝ) + 1 ≤ (|K| + 1) * P j := by
            nlinarith [le_abs_self K, hP j]
          calc (L:ℝ) * (n+1) ≤ L * ((|K| + 1) * P j) := by gcongr
            _ = R * P j := by ring
        cases t with
        | false =>
          have h4 := record_no_target hr
          obtain ⟨b, w⟩ := r
          dsimp only at h4
          subst h4
          exact absurd (route_nil (hP j) hsize) hx.1.2
        | true => exact ⟨hg.1, r, ⟨⟨hsize, (hg.2 true r hr).2 rfl⟩, hx.1.1⟩, hr⟩
  · calc C * (η / 2 / (C+1)) ≤ (C+1) * (η / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = η / 2 := ENNReal.mul_div_cancel (by positivity) (by finiteness)

end CriticalFK.P967
