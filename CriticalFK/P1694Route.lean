import CriticalFK.P1694Site
import CriticalFK.P1311Marks
import CriticalFK.P1291Marks

/-! P1694: the route of the entry of a terminal is the route of its caller from the stop on. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

theorem eval_at {w : S12.SidePath} {u : ℝ≥0} (h : ContinuousAt (fun r => w r) u) : ContinuousAt (fun w : S12.SidePath => w u) w :=
  tendsto_of_seq_tendsto fun _ hw => P661.tendsto_eval hw h

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- The entry has a target from some index on. -/
theorem Site.target (K : Site c P x m t C i e s a v b ι θ) : ∀ᶠ j in (V : Filter ℕ), ∀ ca z, Stops c P x m e s b ι j ca z →
    ∃ u, (P1291.stopped (x := (x j).2.1) ca z).target (x j).2.1 = some u ∧ ca.target (x j).2.1 = some u := by
  obtain ⟨δ, hδ, ht⟩ := tail_ev K.ctx
  filter_upwards [along ht] with j ⟨d, _, hd, hle⟩ ca z hs
  have hda : d = ca := Option.some.inj (hd.symm.trans hs.1)
  rw [hda] at hle
  have hP := P163.clock_pos (K.ctx.run.big j)
  have h0 : ca.target (x j).2.1 ≠ none := fun h => by
    have h1 : callerTrace (x j).2.1 ca = [] := by simp [callerTrace, h]
    rw [h1, List.length_nil, Nat.cast_zero, zero_div] at hle
    have : 0 ≤ (stp c P x m e s j : ℝ) / F05.peelingTime (P j) := by positivity
    linarith
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h0
  exact ⟨u, ((P1579.stopped_all (hs.valid K.ctx.run) hs.2.1).1 h0).trans hu, hu⟩

theorem Site.shift (K : Site c P x m t C i e s a v b ι θ) (u : ℝ≥0) :
    Tendsto (fun j => ((stp c P x m e s j + ⌊u / P163.clockMesh (P j)⌋₊ : ℕ) : ℝ) / F05.peelingTime (P j)) V (𝓝 (θ + u : ℝ≥0)) := by
  obtain ⟨H, g, -⟩ := K.ctx.run.base
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  have h1 := ((tendsto_nat_floor_mul_div_atTop u.2).comp hT).mono_left V_le
  rw [NNReal.coe_add]
  refine (K.time.add h1).congr fun j => ?_
  have hP := P163.clock_pos (K.ctx.run.big j)
  have hm : (P163.clockMesh (P j) : ℝ) = 1 / F05.peelingTime (P j) := Real.coe_toNNReal _ (by positivity)
  have h2 : ⌊u / P163.clockMesh (P j)⌋₊ = ⌊(u : ℝ) * F05.peelingTime (P j)⌋₊ := by
    have h3 : ((u / P163.clockMesh (P j) : ℝ≥0) : ℝ) = (u : ℝ) * F05.peelingTime (P j) := by rw [NNReal.coe_div, hm, div_div_eq_mul_div, div_one]
    rw [← h3]
    refine (Nat.floor_eq_iff (zero_le (a := u / P163.clockMesh (P j)))).2 ⟨?_, ?_⟩
    · exact NNReal.coe_le_coe.1 (by rw [NNReal.coe_natCast, h3]; exact Nat.floor_le (by positivity))
    · exact NNReal.coe_lt_coe.1 (by push_cast; rw [← NNReal.coe_div, h3]; exact Nat.lt_floor_add_one _)
  rw [h2, Nat.cast_add, add_div]; rfl

/-- **`Gap1`.** -/
theorem route (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) (u : ℝ≥0) : path w u = path v (θ + u) := by
  obtain ⟨H, g, -⟩ := K.ctx.run.base
  obtain ⟨ca, z, hs, hl⟩ := K.nodes
  have hl := ((show Continuous fun w : S12.PrimaryNode => path w by fun_prop).tendsto w).comp (hl w hw)
  -- times without jumps
  have good : ∀ r, ContinuousAt (fun r => path w r) r → G (path v) (θ + r) = 0 → path w r = path v (θ + r) := by
    intro r h1 h2
    refine tendsto_nhds_unique ((eval_at h1).tendsto.comp hl) (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨ρ, hρ, h3⟩ := quiet_state g K.ctx.node h2 (half_pos hε)
    filter_upwards [along h3, hs, K.target, along K.ctx.spot, Metric.tendsto_nhds.1 (K.shift r) ρ hρ] with j q1 q2 q3 q4 q5
    obtain ⟨u, q3, -⟩ := q3 _ _ q2
    have h4 : path (rootAt P x j (P1291.stopped (x := (x j).2.1) (ca j) (z j))) r =
        vec (P j) (P661.callerSides (x j).2.1 (ca j) (stp c P x m e s j + ⌊r / P163.clockMesh (P j)⌋₊)) := by
      change P661.sidesPath (P j) (P661.callerSides (x j).2.1 (P1291.stopped (x := (x j).2.1) (ca j) (z j))) r = _
      rw [P661.sidesPath_apply (K.ctx.run.big j), P1291.stopped_sides (q2.valid K.ctx.run) q2.2.1 q3]; rfl
    rw [Function.comp, Function.comp, h4]
    exact (q1 _ (q4.symm.trans q2.1) _ q5).trans_lt (half_lt_self hε)
  have hB : ({r | ¬ ContinuousAt (fun r => path w r) r} ∪ {r | G (path v) (θ + r) ≠ 0}).Countable :=
    (P1311.jumps_countable (path w)).union ((P1291.jump_times (path v)).preimage (add_right_injective θ))
  have hR := (hB.image ((↑) : ℝ≥0 → ℝ)).dense_compl ℝ
  have hf : ∃ᶠ r in 𝓝[>] u, (path w r, path v (θ + r)) ∈ diagonal E2 := by
    refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨q, hq, hU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
    obtain ⟨r, h1, h2⟩ := hR.exists_between (NNReal.coe_lt_coe.2 hq)
    have h3 : (0 : ℝ) ≤ r := u.2.trans h2.1.le
    lift r to ℝ≥0 using h3
    have h4 : r ∉ {r | ¬ ContinuousAt (fun r => path w r) r} ∪ {r | G (path v) (θ + r) ≠ 0} := fun h => h1 ⟨r, h, rfl⟩
    rw [mem_union, not_or] at h4
    exact ⟨r, hU ⟨NNReal.coe_lt_coe.1 h2.1, NNReal.coe_lt_coe.1 h2.2⟩, good r (not_not.1 h4.1) (not_not.1 h4.2)⟩
  have r1 : Tendsto (fun r => path w r) (𝓝[>] u) (𝓝 (path w u)) := (path w).cadlag.isRightContinuous u
  have r2 : Tendsto (fun r => path v (θ + r)) (𝓝[>] u) (𝓝 (path v (θ + u))) := by
    refine Tendsto.comp ((path v).cadlag.isRightContinuous (θ + u)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using add_lt_add_right hr θ
  exact isClosed_diagonal.mem_of_frequently_of_tendsto hf (r1.prodMk_nhds r2)

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.route
