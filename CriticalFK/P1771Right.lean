import CriticalFK.P1694
import CriticalFK.P1291

/-! P1771: a label on the right side which is still on the rim at the stop of a caller lies below the right side at all earlier times. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1771
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694

/-- States and lengths. -/
theorem state_sides {x : PalmSample} {e : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x e = some c) {l : ℕ}
    (hl : l ≤ (callerTrace x.2.1 c).length) : ∃ y, mosaicState x e l = some y ∧ y.frame.lengths = P661.callerSides x.2.1 c l := by
  cases l with
  | zero =>
    refine ⟨⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩, ?_, ?_⟩
    · simp [mosaicState, hc]
    · simp [P661.callerSides, S48.callerSplit]
  | succ l =>
    have h1 : l < (callerTrace x.2.1 c).length := hl
    refine ⟨(callerTrace x.2.1 c)[l].after, ?_, ?_⟩
    · simp [mosaicState, hc, List.getElem?_eq_getElem h1]
    · simp only [P661.callerSides, List.length_cons, List.length_map, Nat.add_sub_cancel, min_eq_left hl, List.getElem?_cons_succ,
        List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some]

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- Labels which are different have no whole number between them. -/
theorem label_apart (hL : LabelFine t) {j j' : ℕ} (h : Present t a j) (h' : Present t a j') (hne : j ≠ j') (N : ℤ) : labelAt t a j - labelAt t a j' ≠ N := by
  intro hN
  have h2 := hL.pos a _ h
  have h3 := hL.pos a _ h'
  have h4 : labelAt t a j < 1 := h
  have h5 : labelAt t a j' < 1 := h'
  have h6 : (-1 : ℝ) < N := by linarith
  have h7 : (N : ℝ) < 1 := by linarith
  have h6 : -1 < N := by exact_mod_cast h6
  have h7 : N < 1 := by exact_mod_cast h7
  obtain rfl : N = 0 := by omega
  exact hne (hL.inj a j _ h (by push_cast at hN; linarith))

/-- **Finite maps**: the label is below the right side in all states up to the stop. -/
theorem fin_below (K : Site c P x m t C i e s a v b ι θ) {j : ℕ} (hk : Keeps t a (After c P x m e s a) j) (hj : j ≠ aim t a) (hR : ¬ LeftOf t a v j) :
    ∀ᶠ n in (V : Filter ℕ), ∀ ca, mosaicCaller (x n) e = some ca → ∀ l ≤ stp c P x m e s n, ∀ y, mosaicState (x n) e l = some y →
      Int.fract (labelAt (P1697.fin P x n) a j - labelAt (P1697.fin P x n) a (aim t a)) * ca.disk.filling.1 ≤ y.frame.right.length := by
  have hL := K.ctx.run.fine.extra.labels
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  obtain ⟨k, ⟨k1, k2⟩, k3⟩ := (aim_spec hL a).2.2.2 j hj hk.1
  obtain ⟨I, τ, h0, hA, hI⟩ := P1483.kid_step g hF K.ctx.node k
  have hI : Cuts x a k I := hI
  have hsize := cuts_size g K.ctx.run.fine K.ctx.node hA hI
  -- every state has the label at the depth of its place
  have slot : ∀ᶠ n in (V : Filter ℕ), ∀ ca, mosaicCaller (x n) e = some ca → ∃ (σ : F14.Side) (u : ℕ),
      (∀ ev, (requestTrace (x n) a)[I n]? = some ev → ∃ j, ev.step = .bridge σ j) ∧ ca.targetAt (x n).2.1 j = some u ∧
      ∀ l ≤ stp c P x m e s n, ∀ y, mosaicState (x n) e l = some y → ∃ (h : ℕ) (mm : ℤ), (y.frame.sideList σ)[h]? = some u ∧ h + 2 < ca.disk.filling.1 ∧
        (ca.disk.boundary.idxOf u : ℤ) = P1647.pos (P965.targetAt (x n) e) σ h + mm * ca.disk.filling.1 := by
    filter_upwards [along (P1697.kid_label K.ctx.run K.ctx.spot k1 k2 hI), hk.2 k k1 k2 I hI, along K.ctx.spot, K.stops]
      with n ⟨d, _, u, ev, _, q2, _, q4, _, _, q7, q8, q9, q10, _⟩ r2 r3 ⟨ca', z, r1⟩ ca hca
    obtain rfl : ca = d := Option.some.inj (hca.symm.trans q2)
    obtain ⟨σ, h, s1, -⟩ := kid_place q2 q4 q7 q8 q9 r2 r1.state
    refine ⟨σ, u, fun ev' h' => ?_, q10, fun l hl y hy => ?_⟩
    · rw [← P1374.trace_same r3, q4] at h'
      cases h'
      exact ⟨_, s1⟩
    · obtain ⟨σ', h, s1', s2, s3, mm, s4⟩ := kid_place q2 q4 q7 q8 q9 (hl.trans r2) hy
      have : σ' = σ := by rw [s1] at s1'; injection s1' with h1 _; exact h1.symm
      subst this
      exact ⟨h, mm, s2, s3, s4⟩
  have hright : ∀ᶠ n in (V : Filter ℕ), ∀ ev, (requestTrace (x n) a)[I n]? = some ev → ∃ j, ev.step = .bridge .right j := by
    have both : ∀ᶠ n in (V : Filter ℕ), (∀ ev, (requestTrace (x n) a)[I n]? = some ev → ∃ j, ev.step = .bridge .left j) ∨
        ∀ ev, (requestTrace (x n) a)[I n]? = some ev → ∃ j, ev.step = .bridge .right j := by
      filter_upwards [slot, K.stops] with n q ⟨ca, z, r1⟩
      obtain ⟨σ, u, h1, -⟩ := q ca r1.1
      cases σ
      · exact .inl h1
      · exact .inr h1
    rcases Ultrafilter.eventually_or.1 both with h | h
    · have h5 := (jump_side g K.ctx.node h0 hA hI .left h).2 rfl
      exact absurd ⟨k, τ, k1, k2, h0, hsize, h5⟩ hR
    · exact h
  filter_upwards [slot, hright, along hI, along (P1697.caller_ev K.ctx.run a), along K.ctx.spot, along K.marks.aim]
    with n q1 q2 ⟨ev, _, q3, _⟩ ⟨d, q4, q5, _⟩ q6 q7 ca hca l hl y hy
  obtain rfl : ca = d := Option.some.inj ((q6.symm.trans hca).symm.trans q4)
  obtain ⟨σ, u, h1, h2, h3⟩ := q1 ca hca
  obtain ⟨j1, e1⟩ := h1 ev q3
  obtain ⟨j2, e2⟩ := q2 ev q3
  have : σ = .right := by rw [e1] at e2; injection e2
  subst this
  obtain ⟨h, mm, s2, s3, s4⟩ := h3 l hl y hy
  obtain ⟨T, r1, r2⟩ := q7 _ hca
  have q5' : (0 : ℝ) < ca.disk.filling.1 := by exact_mod_cast q5
  have hT : (ca.disk.boundary.idxOf T : ℝ) = P965.targetAt (x n) e := by exact_mod_cast (P1697.target_place hca r1).1
  have h5 : (ca.disk.boundary.idxOf u : ℝ) = P965.targetAt (x n) e + 1 + h + mm * ca.disk.filling.1 := by
    simp only [P1647.pos] at s4; exact_mod_cast s4
  have h4 : (h : ℝ) + 2 < ca.disk.filling.1 := by exact_mod_cast s3
  have e3 : Int.fract (labelAt (P1697.fin P x n) a j - labelAt (P1697.fin P x n) a (aim t a)) = ((h : ℝ) + 1) / ca.disk.filling.1 := by
    change Int.fract (labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a j - labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a (aim t a)) = _
    rw [P1697.label_fin q4 h2, P1697.label_fin q4 r2, hT, h5,
      show ((P965.targetAt (x n) e : ℝ) + 1 + h + mm * ca.disk.filling.1) / ca.disk.filling.1 - (P965.targetAt (x n) e : ℝ) / ca.disk.filling.1 =
        ((h : ℝ) + 1) / ca.disk.filling.1 + mm by field_simp; ring, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one q5').2 (by linarith)⟩
  rw [e3, div_mul_cancel₀ _ q5'.ne']
  have h6 : h < y.frame.right.length := (List.getElem?_eq_some_iff.1 s2).1
  exact_mod_cast h6

/-- **Limit**: the same for the path, before the stop and at the stop. -/
theorem lim_below (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) {j : ℕ} (hk : Keeps t a (After c P x m e s a) j)
    (hj : j ≠ aim t a) (hR : ¬ LeftOf t a v j) {r : ℝ≥0} (hr : r ≤ θ) :
    Int.fract (labelAt t a j - labelAt t a (aim t a)) * tot (path v) 0 ≤ path v r 1 := by
  have hL := K.ctx.run.fine.extra.labels
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  have hP0 : ∀ n, 0 < P n := fun n => zero_lt_one.trans (K.ctx.run.big n)
  have hB := fin_below K hk hj hR
  have hper : Tendsto (fun n => (P594.diskPerimeter a (x n) : ℝ) / P n) V (𝓝 (tot (path v) 0)) := by
    have h1 := (perim_lim g K.ctx.run.fine a).mono_left V_le
    rw [K.ctx.node] at h1
    exact h1
  have hdiff := ((P1697.label_lim K.ctx.run a j).sub (P1697.label_lim K.ctx.run a (aim t a))).mono_left V_le
  have hnon := label_apart (a := a) hL hk.1 (aim_spec hL a).1 hj
  have hfr := ((continuousAt_fract (hnon _)).tendsto.comp hdiff).mul hper
  -- from states near a time to the time
  have key : ∀ (u : E2) (l : ℕ → ℕ), (∀ᶠ n in (V : Filter ℕ), l n ≤ stp c P x m e s n) →
      (∀ ε > 0, ∀ᶠ n in (V : Filter ℕ), ∀ d, finiteCaller (x n) a = some d → dist (vec (P n) (P661.callerSides (x n).2.1 d (l n))) u ≤ ε) →
      Int.fract (labelAt t a j - labelAt t a (aim t a)) * tot (path v) 0 ≤ u 1 := by
    intro u l h1 h2
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto hfr ?_
    obtain ⟨δ, hδ, ht⟩ := tail_ev K.ctx
    filter_upwards [hB, h1, h2 ε hε, along ht] with n q1 q2 q3 ⟨d, q4, q5, q6⟩
    have hT := P163.clock_pos (K.ctx.run.big n)
    have q7 : stp c P x m e s n ≤ (callerTrace (x n).2.1 d).length := by
      have h3 : (stp c P x m e s n : ℝ) / F05.peelingTime (P n) ≤ (callerTrace (x n).2.1 d).length / F05.peelingTime (P n) := by linarith
      exact_mod_cast (div_le_div_iff_of_pos_right hT).1 h3
    obtain ⟨y, y1, y2⟩ := state_sides q5 (q2.trans q7)
    have q8 := q1 d q5 _ q2 y y1
    have q9 := (coord_dist _ _ 1).trans (q3 d q4)
    rw [vec_one, ← y2] at q9
    have e1 : (P594.diskPerimeter a (x n) : ℝ) = d.disk.filling.1 := by simp [P594.diskPerimeter, q4]
    have e2 : ((y.frame.lengths.right : ℕ) : ℝ) = y.frame.right.length := rfl
    simp only [Function.comp, e1]
    rw [e2] at q9
    have q10 := div_le_div_of_nonneg_right q8 (hP0 n).le
    rw [mul_div_assoc] at q10
    linarith [(abs_le.1 q9).2]
  rcases hr.lt_or_eq with hr | rfl
  · have good : ∀ q < θ, G (path v) q = 0 → Int.fract (labelAt t a j - labelAt t a (aim t a)) * tot (path v) 0 ≤ path v q 1 := by
      intro q hq h0
      have hT : Tendsto (fun j => F05.peelingTime (P j)) V atTop := (T_atTop (p := seqData P x t H) g.scale).mono_left V_le
      have hl : Tendsto (fun n => ((⌊(q : ℝ) * F05.peelingTime (P n)⌋₊ : ℕ) : ℝ) / F05.peelingTime (P n)) V (𝓝 q) :=
        (tendsto_nat_floor_mul_div_atTop (R := ℝ) q.2).comp hT
      refine key _ (fun n => ⌊(q : ℝ) * F05.peelingTime (P n)⌋₊) ?_ fun ε hε => ?_
      · filter_upwards [hl.eventually_lt K.time (NNReal.coe_lt_coe.2 hq)] with n h1
        have hT := P163.clock_pos (K.ctx.run.big n)
        have := (div_lt_div_iff_of_pos_right hT).1 h1
        exact_mod_cast this.le
      · obtain ⟨ρ, hρ, h1⟩ := quiet_state g K.ctx.node h0 hε
        filter_upwards [along h1, Metric.tendsto_nhds.1 hl ρ hρ] with n q1 q2 d hd using q1 d hd _ q2
    have hD := ((P1291.jump_times (path v)).image ((↑) : ℝ≥0 → ℝ)).dense_compl ℝ
    have h1 : Tendsto (fun q => path v q 1) (𝓝[>] r) (𝓝 (path v r 1)) :=
      ((show Continuous fun u : E2 => u 1 by fun_prop).tendsto _).comp ((path v).cadlag.isRightContinuous r)
    refine ge_of_tendsto_of_frequently h1 (frequently_iff.2 fun {U} hU => ?_)
    obtain ⟨q', hq', hU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
    obtain ⟨q, h2, h3⟩ := hD.exists_between (NNReal.coe_lt_coe.2 (lt_min hq' hr))
    have h4 : (0 : ℝ) ≤ q := r.2.trans h3.1.le
    lift q to ℝ≥0 using h4
    have h5 : q < min q' θ := NNReal.coe_lt_coe.1 h3.2
    refine ⟨q, hU ⟨NNReal.coe_lt_coe.1 h3.1, h5.trans_le (min_le_left _ _)⟩, good q (h5.trans_le (min_le_right _ _)) ?_⟩
    by_contra h6
    exact h2 ⟨q, h6, rfl⟩
  · obtain ⟨ca, z, hs, hl⟩ := K.nodes
    have hvec := sides_lim K hw hs (hl w hw)
    have h1 := route K hw 0
    rw [add_zero] at h1
    rw [← h1]
    refine key _ (fun n => stp c P x m e s n) (.of_forall fun _ => le_rfl) fun ε hε => ?_
    obtain ⟨δ, hδ, ht⟩ := tail_ev K.ctx
    filter_upwards [Metric.tendsto_nhds.1 hvec ε hε, hs, along ht] with n q1 q2 ⟨d', q3, q4, q6⟩ d hd
    obtain rfl : d = d' := Option.some.inj (hd.symm.trans q3)
    obtain rfl : ca n = d := Option.some.inj (q2.1.symm.trans q4)
    have hT := P163.clock_pos (K.ctx.run.big n)
    have q7 : stp c P x m e s n ≤ (callerTrace (x n).2.1 (ca n)).length := by
      have h3 : (stp c P x m e s n : ℝ) / F05.peelingTime (P n) ≤ (callerTrace (x n).2.1 (ca n)).length / F05.peelingTime (P n) := by linarith
      exact_mod_cast (div_le_div_iff_of_pos_right hT).1 h3
    obtain ⟨y, y1, y2⟩ := state_sides q4 q7
    obtain rfl : z n = y := Option.some.inj (q2.state.symm.trans y1)
    rw [← y2]; exact q1.le

end
end CriticalFK.P1771
