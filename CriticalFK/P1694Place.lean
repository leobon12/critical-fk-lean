import CriticalFK.P1694Stay

/-! P1694: the positions of the labels which are still on the rim of the entry of a terminal. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

theorem bridge_other {b b' : SideLengths} {j : ℕ} : (lengthStep b (.bridge .left j) = some b' → b'.right = b.right) ∧
    (lengthStep b (.bridge .right j) = some b' → b'.left = b.left) := by
  constructor <;> intro h <;> simp only [lengthStep] at h <;> split_ifs at h <;> cases h <;> rfl

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- **The side of a jump** is the side of its steps. -/
theorem jump_side {H : ∀ j, Placement (x j)} (g : P1374.Base (seqData P x t H) ()) (hv : t a = .inr v) {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) {I : ℕ → ℕ}
    (hA : P1374.At (seqData P x t H) () a v I τ) {k : ℕ} (hI : Cuts x a k I) (σ : F14.Side)
    (hs : ∀ᶠ n in (V : Filter ℕ), ∀ ev, (requestTrace (x n) a)[I n]? = some ev → ∃ j, ev.step = .bridge σ j) :
    (path v τ 0 ≠ Function.leftLim (fun s => path v s) τ 0 ↔ σ = .left) := by
  have hτ : 0 < τ := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    exact h0 (P1697.G_zero v)
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  have hI0 : Tendsto (fun j => (I j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 τ) := P1374.at_tendsto g hv hA
  have hI1 : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / F05.peelingTime (P j)) atTop (𝓝 τ) := by
    have h1 := hI0.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT)
    rw [add_zero] at h1
    exact h1.congr fun j => by push_cast; ring
  -- the other side does not jump
  have other : ∀ q : Fin 2, (∀ᶠ n in (V : Filter ℕ), ∀ d, finiteCaller (x n) a = some d →
      vec (P n) (P661.callerSides (x n).2.1 d (I n + 1)) q = vec (P n) (P661.callerSides (x n).2.1 d (I n)) q) →
        path v τ q = Function.leftLim (fun s => path v s) τ q := by
    intro q hq
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨ρ, hρ, h1⟩ := jump_state g hv h0 hA (hI.mono fun j ⟨ev, _, h, _⟩ => ⟨ev, h⟩) (half_pos hε)
    obtain ⟨n, h1, ⟨_, d, _, hd, _⟩, h3, h4, h5⟩ := ((along h1).and ((along hI).and ((along (Metric.tendsto_nhds.1 hI0 ρ hρ)).and
      ((along (Metric.tendsto_nhds.1 hI1 ρ hρ)).and hq)))).exists
    have k1 := (coord_dist _ _ q).trans ((h1 d hd (I n) h3).1 le_rfl)
    have k2 := (coord_dist _ _ q).trans ((h1 d hd (I n + 1) h4).2 (Nat.lt_succ_self _))
    rw [h5 d hd] at k2
    rw [Real.dist_eq]
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have step : ∀ᶠ n in (V : Filter ℕ), ∀ d, finiteCaller (x n) a = some d → ∃ j, lengthStep (P661.callerSides (x n).2.1 d (I n)) (.bridge σ j) =
      some (P661.callerSides (x n).2.1 d (I n + 1)) := by
    filter_upwards [hs, along hI] with n q1 ⟨ev, d', r1, r2, _⟩ d hd
    obtain rfl : d = d' := Option.some.inj (hd.symm.trans r2)
    obtain ⟨j, hj⟩ := q1 ev r1
    have r1 : (callerTrace (x n).2.1 d)[I n]? = some ev := by
      rw [show requestTrace (x n) a = callerTrace (x n).2.1 d by simp [requestTrace, hd]] at r1; exact r1
    exact ⟨j, hj ▸ sides_step (x n).2.1 d r1⟩
  cases σ with
  | left =>
    simp only [iff_true]
    intro h1
    have h2 := other 1 (step.mono fun n h d hd => by obtain ⟨j, hj⟩ := h d hd; rw [vec_one, vec_one, bridge_other.1 hj])
    refine h0 ?_
    unfold G
    rw [left_tot _ hτ, ← h1, ← h2]
    exact sub_self _
  | right =>
    simp only [reduceCtorEq, iff_false, not_not]
    exact other 0 (step.mono fun n h d hd => by obtain ⟨j, hj⟩ := h d hd; rw [vec_zero, vec_zero, bridge_other.2 hj])

/-- The two sides of the entry at its start. -/
theorem sides_lim (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w)
    {ca : ∀ j, FanCaller (ST1.representative (x j).2.1.1.1)} {z : ∀ j, PeelState (ST1.representative (x j).2.1.1.1)}
    (hs : ∀ᶠ j in (V : Filter ℕ), Stops c P x m e s b ι j (ca j) (z j))
    (hl : Tendsto (fun j => rootAt P x j (P1291.stopped (x := (x j).2.1) (ca j) (z j))) V (𝓝 w)) :
    Tendsto (fun n => vec (P n) (z n).frame.lengths) V (𝓝 (path w 0)) := by
  have hat : ContinuousAt (fun t => path w t) 0 := by
    have hr : ContinuousWithinAt (fun t => path w t) (Ioi 0) 0 := (path w).cadlag.1 0
    have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  refine ((eval_at hat).tendsto.comp (((show Continuous fun w : S12.PrimaryNode => path w by fun_prop).tendsto w).comp hl)).congr' ?_
  filter_upwards [hs, K.target] with j q1 q2
  obtain ⟨u, q2, -⟩ := q2 _ _ q1
  change P661.sidesPath (P j) (P661.callerSides (x j).2.1 (P1291.stopped (x := (x j).2.1) (ca j) (z j))) 0 = _
  rw [P661.sidesPath_apply (K.ctx.run.big j), zero_div, Nat.floor_zero]
  have h1 : P661.callerSides (x j).2.1 (P1291.stopped (x := (x j).2.1) (ca j) (z j)) 0 = (z j).frame.lengths := by
    rw [← (P1291.stopped_trace (q1.valid K.ctx.run) q1.2.1 q2).2]; simp [P661.callerSides]
  rw [h1]; rfl

/-- **`Gap6`: positions of the labels of the entry.** -/
theorem spots (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) (hu0 : 0 < path w 0 0 + path w 0 1) {j : ℕ}
    (hk : Keeps t a (After c P x m e s a) j) : w.2.2.2.2.2.2.2.1 j = .inr (place t a v (path w 0) j) := by
  have hL := K.ctx.run.fine.extra.labels
  have M := K.marks
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  obtain ⟨ca, z, hs, hl⟩ := K.nodes
  have hl := hl w hw
  have hvec := sides_lim K hw hs hl
  have hP0 : ∀ n, 0 < P n := fun n => zero_lt_one.trans (K.ctx.run.big n)
  have hq : Tendsto (fun n => 1 / P n) V (𝓝 0) := (P1697.scale_zero K.ctx.run 1).mono_left V_le
  have c0 : Tendsto (fun n => ((z n).frame.left.length : ℝ) / P n) V (𝓝 (path w 0 0)) :=
    ((show Continuous fun u : E2 => u 0 by fun_prop).tendsto _).comp hvec
  have c1 : Tendsto (fun n => ((z n).frame.right.length : ℝ) / P n) V (𝓝 (path w 0 1)) :=
    ((show Continuous fun u : E2 => u 1 by fun_prop).tendsto _).comp hvec
  -- slots
  have data : ∀ᶠ n in (V : Filter ℕ), ∃ u T, (ca n).targetAt (x n).2.1 j = some u ∧ (ca n).target (x n).2.1 = some T ∧ (ca n).targetAt (x n).2.1 (aim t a) = some T ∧
      (z n).Valid ∧ (z n).frame.target = T ∧ (z n).pointedDisk.filling.1 = (z n).frame.left.length + (z n).frame.right.length + 2 := by
    filter_upwards [hs, along M.aim, along (P1697.caller_ev K.ctx.run a), along K.ctx.spot] with n q1 q2 ⟨d, q3, _, q5, _⟩ q6
    obtain rfl : ca n = d := Option.some.inj ((q6.symm.trans q1.1).symm.trans q3)
    obtain ⟨T, h1, h2⟩ := q2 _ q1.1
    obtain ⟨u, h3, -⟩ := P1697.all_targets (x := x n) q5 j
    obtain ⟨h4, h5⟩ := state_frame q1.1 q1.state h1
    refine ⟨u, T, h3, h1, h2, h4, h5, ?_⟩
    rw [← P656.boundary_length, (pointed_rim h4).1, P656.frameRim_length]; rfl
  -- it is enough to follow the places over P
  suffices h : ∃ q : ℕ → ℝ, Tendsto (fun n => q n / P n) V (𝓝 (path w 0 0 + gap t a v j * tot (path v) 0)) ∧
      ∀ᶠ n in (V : Filter ℕ), ∀ u, (ca n).targetAt (x n).2.1 j = some u → ((z n).pointedDisk.boundary.idxOf u : ℝ) = q n by
    obtain ⟨q, h1, h2⟩ := h
    have h3 : Tendsto (fun n => (((z n).frame.left.length : ℝ) + (z n).frame.right.length + 2) / P n) V (𝓝 (path w 0 0 + path w 0 1)) := by
      have := (c0.add c1).add (hq.const_mul 2)
      rw [mul_zero, add_zero] at this
      exact this.congr fun n => by ring
    have h4 := h1.div h3 hu0.ne'
    refine tendsto_nhds_unique (((show Continuous fun w : S12.PrimaryNode => w.2.2.2.2.2.2.2.1 j by fun_prop).tendsto w).comp hl)
      (((continuous_inr.tendsto _).comp h4).congr' ?_)
    filter_upwards [h2, data] with n q1 ⟨u, T, r1, _, _, _, _, r2⟩
    have e1 : (rootAt P x n (P1291.stopped (x := (x n).2.1) (ca n) (z n))).2.2.2.2.2.2.2.1 j =
        .inr (((z n).pointedDisk.boundary.idxOf u : ℝ) / (z n).pointedDisk.filling.1) := by
      have h : (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j = some u := r1
      simp only [rootAt, callerNode, h]; rfl
    simp only [Function.comp, Pi.div_apply]
    rw [e1, q1 u r1, r2, div_div_div_cancel_right₀ (hP0 n).ne']
    push_cast; rfl
  by_cases hi : j = aim t a
  · -- the target
    have hN : ¬ LeftOf t a v j := by
      rintro ⟨k, τ, h1, h2, -⟩
      exact (aim_spec hL a).2.2.1 k h1 (hi ▸ h2)
    have hg : gap t a v j = 0 := by unfold gap; rw [ite_eq_right hN, ← hi, sub_self, Int.fract_zero]
    refine ⟨fun n => (z n).frame.left.length + 1, ?_, ?_⟩
    · rw [hg, zero_mul]
      exact (c0.add hq).congr fun n => by ring
    · filter_upwards [data] with n ⟨u, T, r1, _, r3, r4, r5, _⟩ u' hu'
      obtain rfl : u' = T := by rw [← hi] at r3; exact Option.some.inj (hu'.symm.trans r3)
      rw [← r5, (pointed_place r4).1]; push_cast; rfl
  -- a label which passes to the child k
  obtain ⟨k, ⟨k1, k2⟩, k3⟩ := (aim_spec hL a).2.2.2 j hi hk.1
  obtain ⟨I, τ, h0, hA, hI⟩ := P1483.kid_step g hF K.ctx.node k
  have hI : Cuts x a k I := hI
  have hsize := cuts_size g K.ctx.run.fine K.ctx.node hA hI
  have slot : ∀ᶠ n in (V : Filter ℕ), ∃ (σ : F14.Side) (h : ℕ) (u : ℕ) (mm : ℤ), (∀ ev, (requestTrace (x n) a)[I n]? = some ev → ∃ j, ev.step = .bridge σ j) ∧
      (ca n).targetAt (x n).2.1 j = some u ∧ ((z n).frame.sideList σ)[h]? = some u ∧ h + 2 < (ca n).disk.filling.1 ∧
        ((ca n).disk.boundary.idxOf u : ℤ) = P1647.pos (P965.targetAt (x n) e) σ h + mm * (ca n).disk.filling.1 := by
    filter_upwards [along (P1697.kid_label K.ctx.run K.ctx.spot k1 k2 hI), hs, hk.2 k k1 k2 I hI, along K.ctx.spot]
      with n ⟨d, _, u, ev, _, q2, _, q4, _, _, q7, q8, q9, q10, _⟩ r1 r2 r3
    obtain rfl : ca n = d := Option.some.inj (r1.1.symm.trans q2)
    obtain ⟨σ, h, s1, s2, s3, mm, s4⟩ := kid_place q2 q4 q7 q8 q9 r2 r1.state
    refine ⟨σ, h, u, mm, fun ev' h' => ?_, q10, s2, s3, s4⟩
    rw [← P1374.trace_same r3, q4] at h'
    cases h'
    exact ⟨_, s1⟩
  -- labels of the caller, limits
  have lam : ∀ᶠ n in (V : Filter ℕ), ∀ u, (ca n).targetAt (x n).2.1 j = some u → 0 < (ca n).disk.filling.1 ∧
      labelAt (P1697.fin P x n) a (aim t a) - labelAt (P1697.fin P x n) a j =
        ((P965.targetAt (x n) e : ℝ) - (ca n).disk.boundary.idxOf u) / (ca n).disk.filling.1 := by
    filter_upwards [data, hs, along K.ctx.spot, along (P1697.caller_ev K.ctx.run a)] with n ⟨_, T, _, r2, r3, _⟩ q1 q2 ⟨d, q3, q4, _⟩ u hu
    have hca := q2.symm.trans q1.1
    obtain rfl : ca n = d := Option.some.inj (hca.symm.trans q3)
    have h1 : ((ca n).disk.boundary.idxOf T : ℝ) = P965.targetAt (x n) e := by exact_mod_cast (P1697.target_place q1.1 r2).1
    refine ⟨q4, ?_⟩
    change labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a (aim t a) - labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a j = _
    rw [P1697.label_fin hca r3, P1697.label_fin hca hu, h1, sub_div]
  have hper : Tendsto (fun n => ((ca n).disk.filling.1 : ℝ) / P n) V (𝓝 (tot (path v) 0)) := by
    have h1 := (perim_lim g K.ctx.run.fine a).mono_left V_le
    rw [K.ctx.node] at h1
    refine h1.congr' ?_
    filter_upwards [hs, along K.ctx.spot] with n q1 q2
    simp only [P594.diskPerimeter, q2.symm.trans q1.1, Option.map_some, Option.getD_some]
  have hdiff := ((P1697.label_lim K.ctx.run a (aim t a)).sub (P1697.label_lim K.ctx.run a j)).mono_left V_le
  have hnon : ∀ N : ℤ, labelAt t a (aim t a) - labelAt t a j ≠ N := by
    intro N hN
    have h1 := (aim_spec hL a).1
    have h2 := hL.pos a _ h1
    have h3 := hL.pos a _ hk.1
    have h4 : labelAt t a (aim t a) < 1 := h1
    have h5 : labelAt t a j < 1 := hk.1
    have h6 : (-1 : ℝ) < N := by linarith
    have h7 : (N : ℝ) < 1 := by linarith
    have h6 : -1 < N := by exact_mod_cast h6
    have h7 : N < 1 := by exact_mod_cast h7
    obtain rfl : N = 0 := by omega
    exact hi (hL.inj a j _ hk.1 (by push_cast at hN; linarith))
  -- the two sides
  have both := slot.mono fun n (h : ∃ σ : F14.Side, _) => (by
    obtain ⟨σ, h⟩ := h
    cases σ with
    | left => exact Or.inl h
    | right => exact Or.inr h : _ ∨ _)
  have left_iff : ∀ σ : F14.Side, (∀ᶠ n in (V : Filter ℕ), ∀ ev, (requestTrace (x n) a)[I n]? = some ev → ∃ j, ev.step = .bridge σ j) → (LeftOf t a v j ↔ σ = .left) := by
    intro σ hσ
    rw [← jump_side g K.ctx.node h0 hA hI σ hσ]
    constructor
    · rintro ⟨k', τ', h1, h2, h3, h4, h5⟩
      obtain rfl := k3 k' ⟨h1, h2⟩
      obtain rfl := K.ctx.run.fine.good.ties a v K.ctx.node τ' τ h3 (h4.symm.trans hsize)
      exact h5
    · exact fun h => ⟨k, τ, k1, k2, h0, hsize, h⟩
  rcases Ultrafilter.eventually_or.1 both with hσ | hσ
  · -- left
    have hLeft := (left_iff .left (hσ.mono fun n ⟨h, u, mm, h1, _⟩ => h1)).2 rfl
    have hlt : ∀ᶠ n in (V : Filter ℕ), ∃ h u : ℕ, (ca n).targetAt (x n).2.1 j = some u ∧ (z n).frame.left[h]? = some u ∧
        ((h : ℝ) + 1) / (ca n).disk.filling.1 = Int.fract (labelAt (P1697.fin P x n) a (aim t a) - labelAt (P1697.fin P x n) a j) := by
      filter_upwards [hσ, lam] with n ⟨h, u, mm, _, h2, h3, h4, h5⟩ q
      obtain ⟨q1, q2⟩ := q u h2
      refine ⟨h, u, h2, h3, ?_⟩
      have q1 : (0 : ℝ) < (ca n).disk.filling.1 := by exact_mod_cast q1
      have h5 : ((ca n).disk.boundary.idxOf u : ℝ) = P965.targetAt (x n) e - 1 - h + mm * (ca n).disk.filling.1 := by
        simp only [P1647.pos] at h5; exact_mod_cast h5
      rw [q2, h5, show ((P965.targetAt (x n) e : ℝ) - (P965.targetAt (x n) e - 1 - h + mm * (ca n).disk.filling.1)) / (ca n).disk.filling.1 =
        ((h : ℝ) + 1) / (ca n).disk.filling.1 - mm by field_simp; ring, Int.fract_sub_intCast, eq_comm, Int.fract_eq_self]
      refine ⟨by positivity, (div_lt_one q1).2 ?_⟩
      have h4 : (h : ℝ) + 2 < (ca n).disk.filling.1 := by exact_mod_cast h4
      linarith
    have hfr := ((continuousAt_fract (hnon _)).tendsto.comp hdiff)
    refine ⟨fun n => (z n).frame.left.length + 1 - Int.fract (labelAt (P1697.fin P x n) a (aim t a) - labelAt (P1697.fin P x n) a j) * (ca n).disk.filling.1, ?_, ?_⟩
    · have h1 := (c0.add hq).sub (hfr.mul hper)
      have e1 : path w 0 0 + 0 - Int.fract (labelAt t a (aim t a) - labelAt t a j) * tot (path v) 0 = path w 0 0 + gap t a v j * tot (path v) 0 := by
        unfold gap; rw [ite_eq_left hLeft]; ring
      rw [e1] at h1
      exact h1.congr fun n => by simp only [Function.comp]; ring
    · filter_upwards [hlt, data, lam] with n ⟨h, u, r1, r2, r3⟩ ⟨_, _, _, _, _, r4, _⟩ r5 u' hu'
      obtain rfl : u' = u := Option.some.inj (hu'.symm.trans r1)
      have q1 : (0 : ℝ) < (ca n).disk.filling.1 := by exact_mod_cast (r5 u' hu').1
      have h1 := (pointed_place r4).2.1 h u' r2
      have h1 : ((z n).pointedDisk.boundary.idxOf u' : ℝ) + h = (z n).frame.left.length := by exact_mod_cast h1
      rw [← r3, div_mul_cancel₀ _ q1.ne']; linarith
  · -- right
    have hRight : ¬ LeftOf t a v j := fun h => by cases (left_iff .right (hσ.mono fun n ⟨h, u, mm, h1, _⟩ => h1)).1 h
    have hlt : ∀ᶠ n in (V : Filter ℕ), ∃ h u : ℕ, (ca n).targetAt (x n).2.1 j = some u ∧ (z n).frame.right[h]? = some u ∧
        ((h : ℝ) + 1) / (ca n).disk.filling.1 = Int.fract (labelAt (P1697.fin P x n) a j - labelAt (P1697.fin P x n) a (aim t a)) := by
      filter_upwards [hσ, lam] with n ⟨h, u, mm, _, h2, h3, h4, h5⟩ q
      obtain ⟨q1, q2⟩ := q u h2
      refine ⟨h, u, h2, h3, ?_⟩
      have q1 : (0 : ℝ) < (ca n).disk.filling.1 := by exact_mod_cast q1
      have h5 : ((ca n).disk.boundary.idxOf u : ℝ) = P965.targetAt (x n) e + 1 + h + mm * (ca n).disk.filling.1 := by
        simp only [P1647.pos] at h5; exact_mod_cast h5
      rw [← neg_sub, q2, h5, show -(((P965.targetAt (x n) e : ℝ) - (P965.targetAt (x n) e + 1 + h + mm * (ca n).disk.filling.1)) / (ca n).disk.filling.1) =
        ((h : ℝ) + 1) / (ca n).disk.filling.1 + mm by field_simp; ring, Int.fract_add_intCast, eq_comm, Int.fract_eq_self]
      refine ⟨by positivity, (div_lt_one q1).2 ?_⟩
      have h4 : (h : ℝ) + 2 < (ca n).disk.filling.1 := by exact_mod_cast h4
      linarith
    have hdiff' := ((P1697.label_lim K.ctx.run a j).sub (P1697.label_lim K.ctx.run a (aim t a))).mono_left V_le
    have hfr := ((continuousAt_fract (fun h => hnon (-⌊labelAt t a j - labelAt t a (aim t a)⌋) (by push_cast; linarith))).tendsto.comp hdiff')
    refine ⟨fun n => (z n).frame.left.length + 1 + Int.fract (labelAt (P1697.fin P x n) a j - labelAt (P1697.fin P x n) a (aim t a)) * (ca n).disk.filling.1, ?_, ?_⟩
    · have h1 := (c0.add hq).add (hfr.mul hper)
      have e1 : path w 0 0 + 0 + Int.fract (labelAt t a j - labelAt t a (aim t a)) * tot (path v) 0 = path w 0 0 + gap t a v j * tot (path v) 0 := by
        unfold gap; rw [ite_eq_right hRight]; ring
      rw [e1] at h1
      exact h1.congr fun n => by simp only [Function.comp]; ring
    · filter_upwards [hlt, data, lam] with n ⟨h, u, r1, r2, r3⟩ ⟨_, _, _, _, _, r4, _⟩ r5 u' hu'
      obtain rfl : u' = u := Option.some.inj (hu'.symm.trans r1)
      have q1 : (0 : ℝ) < (ca n).disk.filling.1 := by exact_mod_cast (r5 u' hu').1
      rw [(pointed_place r4).2.2 h u' r2, ← r3, div_mul_cancel₀ _ q1.ne']; push_cast; ring

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.spots
