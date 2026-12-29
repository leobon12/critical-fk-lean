import CriticalFK.P1771Path
import CriticalFK.P1694

/-! P1771: the children of a node of the limit tree of a run and the jumps of its path: sizes, signs, times. The later children of a stopped caller. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1771
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1624

theorem perim_node (n : Unit ⊕ S12.PrimaryNode) (h : n.isRight = true) : nodePerimeter n = P594.perimOf n := by
  cases n with
  | inl u => cases h
  | inr v => rfl

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {a : S12.Address} {v : S12.PrimaryNode}

theorem step_positive {k : ℕ} (y : FiniteSample k) (d : FanCaller (ST1.representative y.1.1)) (e : PeelEvent (ST1.representative y.1.1)) :
    (detachedCaller y d e).positive = isFace e.step := by
  unfold detachedCaller
  cases e.step with
  | face _ _ => rfl
  | bridge _ _ =>
    dsimp only
    split_ifs <;> rfl

/-- **The sign of a child is the sign of its jump.** -/
theorem kid_sign (r : Run c P x m t C) {H : ∀ j, Placement (x j)} (g : P1374.Base (seqData P x t H) ()) (hv : t a = .inr v) {k : ℕ} {I : ℕ → ℕ} {τ : ℝ≥0}
    (hA : P1374.At (seqData P x t H) () a v I τ) (hk : Cuts x a k I) (h0 : G (path v) τ ≠ 0) : nodePositive (t (P873.child a k)) ↔ 0 < G (path v) τ := by
  obtain ⟨w, hw, -⟩ := r.fine.good.node (P873.child a k)
  let f : Unit ⊕ S12.PrimaryNode → Bool := Sum.elim (fun _ => false) fun w => w.2.1
  have hf : Continuous f := continuous_const.sumElim (by fun_prop)
  have h1 := (hf.tendsto _).comp (r.seq.node (P873.child a k))
  rw [nhds_discrete, tendsto_pure] at h1
  obtain ⟨ε₀, he, hA⟩ := hA
  have hε : 0 < min ε₀ (|G (path v) τ| / 2) := lt_min he (half_pos (abs_pos.2 h0))
  obtain ⟨j, q1, q2, ⟨R, M⟩, e, d, r1, r2, r3⟩ := (h1.and ((hA _ (min_le_left ε₀ (|G (path v) τ| / 2))).and ((P1374.base_ev g hv hε).and hk))).exists
  have h2 := M.kind (q2 R M) r1 ((min_le_right _ _).trans_lt (half_lt_self (abs_pos.2 h0)))
  have h3 : f (finitePrimary (x j) (P j) (pairAreaUnit (P j)) (P873.child a k)) = isFace e.step := by
    simp only [f, finitePrimary, r3, Sum.elim_inr, callerNode]
    exact step_positive _ _ _
  have h4 : f (t (P873.child a k)) = isFace e.step := q1.symm.trans h3
  rw [hw] at h4 ⊢
  change w.2.1 = true ↔ _
  change w.2.1 = _ at h4
  rw [h4, h2, decide_eq_true_iff]

theorem kid_apart (r : Run c P x m t C) (a : S12.Address) {k k' : ℕ} (h : P594.perimOf (t (P873.child a k)) = P594.perimOf (t (P873.child a k'))) : k = k' := by
  by_contra hne
  have h1 : P873.child a k ≠ P873.child a k' := fun h => by
    unfold P873.child at h
    split_ifs at h
    · simp only [List.cons.injEq, add_left_inj, and_true] at h; exact hne h
    · have := List.append_cancel_left h; simp only [List.cons.injEq, and_true] at this; exact hne this
  have h2 : ∀ k, P873.child a k ≠ [] := fun k h => by unfold P873.child at h; split_ifs at h; simp at h
  rcases r.fine.extra.apart _ _ h1 h with ⟨h3, -⟩ | ⟨-, h3⟩
  exacts [h2 _ h3, h2 _ h3]

/-- Times of all children of a node. -/
theorem kids_of (r : Run c P x m t C) (hv : t a = .inr v) : ∃ τ : ℕ → ℝ≥0,
    Kids (path v) 0 (fun k => nodePositive (t (P873.child a k))) (fun k => nodePerimeter (t (P873.child a k))) τ := by
  obtain ⟨H, g, hF⟩ := r.base
  choose I τ h1 h2 h3 using P1483.kid_step g hF hv
  have hs : ∀ k, P594.perimOf (t (P873.child a k)) = |G (path v) (τ k)| := fun k => cuts_size g r.fine hv (h2 k) (h3 k)
  have hp : ∀ k, nodePerimeter (t (P873.child a k)) = |G (path v) (τ k)| := fun k => by
    obtain ⟨w, hw, -⟩ := r.fine.good.node (P873.child a k)
    rw [perim_node _ (by rw [hw]; rfl), hs]
  refine ⟨τ, fun k => pos_iff_ne_zero.2 fun h => h1 k (by rw [h, G_zero]), h1, hp, fun k => kid_sign r g hv (h2 k) (h3 k) (h1 k), fun k k' h => ?_, fun s hs0 h0 => ?_⟩
  · exact kid_apart r a (by rw [hs, hs, h])
  · have hN := (r.fine.nice a).good
    have hpart : niceVal t a = (P1311.start (t []), P1160.part v) := by unfold niceVal; rw [hv]; rfl
    rw [hpart] at hN
    obtain ⟨I', k, hA, hI⟩ := P1374.jump_kid g hv (top_of (hN.last s h0)) h0
    have h4 := (hs k).symm.trans (cuts_size g r.fine hv hA hI)
    exact ⟨k, r.fine.good.ties a v hv _ _ (h1 k) h4⟩

theorem node_good (r : Run c P x m t C) (hv : t a = .inr v) : P1160.Good (P1311.start (t []), P1160.part v) := by
  have hN := (r.fine.nice a).good
  have hpart : niceVal t a = (P1311.start (t []), P1160.part v) := by unfold niceVal; rw [hv]; rfl
  rwa [hpart] at hN

/-- **Every node of the limit tree, from the time θ on.** -/
theorem node_route (r : Run c P x m t C) (hv : t a = .inr v) (hR : P1772.Route (path v) (life v)) {θ : ℝ≥0} (hθ : (θ : ℝ) < (life v).toReal)
    {Y : S12.SidePath} (hY : ∀ u, Y u = path v (θ + u)) {pos p τ} (K : Kids (path v) θ pos p τ) :
    ∃ (ζ : ℝ≥0) (τ' : ℕ → ℝ≥0) (σ : ℕ → Fin 2), ENNReal.ofReal ((life v).toReal - θ) = ζ ∧ IsRoute 1 univ pos p ζ Y τ' σ := by
  have hN := node_good r hv
  have hl : life v = ENNReal.ofReal (life v).toReal := (ENNReal.ofReal_toReal hN.life_top).symm
  refine ⟨((life v).toReal - θ).toNNReal, _, _, rfl, route_of hR ?_ (Real.toNNReal_pos.2 (sub_pos.2 hθ)) hY (r.fine.good.stop a v hv) (fun τ h => ?_)
    (fun u τ h1 h2 => ?_) (r.fine.good.ties a v hv) K⟩
  · have e : θ + ((life v).toReal - θ).toNNReal = (life v).toReal.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 hθ.le), Real.coe_toNNReal _ ENNReal.toReal_nonneg]; ring
    rw [e]; exact hl
  · rw [hl, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (τ.coe_nonneg.trans_lt (hN.last τ h))).2 (hN.last τ h)
  · refine hN.jumps h1 ?_
    have := ENNReal.toReal_mono hN.life_top h2
    simpa using this

end

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- A child which is cut off after the stop is cut off at a later time: at the stop the jump is not yet to come. -/
theorem after_late (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) {k : ℕ} (hk : After c P x m e s a k) {τ : ℝ≥0}
    (h0 : G (path v) τ ≠ 0) (hs : P594.perimOf (t (P873.child a k)) = |G (path v) τ|) : θ < τ := by
  refine lt_of_le_of_ne ((after_time K.ctx K.time h0 hs).1 hk) ?_
  rintro rfl
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  obtain ⟨I, σ, h1, hA, hI⟩ := P1483.kid_step g hF K.ctx.node k
  have hI : Cuts x a k I := hI
  obtain rfl : σ = θ := K.ctx.run.fine.good.ties a v K.ctx.node σ θ h1 ((cuts_size g K.ctx.run.fine K.ctx.node hA hI).symm.trans hs)
  have hσ : 0 < σ := pos_iff_ne_zero.2 fun h => h1 (by rw [h, G_zero])
  obtain ⟨ca, z, hz, hl⟩ := K.nodes
  have hvec := sides_lim K hw hz (hl w hw)
  have h2 : path w 0 = Function.leftLim (fun s => path v s) σ := by
    refine tendsto_nhds_unique hvec (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨ρ, hρ, h3⟩ := jump_state g K.ctx.node h1 hA (hI.mono fun j ⟨ev, _, h, _⟩ => ⟨ev, h⟩) (half_pos hε)
    filter_upwards [along h3, hz, K.target, along K.ctx.spot, Metric.tendsto_nhds.1 K.time ρ hρ, hk I hI] with j q1 q2 q3 q4 q5 q6
    obtain ⟨u, q3, -⟩ := q3 _ _ q2
    have h4 : P661.callerSides (x j).2.1 (ca j) (stp c P x m e s j) = (z j).frame.lengths := by
      have h5 := (P1291.stopped_trace (q2.valid K.ctx.run) q2.2.1 q3).2
      have h6 := P1291.stopped_sides (q2.valid K.ctx.run) q2.2.1 q3 0
      rw [add_zero] at h6
      rw [← h6, ← h5]; simp [P661.callerSides]
    rw [← h4]
    exact ((q1 _ (q4.symm.trans q2.1) _ q5).1 q6).trans_lt (half_lt_self hε)
  have h3 := route K hw 0
  rw [add_zero] at h3
  refine h1 ?_
  unfold G
  rw [left_tot _ hσ, ← h2, h3]
  exact sub_self _

/-- Times of the later children. -/
theorem kids_after (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) : ∃ τ : ℕ → ℝ≥0,
    Kids (path v) θ (fun r => nodePositive (t (P873.child a (Nat.nth (After c P x m e s a) r))))
      (fun r => nodePerimeter (t (P873.child a (Nat.nth (After c P x m e s a) r)))) τ := by
  obtain ⟨τ, T⟩ := kids_of K.ctx.run K.ctx.node
  have hinf := after_infinite K
  have hp : ∀ k, P594.perimOf (t (P873.child a k)) = |G (path v) (τ k)| := fun k => by
    obtain ⟨w, hw, -⟩ := K.ctx.run.fine.good.node (P873.child a k)
    rw [← T.size k, perim_node _ (by rw [hw]; rfl)]
  refine ⟨fun r => τ (Nat.nth (After c P x m e s a) r), fun r => after_late K hw (Nat.nth_mem_of_infinite hinf r) (T.jump _) (hp _), fun r => T.jump _,
    fun r => T.size _, fun r => T.sign _, fun r r' h => Nat.nth_injective hinf (T.inj h), fun u hu h0 => ?_⟩
  obtain ⟨k, rfl⟩ := T.all u (zero_le.trans_lt hu) h0
  have hk : After c P x m e s a k := by
    by_contra h
    exact absurd ((after_time K.ctx K.time h0 (hp k)).2 h) (not_le.2 hu)
  exact ⟨Nat.count (After c P x m e s a) k, by rw [Nat.nth_count hk]⟩

end
end CriticalFK.P1771
