import CriticalFK.P2144Local
import CriticalFK.P1879Block
import CriticalFK.P1878Tree
import CriticalFK.P1771Term

/-! P2144: a stopped caller keeps at least two labels of its list; and the clause on close labels for limit trees. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2144
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694
open S48 (sideAddress)
open P1691 (side Goes Here)
open P1879 (lim Born Neat Long)
open P1697 (Typ)
open P1291 (stopped)

theorem below_side (s : Bool) (a b : List ℕ) : below (sideAddress s a) b = sideAddress s (a ++ b) := by
  induction b using List.reverseRecOn with
  | nil => rw [P1697.below_nil, List.append_nil]
  | append_singleton b k ih =>
    rw [P1771.below_kid, ih, ← List.append_assoc]
    exact P1691.childAddress_side s _ k

/-- **Close labels, for limit trees.** -/
theorem loc_tree {t : S12.PrimaryInput} (h : ∀ s, Fair (side t s)) (l b : S12.Address)
    (hb : ∀ c, c ≠ [] → c <+: b → Inherits t (below l c)) {j : ℕ} (hj : Present t l j) :
    ∃ n : ℕ, ∀ i, Present t l i → |labelAt t l j - labelAt t l i| < 1 / ((n : ℝ) + 1) → (Present t (below l b) j ↔ Present t (below l b) i) := by
  obtain ⟨s, a, rfl⟩ := P1691.exists_side l
  have here : ∀ a i, Present t (sideAddress s a) i ↔ Here (side t s) a i := fun a i => by unfold Present Here; rw [P1691.lab_eq]
  obtain ⟨n, hn⟩ := (h s).loc a b (fun c h1 h2 => by rw [← P1691.goes_iff, ← below_side]; exact hb c h1 h2) j ((here a j).1 hj)
  refine ⟨n, fun i hi hd => ?_⟩
  rw [below_side, here, here]
  rw [P1691.lab_eq, P1691.lab_eq] at hd
  exact hn i ((here a i).1 hi) hd

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem exists_born (T : Typ p ω) (s : Bool) (a : List ℕ) : ∃ b, Born (lim p ω s) b a := by
  have self : ∀ b, ¬ Goes (lim p ω s) b → Born (lim p ω s) b b := fun b hb =>
    ⟨List.prefix_refl _, hb, fun b' h1 h2 h3 => absurd (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)) h3⟩
  induction a using List.reverseRecOn with
  | nil =>
    refine ⟨[], self _ fun hg => ?_⟩
    obtain ⟨j, h1, c, h2, -⟩ := ((P1879.fresh_ev T s []).and (T.conv.caller (sideAddress s []))).exists
    have h3 := (h1 c h2).2 hg
    have h4 : c.fresh = true := by
      obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.1 h2
      cases s <;> · have h := Option.some.inj h
                    rw [← h]; rfl
    rw [h3] at h4; cases h4
  | append_singleton a k ih =>
    by_cases hg : Goes (lim p ω s) (a ++ [k])
    · obtain ⟨b, hb⟩ := ih; exact ⟨b, P1879.born_child hb hg⟩
    · exact ⟨_, self _ hg⟩

/-- Steps before a time before the end. -/
theorem long_early (T : Typ p ω) (H : P1878.Hold p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {S : ℕ → ℕ} {σ : ℝ}
    (hl : σ < (life v).toReal) (hS : ∀ᶠ j in atTop, (S j : ℝ) ≤ σ * F05.peelingTime (p.scale j)) : Long p ω A S := by
  obtain ⟨-, hlen, -⟩ := node_parts T.base.scale hv (T.base.node A) (T.base.life A v hv)
  set e : ℝ := ((life v).toReal - σ) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  have e1 : ((e.toNNReal : ℝ≥0) : ℝ) = e := Real.coe_toNNReal _ he0.le
  obtain ⟨δ, hδ, h⟩ := P1878.steps_ev T H hv (ε := e.toNNReal) (by rw [← NNReal.coe_pos, e1]; exact he0)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, hS, hlen.eventually_const_lt (show (life v).toReal - e < _ by linarith),
    T.base.scale.eventually_gt_atTop 1] with j h1 h2 h3 hP c hc n hn q
  refine h1 c hc n ?_ q
  rw [show requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c by simp [requestTrace, hc]] at h3
  have hτ : 0 < F05.peelingTime (p.scale j) := P163.clock_pos hP
  have h3 : (life v).toReal - e < ((callerTrace (p.finite j ω).2.1 c).length : ℝ) / F05.peelingTime (p.scale j) := h3
  rw [lt_div_iff₀ hτ] at h3
  have h4 : (n : ℝ) ≤ S j := by exact_mod_cast hn
  rw [e1]
  have h5 : (life v).toReal - e = σ + e := by rw [he]; ring
  rw [h5, add_mul] at h3
  linarith

section
variable {c : FiniteChartCode} {N : ℕ} {m : MosaicMarks} {C : ChartCut c}
    {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- The stopped callers belong to a family. -/
theorem stop_family (T : Typ p ω) (H : P1878.Hold p ω) (hN : ∀ s, Neat (lim p ω s))
    (S : Site c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) (p.limit ω).tree C i e s a v b ι θ) :
    ∃ σ b' E, P1879.Fam p ω σ b' E ∧ ∀ᶠ j in (V : Filter ℕ), ∀ ca z, Stops c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) e s b ι j ca z →
      E (j + N) (stopped (x := (p.finite (j + N) ω).2.1) ca z) := by
  obtain ⟨σ, a', rfl⟩ := P1691.exists_side a
  obtain ⟨b', hb⟩ := exists_born T σ a'
  obtain ⟨u, h1, h2⟩ := exists_between S.early
  let R : ℕ → ℕ := fun j => requestStep (p.finite j ω) (p.scale j) (reqs c) m e s
  let R' : ℕ → ℕ := fun j => if (R j : ℝ) ≤ u * F05.peelingTime (p.scale j) then R j else 0
  have hu : 0 < u := θ.2.trans_lt h1
  have hL : Long p ω (sideAddress σ a') R' := long_early T H S.ctx.node h2 (by
    filter_upwards [T.base.scale.eventually_gt_atTop 1] with j hP
    simp only [R']
    split_ifs with h
    · exact h
    · rw [Nat.cast_zero]; exact mul_nonneg hu.le (P163.clock_pos hP).le)
  refine ⟨σ, b', _, P1879.fam_stop T (hN σ) hb hL, ?_⟩
  filter_upwards [S.time.eventually_lt_const h1, along ((tendsto_add_atTop_nat N).eventually (T.base.scale.eventually_gt_atTop 1)), along S.ctx.spot]
    with j q1 q2 q3 ca z hs
  have q4 : R (j + N) = R' (j + N) := (ite_eq_left ((div_lt_iff₀ (P163.clock_pos q2)).1 q1).le).symm
  refine ⟨ca, z, q3.symm.trans hs.1, ?_, rfl⟩
  rw [← q4]; exact hs.2.1

theorem later {q : ℕ → Prop} (h : ∀ᶠ j in atTop, q j) : ∀ᶠ j in (V : Filter ℕ), q (j + N) := along ((tendsto_add_atTop_nat N).eventually h)

/-- **Two labels stay.** -/
theorem keeps_two (T : Typ p ω) (H : P1878.Hold p ω) (hN : ∀ s, Neat (lim p ω s))
    (S : Site c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) (p.limit ω).tree C i e s a v b ι θ) :
    ∃ l l', l ≠ l' ∧ Keeps (p.limit ω).tree a (After c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) e s a) l ∧
      Keeps (p.limit ω).tree a (After c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) e s a) l' := by
  obtain ⟨σ, b', E, F, hE⟩ := stop_family T H hN S
  obtain ⟨l, l', -, h3, h4⟩ := F.pair
  refine ⟨l, l', fun h => absurd h3 (by rw [h]; exact lt_irrefl _), ?_⟩
  obtain ⟨j, ⟨ca, z, q1⟩, q2, q4, q5, q6, q7, q8⟩ := (S.stops.and (hE.and ((later h4).and ((later (P1879.targets_ev T F l)).and
    ((later (P1879.targets_ev T F l')).and ((stay S l).and (stay S l'))))))).exists
  have hst := q2 ca z q1
  obtain ⟨g, g1, -⟩ := q5 _ hst
  obtain ⟨g', g2, -⟩ := q6 _ hst
  obtain ⟨L, ⟨-, hL'⟩, k1, k2⟩ := q4 _ hst g g' g1 g2
  have hin : ∀ y ∈ L, y ∈ z.pointedDisk.boundary := fun y hy => by
    change y ∈ (stopped (x := (p.finite (j + N) ω).2.1) ca z).disk.boundary
    rcases hL' with h | ⟨y', h⟩
    · rw [h]; exact hy
    · rw [h]; exact List.mem_cons_of_mem _ hy
  exact ⟨(q7 ca z g q1 g1).1 (hin g k1), (q8 ca z g' q1 g2).1 (hin g' k2)⟩

/-- **Labels of the entry are positive.** -/
theorem label_pos (T : Typ p ω) (H : P1878.Hold p ω) (hN : ∀ s, Neat (lim p ω s))
    (S : Site c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) (p.limit ω).tree C i e s a v b ι θ)
    {w} (hw : C.2.2 b ι [] = .inr w) {j : ℕ} {ρ : ℝ} (hρ : w.2.2.2.2.2.2.2.1 j = .inr ρ)
    (hk : Keeps (p.limit ω).tree a (After c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) e s a) j) : 0 < ρ := by
  obtain ⟨σ, b', E, F, hE⟩ := stop_family T H hN S
  obtain ⟨n, hn⟩ := F.wide T j
  obtain ⟨ca, z, hs, hl⟩ := S.nodes
  have hl := hl w hw
  have hvec := sides_lim S hw hs hl
  have hq : Tendsto (fun n => 1 / p.scale (n + N)) V (𝓝 0) := (P1697.scale_zero S.ctx.run 1).mono_left V_le
  have c0 := ((show Continuous fun u : E2 => u 0 by fun_prop).tendsto _).comp hvec
  have c1 := ((show Continuous fun u : E2 => u 1 by fun_prop).tendsto _).comp hvec
  have h3 := (c0.add c1).add (hq.const_mul 2)
  set Q := path w 0 0 + path w 0 1 + 2 * 0
  have hf : Continuous fun w : S12.PrimaryNode => (Sum.elim (fun _ => 0) id (w.2.2.2.2.2.2.2.1 j) : ℝ) :=
    (Continuous.sumElim continuous_const continuous_id).comp (by fun_prop)
  have h4 := (hf.tendsto w).comp hl
  rw [hρ] at h4
  have hbig : 0 < (1 / ((n : ℝ) + 1)) / (|Q| + 1) := by positivity
  refine hbig.trans_le (ge_of_tendsto h4 ?_)
  filter_upwards [hs, hE, later hn, later (P1879.targets_ev T F j), stay S j, h3.eventually_lt_const (lt_of_le_of_lt (le_abs_self Q) (lt_add_one _)),
    along S.marks.aim] with l q1 q2 q3 q4 q5 q6 q7
  have hst := q2 _ _ q1
  obtain ⟨u, u1, -⟩ := q4 _ hst
  have u2 := (q5 _ _ u q1 u1).2 hk
  have W := q3 _ hst u u1 u2
  have hP0 : 0 < p.scale (l + N) := zero_lt_one.trans (S.ctx.run.big l)
  obtain ⟨T', t1, -⟩ := q7 _ q1.1
  obtain ⟨t2, -⟩ := state_frame q1.1 q1.state t1
  have t0 : (z l).pointedDisk.filling.1 = (z l).frame.left.length + (z l).frame.right.length + 2 := by
    rw [← P656.boundary_length, (pointed_rim t2).1, P656.frameRim_length]; rfl
  have t3 : ((z l).pointedDisk.filling.1 : ℝ) = (z l).frame.left.length + (z l).frame.right.length + 2 := by rw [t0]; push_cast; rfl
  have t4 : ((z l).pointedDisk.filling.1 : ℝ) / p.scale (l + N) < |Q| + 1 := by
    refine lt_of_eq_of_lt ?_ q6
    rw [t3]
    change _ = ((z l).frame.left.length : ℝ) / p.scale (l + N) + (z l).frame.right.length / p.scale (l + N) + 2 * (1 / p.scale (l + N))
    ring
  have t5 : (0 : ℝ) < (z l).pointedDisk.filling.1 := by rw [t3]; positivity
  have e1 : (rootAt (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) l (stopped (x := (p.finite (l + N) ω).2.1) (ca l) (z l))).2.2.2.2.2.2.2.1 j =
      .inr (((z l).pointedDisk.boundary.idxOf u : ℝ) / (z l).pointedDisk.filling.1) := by
    simp only [rootAt, callerNode, u1]; rfl
  simp only [Function.comp, e1, Sum.elim_inr, id]
  rw [div_lt_iff₀ hP0] at t4
  have t6 : p.scale (l + N) / ((n : ℝ) + 1) ≤ (z l).pointedDisk.boundary.idxOf u := W.lo
  rw [le_div_iff₀ t5]
  calc 1 / ((n : ℝ) + 1) / (|Q| + 1) * (z l).pointedDisk.filling.1 ≤ 1 / ((n : ℝ) + 1) / (|Q| + 1) * ((|Q| + 1) * p.scale (l + N)) := by gcongr
    _ = p.scale (l + N) / ((n : ℝ) + 1) := by field_simp
    _ ≤ _ := t6

end
end CriticalFK.P2144
#print axioms CriticalFK.P2144.keeps_two
#print axioms CriticalFK.P2144.label_pos
