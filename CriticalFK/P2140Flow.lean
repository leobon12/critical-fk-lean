import CriticalFK.P1880Kids
import CriticalFK.P1291Finite

/-! P2140: callers of finite maps whose nodes converge to a node w: perimeter and labels converge; and up to a step which cuts off a child with the size of
one jump of w, both sides are as long as the path of w is before a later time. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2140
open I01 S08 S48 P1153 P656
open P1294 (jumpSize)

variable {x : ℕ → PalmSample} {P : ℕ → ℝ} {G : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} {β : ℕ} {w : S12.PrimaryNode}

/-- The nodes of the callers G j converge to w. -/
structure Flow (x : ℕ → PalmSample) (P : ℕ → ℝ) (G : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))) (β : ℕ)
    (w : S12.PrimaryNode) : Prop where
  scale : Tendsto P atTop atTop
  ex : ∀ᶠ j in atTop, ∃ c, G j = some c
  node : Tendsto (fun j => ((G j).map fun c => callerNode (x j).2.1 c β (P j) (pairAreaUnit (P j))).getD w) atTop (𝓝 w)

theorem Flow.ev (F : Flow x P G β w) {Q : S12.PrimaryNode → Prop} (hQ : ∀ᶠ u in 𝓝 w, Q u) :
    ∀ᶠ j in atTop, ∀ c, G j = some c → Q (callerNode (x j).2.1 c β (P j) (pairAreaUnit (P j))) :=
  (F.node.eventually hQ).mono fun j hj c hc => by rw [hc] at hj; exact hj

theorem Flow.perim (F : Flow x P G β w) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ c, G j = some c →
    |(c.disk.filling.1 : ℝ) / P j - P1295.nodePerim (.inr w)| < ε := by
  have hc : Continuous fun u : S12.PrimaryNode => P1295.nodePerim (.inr u) := P1295.continuous_nodePerim.comp continuous_inr
  filter_upwards [F.ev ((hc.tendsto w).eventually (Metric.ball_mem_nhds _ (half_pos hε))), F.scale.eventually_gt_atTop 1,
    F.scale.eventually_gt_atTop (4 / ε)] with j h1 h2 h3 c hc
  have h4 := h1 c hc
  rw [Real.dist_eq] at h4
  have h5 := P1880.perim_near (x := (x j).2.1) c β h2 (pairAreaUnit (P j))
  have h6 : 2 / P j < ε / 2 := by
    rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hε] at h3; linarith
  rw [abs_lt] at h4 ⊢
  have h5 := abs_le.1 h5
  constructor <;> linarith [h5.1, h5.2, h4.1, h4.2]

/-- Value of a label. -/
def valOf (w : S12.PrimaryNode) (m : ℕ) : ℝ := Sum.elim (fun _ => 0) id (w.2.2.2.2.2.2.2.1 m)

theorem Flow.label (F : Flow x P G β w) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ c, G j = some c → ∀ t, c.targetAt (x j).2.1 m = some t →
    |(c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 - valOf w m| < ε := by
  have hc : Continuous fun u : S12.PrimaryNode => valOf u m := by
    unfold valOf; exact (Continuous.sumElim continuous_const continuous_id).comp (by fun_prop)
  filter_upwards [F.ev ((hc.tendsto w).eventually (Metric.ball_mem_nhds _ hε))] with j h1 c hc t ht
  have h2 := h1 c hc
  rw [Real.dist_eq] at h2
  simpa [valOf, callerNode, ht] using h2

/-- A label which is there for large sizes has a value. -/
theorem Flow.inr (F : Flow x P G β w) {m : ℕ} (h : ∀ᶠ j in atTop, ∀ c, G j = some c → ∃ t, c.targetAt (x j).2.1 m = some t) :
    w.2.2.2.2.2.2.2.1 m = .inr (valOf w m) := by
  cases hw : w.2.2.2.2.2.2.2.1 m with
  | inr r => simp [valOf, hw]
  | inl u =>
    exfalso
    have hc : Continuous fun u : S12.PrimaryNode => u.2.2.2.2.2.2.2.1 m := by fun_prop
    have h1 := F.ev ((hc.tendsto w).eventually (isOpen_range_inl.mem_nhds ⟨u, hw.symm⟩))
    obtain ⟨j, h1, h2, c, h3⟩ := (h1.and (h.and F.ex)).exists
    obtain ⟨t, ht⟩ := h2 c h3
    obtain ⟨u', h4⟩ := h1 c h3
    simp [callerNode, ht] at h4

/-- **Long sides up to a birth.** -/
theorem Flow.sides (F : Flow x P G β w) (hring : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ c, G j = some c → ∀ e ∈ callerTrace (x j).2.1 c, ∀ side runs,
      e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * P j) (hlife : life w ≠ ⊤) {J κ κ' : ℝ} {s q : ℝ≥0} (hJ : 0 < J)
    (hs : ∀ r, jumpSize (path w) r = J → r = s) (hq : s < q) (hκ : ∀ t < q, ∀ o, κ ≤ path w t o) (hκ' : κ' < κ)
    {Ch : ∀ j, FanCaller (ST1.representative (x j).2.1.1.1) → ℕ → Prop} (hCh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ c n, G j = some c → Ch j c n →
      ∃ e, (callerTrace (x j).2.1 c)[n]? = some e ∧ |(e.child.filling.1 : ℝ) / P j - J| < ε) :
    ∀ᶠ j in atTop, ∀ c n, G j = some c → Ch j c n → ∀ m ≤ n, ∀ o, κ' * P j < (P661.callerSides (x j).2.1 c m).get o := by
  set Λ := (life w).toReal with hΛ
  have hΛ0 : 0 ≤ Λ := ENNReal.toReal_nonneg
  set K : ℝ≥0 := Λ.toNNReal + 3 with hK
  have hKe : (K : ℝ) = Λ + 3 := by rw [hK]; push_cast; rw [Real.coe_toNNReal _ hΛ0]
  have hfin := P593.finite_big (path w) K (half_pos hJ)
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ r ≤ K, |jumpSize (path w) r - J| ≤ δ → r = s := by
    have hne : ∀ᶠ y in 𝓝 J, ∀ r ∈ hfin.toFinset, jumpSize (path w) r ≠ J → |y - J| < |jumpSize (path w) r - J| := by
      refine (Finset.eventually_all _).2 fun r _ => ?_
      by_cases he : jumpSize (path w) r = J
      · exact Eventually.of_forall fun y h => absurd he h
      · filter_upwards [Metric.ball_mem_nhds J (abs_pos.2 (sub_ne_zero.2 he))] with y hy _ using hy
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 hne
    refine ⟨min (ρ / 2) (J / 4), by positivity, fun r hr h => ?_⟩
    have m1 := min_le_left (ρ / 2) (J / 4)
    have m2 := min_le_right (ρ / 2) (J / 4)
    refine hs r ?_
    by_contra he
    have h1 := (abs_le.1 h).1
    have h3 := hb (y := J + min (ρ / 2) (J / 4)) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith) r
      (hfin.mem_toFinset.2 ⟨hr, by linarith⟩) he
    rw [add_sub_cancel_left, abs_of_pos (by positivity)] at h3
    linarith
  have hsq : (s : ℝ) < q := by exact_mod_cast hq
  obtain ⟨η, hη, e1, e2, e3, e4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 6 ∧ η ≤ ((q : ℝ) - s) / 4 ∧ η ≤ (κ - κ') / 2 ∧ η ≤ 1 :=
    ⟨min (min (δ / 6) (((q : ℝ) - s) / 4)) (min ((κ - κ') / 2) 1),
      lt_min (lt_min (by positivity) (by linarith)) (lt_min (by linarith) one_pos), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hp : Continuous fun u : S12.PrimaryNode => path u := by fun_prop
  have hl : Continuous fun u : S12.PrimaryNode => life u := by fun_prop
  have q1 := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 ((hp.tendsto w).comp F.node) η hη K
  have q2 := F.ev ((hl.tendsto w).eventually (gt_mem_nhds (show life w < ENNReal.ofReal (Λ + 1) by
    rw [← ENNReal.ofReal_toReal hlife]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))))
  filter_upwards [q1, q2, hring (δ / 6) (by positivity), hCh (δ / 6) (by positivity), F.scale.eventually_gt_atTop 1, F.scale.eventually_gt_atTop (12 / δ)]
    with j ⟨l, l1, l2⟩ h2 h3 h4 hP hP' c n hc hch m hm o
  have hP0 : 0 < P j := by linarith
  obtain ⟨e, he, h5⟩ := h4 c n hc hch
  have hT := P163.clock_pos hP
  simp only [Function.comp, hc, Option.map_some, Option.getD_some] at l2
  have l2 : ∀ t ≤ K, dist (callerPath (x j).2.1 c (P j) (l t)) (path w t) ≤ η := l2
  have h6 : ((callerTrace (x j).2.1 c).length : ℝ) / F05.peelingTime (P j) < Λ + 1 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 (h2 c hc)
  have hn := (List.getElem?_eq_some_iff.1 he).1
  have h7 := P1880.rise_child hP0 (by positivity : (0 : ℝ) ≤ δ / 6) he fun side runs hst => h3 c hc e (List.mem_of_getElem? he) side runs hst
  have h8 : 2 / P j < δ / 6 := by
    rw [div_lt_iff₀ hP0]; rw [div_lt_iff₀ hδ] at hP'; linarith
  have ht := P1880.tick_coe hP n
  set τ := l.symm (P1880.tick (P j) n) with hτ
  have hlτ : l τ = P1880.tick (P j) n := l.apply_symm_apply _
  have b1 := abs_le.1 (l1 τ)
  rw [hlτ, ht] at b1
  have b2 : ((n : ℝ) + 1) / F05.peelingTime (P j) < Λ + 1 := lt_of_le_of_lt (by
    gcongr; exact_mod_cast hn) h6
  have hτK : τ ≤ K := by rw [← NNReal.coe_le_coe, hKe]; linarith [b1.1]
  have hτ0 : 0 < τ := by
    rw [pos_iff_ne_zero]; intro h0
    rw [h0, show l 0 = 0 from l.map_bot] at hlτ
    have h9 : ((P1880.tick (P j) n : ℝ≥0) : ℝ) = 0 := by rw [← hlτ]; rfl
    rw [ht] at h9
    have : 0 < ((n : ℝ) + 1) / F05.peelingTime (P j) := by positivity
    linarith
  have b3 : |jumpSize (callerPath (x j).2.1 c (P j)) (l τ) - jumpSize (path w) τ| ≤ 2 * η := by
    have := P1790.leap_near l2 hτ0 hτK
    refine le_trans (abs_norm_sub_norm_le _ _) ?_
    rwa [dist_eq_norm] at this
  rw [hlτ, P1880.size_tick hP] at b3
  have hτs : τ = s := hgap τ hτK (by
    have a1 := abs_le.1 b3; have a2 := abs_le.1 h7; have a3 := abs_lt.1 h5
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
  rw [hτs] at b1
  -- the step m
  have hmesh := P163.clockMesh_pos hP
  have hmc : (P163.clockMesh (P j) : ℝ) = 1 / F05.peelingTime (P j) := Real.coe_toNNReal _ (by positivity)
  set u : ℝ≥0 := (m : ℝ≥0) * P163.clockMesh (P j) with hu
  have hue : (u : ℝ) = m / F05.peelingTime (P j) := by rw [hu, NNReal.coe_mul, hmc]; push_cast; ring
  set t := l.symm u with htdef
  have hlt : l t = u := l.apply_symm_apply _
  have c1 := abs_le.1 (l1 t)
  rw [hlt, hue] at c1
  have c2 : (m : ℝ) / F05.peelingTime (P j) ≤ ((n : ℝ) + 1) / F05.peelingTime (P j) := by
    gcongr; have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have htq : t < q := by rw [← NNReal.coe_lt_coe]; linarith [c1.1, b1.2]
  have c3 := l2 t (by rw [← NNReal.coe_le_coe, hKe]; linarith [c1.1])
  rw [hlt, dist_eq_norm] at c3
  have hfl : ⌊u / P163.clockMesh (P j)⌋₊ = m := by rw [hu, mul_div_assoc, div_self hmesh.ne', mul_one, Nat.floor_natCast]
  have c4 : ∀ i, |callerPath (x j).2.1 c (P j) u i - path w t i| ≤ η := fun i => (PiLp.norm_apply_le _ i).trans c3
  rw [P661.callerPath_eq, P661.sidesPath_apply hP, hfl] at c4
  cases o with
  | left =>
    have k1 := (abs_le.1 (c4 0)).1
    have k2 := hκ t htq 0
    simp only [Matrix.cons_val_zero] at k1
    change κ' * P j < ((P661.callerSides (x j).2.1 c m).left : ℝ)
    rw [← lt_div_iff₀ hP0]; linarith
  | right =>
    have k1 : -η ≤ ((P661.callerSides (x j).2.1 c m).right : ℝ) / P j - path w t 1 := (abs_le.1 (c4 1)).1
    have k2 := hκ t htq 1
    change κ' * P j < ((P661.callerSides (x j).2.1 c m).right : ℝ)
    rw [← lt_div_iff₀ hP0]; linarith

end CriticalFK.P2140
