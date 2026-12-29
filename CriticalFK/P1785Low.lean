import CriticalFK.P1291

/-! P1785: near their end and after it both sides of a route are small. This is a closed condition; it holds for the
primary callers and for their stopped entries from some size on. (Counterpart of `P1291Firm`.) -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1785
open I01 S03 S07 S08 S48 P656 P1153 P1291

/-- Both sides are at most `ε` from the time `δ` before the end on. -/
def Low (ε : ℝ) (δ : ℝ≥0) (p : S12.SidePath × ℝ≥0∞) : Prop :=
  ∀ q : ℝ≥0, p.2 ≤ ((q + δ : ℝ≥0) : ℝ≥0∞) → ∀ a : Fin 2, |p.1 q a| ≤ ε

theorem isClosed_low (ε : ℝ) (δ : ℝ≥0) : IsClosed {p | Low ε δ p} := by
  refine isClosed_iff_clusterPt.2 fun p hp => ?_
  have hF : (𝓝 p ⊓ 𝓟 {p | Low ε δ p}).NeBot := hp
  set F := 𝓝 p ⊓ 𝓟 {p | Low ε δ p}
  have hid : Tendsto id F (𝓝 p) := inf_le_left
  have hA : ∀ᶠ x in F, Low ε δ x := mem_inf_of_right (mem_principal_self _)
  have h1 : Tendsto (fun x : S12.SidePath × ℝ≥0∞ => x.1) F (𝓝 p.1) := (continuous_fst.tendsto p).comp hid
  have h2 : Tendsto (fun x : S12.SidePath × ℝ≥0∞ => x.2) F (𝓝 p.2) := (continuous_snd.tendsto p).comp hid
  intro q hq a
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨η1, hη1, k1⟩ := near_right h1 q hη
  obtain ⟨m, hm, hm'⟩ := exists_between (show q < q + η1 from lt_add_of_pos_right _ hη1)
  have h3 : p.2 < ((m + δ : ℝ≥0) : ℝ≥0∞) := hq.trans_lt (ENNReal.coe_lt_coe.2 (add_lt_add_left hm δ))
  obtain ⟨x, hx, a1, a2⟩ := (hA.and ((k1 m hm hm').and (h2.eventually_lt_const h3))).exists
  have h4 := hx m a2.le a
  have h5 := (PiLp.dist_apply_le (x.1 m) (p.1 q) a).trans_lt a1
  rw [Real.dist_eq, abs_lt] at h5
  rw [abs_le] at h4 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

theorem Low.mono {ε : ℝ} {δ δ' : ℝ≥0} (h : δ' ≤ δ) {p} (hp : Low ε δ p) : Low ε δ' p :=
  fun q hq a => hp q (hq.trans (ENNReal.coe_le_coe.2 (add_le_add_right h q))) a

/-- The same at finite size, in steps. -/
def StepLow {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (P ε δ : ℝ) : Prop :=
  ∀ n : ℕ, ((callerTrace x c).length : ℝ) ≤ n + δ * F05.peelingTime P → ∀ a : F14.Side, ((P661.callerSides x c n).get a : ℝ) ≤ ε * P

section
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {P ε δ : ℝ}

theorem StepLow.mono (hP : 1 < P) {δ' : ℝ} (h : δ' ≤ δ) (hc : StepLow x c P ε δ) : StepLow x c P ε δ' :=
  fun n hn a => hc n (hn.trans (by have := mul_le_mul_of_nonneg_right h (P163.clock_pos hP).le; linarith)) a

theorem low_of_steps (hP : 1 < P) {δ : ℝ≥0} (hδ : 2 ≤ δ * F05.peelingTime P) (h : StepLow x c P ε δ) :
    Low ε (δ / 2) (callerPath x c P, ENNReal.ofReal ((callerTrace x c).length / F05.peelingTime P)) := by
  have hτ := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  intro q hq a
  have hq' : ((callerTrace x c).length : ℝ) / F05.peelingTime P ≤ q + δ / 2 := by
    dsimp only at hq
    rw [← ENNReal.ofReal_coe_nnreal] at hq
    have := (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).1 hq
    simpa using this
  have hn := h ⌊(q : ℝ) * F05.peelingTime P⌋₊ (by
    have h1 := (div_le_iff₀ hτ).1 hq'
    have h2 := Nat.lt_floor_add_one ((q : ℝ) * F05.peelingTime P)
    nlinarith)
  dsimp only
  rw [P661.callerPath_eq]
  fin_cases a
  · show |P661.sidesPath P (P661.callerSides x c) q 0| ≤ ε
    rw [path_zero hP, abs_of_nonneg (by positivity), div_le_iff₀ hP0]; exact hn .left
  · show |P661.sidesPath P (P661.callerSides x c) q 1| ≤ ε
    rw [path_one hP, abs_of_nonneg (by positivity), div_le_iff₀ hP0]; exact hn .right

/-- A stopped caller which still has a target is as low as the caller. -/
theorem StepLow.stop (hc : CallerValid c) {l : ℕ} {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) (h : StepLow x c P ε δ) {t : ℕ}
    (hd : (stopped c z).target x = some t) : StepLow x (stopped c z) P ε δ := by
  intro n hn a
  rw [stopped_sides hc hz hd]
  obtain ⟨h1, -⟩ := stopped_trace hc hz hd
  rw [h1, List.length_drop] at hn
  refine h (l + n) ?_ a
  push_cast
  rcases le_total (callerTrace x c).length l with h2 | h2
  · rw [Nat.sub_eq_zero_of_le h2, Nat.cast_zero] at hn
    have : ((callerTrace x c).length : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  · rw [Nat.cast_sub h2] at hn; linarith

theorem sides_min (n : ℕ) : P661.callerSides x c n = P661.callerSides x c (min n (callerTrace x c).length) := by
  unfold P661.callerSides
  simp only [List.length_cons, List.length_map, Nat.add_sub_cancel, min_assoc, min_self]
end

/-- **Primary callers are low near their end** from some size on, if the limit path is. -/
theorem node_low {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hP : Tendsto p.scale atTop atTop) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) (hfin : life v ≠ ⊤) {ε : ℝ} (hε : 0 < ε) {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀)
    (hlow : Low (ε / 2) δ₀ (path v, life v)) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → StepLow (p.finite j ω).2.1 c (p.scale j) ε (δ₀ / 4) := by
  obtain ⟨-, h2, h3⟩ := node_parts hP hv hn hfin
  have hδ₀' : (0 : ℝ) < δ₀ := by exact_mod_cast hδ₀
  set Λ := (life v).toReal with hΛ
  have hΛ0 : 0 ≤ Λ := ENNReal.toReal_nonneg
  set η : ℝ := min (δ₀ / 4) (min (1 / 2) (ε / 2)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have e1 : η ≤ δ₀ / 4 := min_le_left _ _
  have e2 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have htr : ∀ j c, finiteCaller (p.finite j ω) a = some c →
      requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := fun j c hc => by simp [requestTrace, hc]
  filter_upwards [h2.eventually_lt_const (show Λ < Λ + η by linarith), h2.eventually_const_lt (show Λ - η < Λ by linarith),
    h3 η hη0 (Λ + 2).toNNReal, hP.eventually_gt_atTop 1] with j k1 k2 k3 hj c hc n hlen s
  rw [htr j c hc] at k1 k2
  obtain ⟨l, l1, l2⟩ := k3 c hc
  have hτ := P163.clock_pos hj
  have hP0 : 0 < p.scale j := by linarith
  set N := (callerTrace (p.finite j ω).2.1 c).length
  rw [sides_min]
  set m := min n N
  have hm1 : m ≤ N := min_le_right _ _
  have hlen' : (N : ℝ) ≤ m + δ₀ / 4 * F05.peelingTime (p.scale j) := by
    rcases le_total n N with h | h
    · rw [show m = n from min_eq_left h]; exact hlen
    · rw [show m = N from min_eq_right h]; have : 0 ≤ (δ₀ : ℝ) / 4 * F05.peelingTime (p.scale j) := by positivity
      linarith
  let q : ℝ≥0 := ⟨m / F05.peelingTime (p.scale j), by positivity⟩
  have hq : (q : ℝ) * F05.peelingTime (p.scale j) = m := div_mul_cancel₀ _ hτ.ne'
  have hq1 : (q : ℝ) ≤ N / F05.peelingTime (p.scale j) := div_le_div_of_nonneg_right (by exact_mod_cast hm1) hτ.le
  have hq2 : (N : ℝ) / F05.peelingTime (p.scale j) ≤ q + δ₀ / 4 := by
    rw [div_le_iff₀ hτ, add_mul, hq]; exact hlen'
  have hlt := abs_le.1 (l1 (l.symm q))
  rw [l.apply_symm_apply] at hlt
  have hd := l2 (l.symm q) (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; linarith [hlt.1])
  rw [l.apply_symm_apply] at hd
  have hv' := hlow (l.symm q) (by
    dsimp only
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [hlt.2])
  have co (i : Fin 2) : callerPath (p.finite j ω).2.1 c (p.scale j) q i ≤ ε := by
    have h4 := (PiLp.dist_apply_le (callerPath (p.finite j ω).2.1 c (p.scale j) q) (path v (l.symm q)) i).trans hd
    rw [Real.dist_eq, abs_le] at h4
    linarith [h4.2, (abs_le.1 (hv' i)).2]
  rw [P661.callerPath_eq] at co
  cases s with
  | left =>
    have := co 0
    rw [path_zero hj, hq, Nat.floor_natCast, div_le_iff₀ hP0] at this
    exact this
  | right =>
    have := co 1
    rw [path_one hj, hq, Nat.floor_natCast, div_le_iff₀ hP0] at this
    exact this

/-! ### The limit nodes -/

/-- Smallness at the times of a dense sequence. -/
def Down (v : S12.PrimaryNode) : Prop := ∀ N : ℕ, ∃ n : ℕ, ∀ k : ℕ,
  life v ≤ ENNReal.ofReal (denseSeq ℝ≥0 k + ((n : ℝ) + 1)⁻¹) → ∀ i : Fin 2, |path v (denseSeq ℝ≥0 k) i| ≤ ((N : ℝ) + 1)⁻¹

theorem down_measurable : MeasurableSet {v | Down v} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun N => Measurable.exists fun n => Measurable.forall fun k =>
    Measurable.imp ?_ (Measurable.forall fun i => ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_le life_measurable measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_le ((P661.eval_measurable _ i).comp P661.path_measurable).abs measurable_const)

theorem Down.low {v : S12.PrimaryNode} (h : Down v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ Low ε δ (path v, life v) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hN
  obtain ⟨n, hn⟩ := h N
  refine ⟨((n : ℝ≥0) + 1)⁻¹, by positivity, fun q hq i => ?_⟩
  refine le_trans ?_ hN.le
  have hc' : Tendsto (fun s : ℝ≥0 => |path v s i|) (𝓝[>] q) (𝓝 |path v q i|) := by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => |u i|) := by fun_prop
    exact h0.continuousAt.comp_continuousWithinAt ((path v).cadlag.1 q)
  refine le_of_tendsto_of_frequently hc' ?_
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨w, hw, hU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one q)).1 hU
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hw)
  refine ⟨_, hU hk, hn k (hq.trans ?_) i⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have := NNReal.coe_lt_coe.2 hk.1
  push_cast
  linarith

theorem down_scaled {w : CornerPath} (hw : CornerRegular w) {L : ℝ} (hL : 0 ≤ L) {v : S12.PrimaryNode}
    (hp : path v = P661.limPath w L) (hl : life v = ENNReal.ofReal (L * w.1.toReal)) : Down v := by
  intro N
  rcases hL.eq_or_lt with rfl | hL
  · refine ⟨0, fun k _ i => ?_⟩
    rw [hp, P661.limPath_apply]
    have : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    fin_cases i <;> simpa using this
  set D := w.1.toNNReal with hD
  have hDc : ((D : ℝ≥0) : ℝ≥0∞) = w.1 := ENNReal.coe_toNNReal hw.2.1.ne
  have hDr : w.1.toReal = D := rfl
  have hD0 : 0 < D := by rw [← ENNReal.coe_pos, hDc]; exact hw.1
  have hc : 0 < L⁻¹ * ((N : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨D', h1, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hD0).1 (hw.2.2.1.eventually (gt_mem_nhds hc))
  have h1' : (D' : ℝ) < D := by exact_mod_cast h1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < L * (D - D') from mul_pos hL (by linarith))
  rw [one_div] at hn
  refine ⟨n, fun k hk i => ?_⟩
  rw [hl, hDr] at hk
  have hk := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hk
  set s := Real.toNNReal L⁻¹ * denseSeq ℝ≥0 k with hs
  have es : (s : ℝ) = L⁻¹ * denseSeq ℝ≥0 k := by rw [hs, NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.2 hL).le]
  have h3 : D' < s := by
    rw [← NNReal.coe_lt_coe, es, lt_inv_mul_iff₀ hL]
    linarith [mul_sub L (D : ℝ) D']
  have key : 0 ≤ (w.2.val s).1 ∧ 0 ≤ (w.2.val s).2 ∧ (w.2.val s).1 + (w.2.val s).2 ≤ L⁻¹ * ((N : ℝ) + 1)⁻¹ := by
    rcases lt_or_ge s D with h4 | h4
    · have h5 := hw.2.2.2.1 s (by rw [← hDc]; exact ENNReal.coe_lt_coe.2 h4)
      exact ⟨h5.1.le, h5.2.le, (h2 ⟨h3, h4⟩).le⟩
    · have h5 := hw.2.2.2.2.2.1 s (by rw [← hDc]; exact ENNReal.coe_le_coe.2 h4)
      rw [h5]
      exact ⟨le_rfl, le_rfl, by simpa using hc.le⟩
  have e : L * (L⁻¹ * ((N : ℝ) + 1)⁻¹) = ((N : ℝ) + 1)⁻¹ := mul_inv_cancel_left₀ hL.ne' _
  rw [hp, P661.limPath_apply, ← hs, ← e]
  fin_cases i
  · show |L * (w.2.val s).1| ≤ _
    rw [abs_of_nonneg (mul_nonneg hL.le key.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [key.2.1, key.2.2]) hL.le
  · show |L * (w.2.val s).2| ≤ _
    rw [abs_of_nonneg (mul_nonneg hL.le key.2.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [key.1, key.2.2]) hL.le

/-- The limit paths are small near and after their ends. -/
def Falling {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → Down v

theorem falling_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, Falling p ω :=
  transfer h1 h3 (Q := Down) (fun μ _ => by
    have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Down v} = ⋂ a, {t | ∀ v, t a = .inr v → Down v} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact (MeasurableSet.iInter fun a => inr_measurable down_measurable a).nullMeasurableSet)
    (fun w hw _ L hL v e1 e2 => down_scaled hw hL e1 e2) hp

end CriticalFK.P1785
