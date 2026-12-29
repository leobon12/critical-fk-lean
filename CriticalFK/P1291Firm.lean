import CriticalFK.P1291Tail
import CriticalFK.P1291Finite
import CriticalFK.P1153Node

/-! P1291: a route is firm if both sides stay macroscopic up to a short time before its end. Firm
routes form a closed set; the primary callers and their stopped entries are firm from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1291
open I01 S03 S08 S48 P656 P1153

/-- Both sides are at least `δ` at all times which are more than `ε` before the end. -/
def Firm (ε : ℝ≥0) (δ : ℝ) (p : S12.SidePath × ℝ≥0∞) : Prop :=
  ∀ q : ℝ≥0, ((q + ε : ℝ≥0) : ℝ≥0∞) < p.2 → ∀ i : Fin 2, δ ≤ p.1 q i

theorem isClosed_firm (ε : ℝ≥0) (δ : ℝ) : IsClosed {p | Firm ε δ p} := by
  refine isClosed_iff_clusterPt.2 fun p hp => ?_
  have hF : (𝓝 p ⊓ 𝓟 {p | Firm ε δ p}).NeBot := hp
  set F := 𝓝 p ⊓ 𝓟 {p | Firm ε δ p}
  have hid : Tendsto id F (𝓝 p) := inf_le_left
  have hA : ∀ᶠ x in F, Firm ε δ x := mem_inf_of_right (mem_principal_self _)
  have h1 : Tendsto (fun x : S12.SidePath × ℝ≥0∞ => x.1) F (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hid
  have h2 : Tendsto (fun x : S12.SidePath × ℝ≥0∞ => x.2) F (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hid
  intro q hq i
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  have hu : q + ε < u := ENNReal.coe_lt_coe.1 hu
  obtain ⟨η1, hη1, k1⟩ := near_right h1 q hη
  obtain ⟨m, hm, hm'⟩ := exists_between (show q < min (u - ε) (q + η1) from
    lt_min (lt_tsub_iff_right.2 hu) (lt_add_of_pos_right _ hη1))
  have hmu : m + ε < u := lt_tsub_iff_right.1 (hm'.trans_le (min_le_left _ _))
  obtain ⟨x, hx, a1, a2⟩ := (hA.and ((k1 m hm (hm'.trans_le (min_le_right _ _))).and
    (h2.eventually_const_lt hu'))).exists
  have h3 := hx m ((ENNReal.coe_lt_coe.2 hmu).trans a2) i
  have h4 := (PiLp.dist_apply_le (x.1 m) (p.1 q) i).trans_lt a1
  rw [Real.dist_eq, abs_lt] at h4
  linarith [h4.2]

theorem Firm.mono {ε : ℝ≥0} {δ δ' : ℝ} (h : δ' ≤ δ) {p} (hp : Firm ε δ p) : Firm ε δ' p :=
  fun q hq i => h.trans (hp q hq i)

/-- The same at finite size, in steps. -/
def StepFirm {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (P : ℝ)
    (ε : ℝ≥0) (δ : ℝ) : Prop :=
  ∀ n : ℕ, (n : ℝ) + ε * F05.peelingTime P ≤ (callerTrace x c).length →
    ∀ a : Side, δ * P ≤ (P661.callerSides x c n).get a

section
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {P : ℝ}
  {ε : ℝ≥0} {δ : ℝ}

theorem firm_of_steps (hP : 1 < P) (h : StepFirm x c P ε δ) : Firm ε δ (callerPath x c P,
    ENNReal.ofReal ((callerTrace x c).length / F05.peelingTime P)) := by
  have hτ := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  intro q hq i
  have hq' : (q : ℝ) + ε < (callerTrace x c).length / F05.peelingTime P := by
    rw [← ENNReal.ofReal_coe_nnreal] at hq
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).1 hq
    simpa using this
  have hn := h ⌊(q : ℝ) * F05.peelingTime P⌋₊ (by
    have h1 := (lt_div_iff₀ hτ).1 hq'
    have h2 := Nat.floor_le (show 0 ≤ (q : ℝ) * F05.peelingTime P by positivity)
    nlinarith)
  dsimp only
  rw [P661.callerPath_eq]
  fin_cases i
  · show δ ≤ P661.sidesPath P (P661.callerSides x c) q 0
    rw [path_zero hP, le_div_iff₀ hP0]; exact hn .left
  · show δ ≤ P661.sidesPath P (P661.callerSides x c) q 1
    rw [path_one hP, le_div_iff₀ hP0]; exact hn .right

theorem steps_of_held (hP : 1 < P) {s : ℝ≥0} (h : Held (callerPath x c P) s δ)
    (hs : ((callerTrace x c).length : ℝ) / F05.peelingTime P ≤ s + ε) : StepFirm x c P ε δ := by
  have hτ := P163.clock_pos hP
  intro n hn a
  rw [P661.callerPath_eq] at h
  refine held_steps hP h (Nat.le_floor ?_) a
  have := (div_le_iff₀ hτ).1 hs
  nlinarith

theorem steps_of_short (hP : 1 < P)
    (hs : ((callerTrace x c).length : ℝ) / F05.peelingTime P < ε) : StepFirm x c P ε δ := by
  have hτ := P163.clock_pos hP
  intro n hn a
  have := (div_lt_iff₀ hτ).1 hs
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- A stopped caller is as firm as the caller. -/
theorem StepFirm.stop (hP : 1 < P) (hε : 0 < ε) (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z)
    (h : StepFirm x c P ε δ) : StepFirm x (stopped c z) P ε δ := by
  have hτ := P163.clock_pos hP
  intro n hn a
  have hετ : 0 < (ε : ℝ) * F05.peelingTime P := mul_pos (by exact_mod_cast hε) hτ
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  cases hd : (stopped c z).target x with
  | none =>
    rw [show callerTrace x (stopped c z) = [] by simp [callerTrace, hd]] at hn
    simp only [List.length_nil, Nat.cast_zero] at hn
    linarith
  | some t =>
    rw [stopped_sides hc hz hd]
    obtain ⟨h1, -⟩ := stopped_trace hc hz hd
    rw [h1, List.length_drop] at hn
    refine h (l + n) ?_ a
    rcases le_total (callerTrace x c).length l with h2 | h2
    · rw [Nat.sub_eq_zero_of_le h2, Nat.cast_zero] at hn; linarith
    · rw [Nat.cast_sub h2] at hn; push_cast; linarith
end

/-- **Primary callers are firm** from some size on, if the limit path is positive before its end. -/
theorem node_firm {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hP : Tendsto p.scale atTop atTop) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) (hfin : life v ≠ ⊤)
    (hpos : ∀ t : ℝ≥0, (t : ℝ≥0∞) < life v → ∃ δ > 0, Held (path v) t δ)
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c →
      StepFirm (p.finite j ω).2.1 c (p.scale j) ε δ := by
  obtain ⟨-, h2, -⟩ := node_parts hP hv hn hfin
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  set Λ := (life v).toReal with hΛ
  have hlen := h2.eventually_lt_const (show Λ < Λ + ε / 4 by linarith)
  have htr : ∀ j c, finiteCaller (p.finite j ω) a = some c →
      requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := fun j c hc => by
    simp [requestTrace, hc]
  rcases le_or_gt Λ (3 * ε / 4) with h | h
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hlen, hP.eventually_gt_atTop 1] with j h3 h4 c hc
    rw [htr j c hc] at h3
    exact steps_of_short h4 (h3.trans_le (by linarith))
  · set s : ℝ≥0 := (Λ - 3 * ε / 4).toNNReal with hs
    set t : ℝ≥0 := (Λ - ε / 2).toNNReal with ht
    have es : (s : ℝ) = Λ - 3 * ε / 4 := Real.coe_toNNReal _ (by linarith)
    have et : (t : ℝ) = Λ - ε / 2 := Real.coe_toNNReal _ (by linarith)
    have hst : s < t := by rw [← NNReal.coe_lt_coe, es, et]; linarith
    obtain ⟨δ, hδ, hh⟩ := hpos t (by
      rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, et]
      change _ < Λ
      linarith)
    have hint := held_interior hst (half_lt_self hδ) hh
    obtain ⟨h5, -⟩ := P873.node_limit hv hn
    have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    have h6 := ((hc1.tendsto _).comp h5) (isOpen_interior.mem_nhds hint)
    refine ⟨δ / 2, by positivity, ?_⟩
    filter_upwards [hlen, hP.eventually_gt_atTop 1, h6] with j h3 h4 h7 c hc
    rw [htr j c hc] at h3
    have h8 := interior_subset h7
    simp only [Function.comp, finitePrimary, hc, Sum.elim_inr, id] at h8
    exact steps_of_held h4 h8 (by rw [es]; exact h3.le.trans (by linarith))

end CriticalFK.P1291
