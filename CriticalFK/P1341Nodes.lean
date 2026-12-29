import CriticalFK.P1160Law
import CriticalFK.P872Repair
import CriticalFK.P1291Paths

/-! P1341: the routes of the limit nodes of an extraction stay away from their targets up to every
time before their end, and have jumps in every interval of time: almost sure facts about the pair of
fans carry over, as the finite laws are the same. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open S48 I01 S07 P1160

/-- A positive path with positive left limits is bounded below on compact intervals. -/
theorem low_of_positive {f g : ℝ≥0 → ℝ} {T : ℝ≥0∞} {h : ℝ≥0} (hh : (h : ℝ≥0∞) < T)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t) (hl : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (g t)))
    (h1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → 0 < f t) (h2 : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < T → 0 < g t) :
    ∃ δ > 0, ∀ t ≤ h, δ ≤ f t := by
  suffices H : ∃ δ > 0, ∀ t ∈ Icc 0 h, δ ≤ f t by
    obtain ⟨δ, a, b⟩ := H
    exact ⟨δ, a, fun t ht => b t ⟨zero_le, ht⟩⟩
  refine isCompact_Icc.induction_on (p := fun s => ∃ δ > 0, ∀ t ∈ s, δ ≤ f t) ⟨1, one_pos, by simp⟩
    (fun s t hst ⟨δ, a, b⟩ => ⟨δ, a, fun x hx => b x (hst hx)⟩)
    (fun s t ⟨δ, a, b⟩ ⟨δ', a', b'⟩ => ⟨min δ δ', lt_min a a', fun x hx => hx.elim
      (fun hx => (min_le_left _ _).trans (b x hx)) (fun hx => (min_le_right _ _).trans (b' x hx))⟩) ?_
  intro t ht
  have htT : (t : ℝ≥0∞) < T := (ENNReal.coe_le_coe.2 ht.2).trans_lt hh
  have p1 := h1 t htT
  have e1 : ∀ᶠ s in 𝓝[≥] t, f t / 2 ≤ f s :=
    ((hr t).eventually (lt_mem_nhds (half_lt_self p1))).mono fun _ h => h.le
  rcases eq_zero_or_pos t with h0 | h0
  · refine ⟨{s | f t / 2 ≤ f s}, mem_nhdsWithin_of_mem_nhds ?_, f t / 2, half_pos p1, fun _ h => h⟩
    have : 𝓝[≥] t = 𝓝 t := by rw [h0, ← bot_eq_zero, Ici_bot, nhdsWithin_univ]
    rwa [this] at e1
  · have p2 := h2 t h0 htT
    have e2 : ∀ᶠ s in 𝓝[<] t, g t / 2 ≤ f s :=
      ((hl t h0).eventually (lt_mem_nhds (half_lt_self p2))).mono fun _ h => h.le
    refine ⟨{s | min (f t / 2) (g t / 2) ≤ f s}, mem_nhdsWithin_of_mem_nhds ?_, _,
      lt_min (half_pos p1) (half_pos p2), fun _ h => h⟩
    have e3 : ∀ᶠ s in 𝓝[<] t ⊔ 𝓝[≥] t, min (f t / 2) (g t / 2) ≤ f s :=
      eventually_sup.2 ⟨e2.mono fun _ h => (min_le_right _ _).trans h, e1.mono fun _ h => (min_le_left _ _).trans h⟩
    rwa [nhdsLT_sup_nhdsGE] at e3

/-- Lifetime, area, path: up to every time before the end both sides are bounded below. -/
def Firmly (e : Part) : Prop := ∀ m : ℕ, ∃ n : ℕ, ∀ q : ℝ≥0,
  ((q + (1 / (m + 1) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) < e.1 → ∀ i : Fin 2, 1 / (n + 1 : ℝ) ≤ e.2.2 q i

theorem closed_low (ε : ℝ≥0) (δ : ℝ) :
    IsClosed {e : Part | ∀ q : ℝ≥0, ((q + ε : ℝ≥0) : ℝ≥0∞) < e.1 → ∀ i : Fin 2, δ ≤ e.2.2 q i} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨q, hq, a, ha⟩ := hx
  obtain ⟨s, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  have h1 : q + ε < s := ENNReal.coe_lt_coe.1 h1
  have cp : Continuous fun e : Part => e.2.2 := by fun_prop
  have cl : Continuous fun e : Part => e.1 := by fun_prop
  obtain ⟨η, hη, hr⟩ := P1291.near_right (cp.tendsto x) q (sub_pos.2 ha)
  have hqs : q < s - ε := lt_tsub_iff_right.2 h1
  obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hqs (lt_add_of_pos_right q hη))
  filter_upwards [hr m hm1 (hm2.trans_le (min_le_right _ _)),
    (cl.tendsto x).eventually (lt_mem_nhds h2)] with y k1 k3
  intro hy
  have k4 := hy m ((ENNReal.coe_lt_coe.2 (lt_tsub_iff_right.1 (hm2.trans_le (min_le_left _ _)))).trans k3) a
  have k5 := PiLp.dist_apply_le (y.2.2 m) (x.2.2 q) a
  rw [Real.dist_eq] at k5
  have k6 := le_abs_self (y.2.2 m a - x.2.2 q a)
  have k1 : dist (y.2.2 m) (x.2.2 q) < δ - x.2.2 q a := k1
  linarith

theorem firmly_measurable : MeasurableSet {e : Part | Firmly e} := by
  have : {e : Part | Firmly e} = ⋂ m : ℕ, ⋃ n : ℕ, {e : Part | ∀ q : ℝ≥0,
      ((q + (1 / (m + 1) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) < e.1 → ∀ i : Fin 2, 1 / (n + 1 : ℝ) ≤ e.2.2 q i} := by
    ext e; simp [Firmly]
  rw [this]
  exact .iInter fun m => .iUnion fun n => (closed_low _ _).measurableSet

theorem limPath_firm {v : CornerPath} (hv : CornerRegular v) {L : ℝ} (hL : 0 < L) (A : ℝ≥0∞) :
    Firmly (ENNReal.ofReal (L * v.1.toReal), A, P661.limPath v L) := by
  intro m
  obtain ⟨h0, h1, -, h3, h4, -⟩ := hv
  set ε : ℝ≥0 := 1 / (m + 1) with hε
  have hε0 : (0 : ℝ) < ε := by rw [hε]; positivity
  have hx : v.1 = v.1.toNNReal := (ENNReal.coe_toNNReal h1.ne).symm
  rcases le_or_gt (L * v.1.toReal) ε with h | h
  · refine ⟨0, fun q hq => absurd hq (not_lt.2 ?_)⟩
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal, NNReal.coe_add]
    linarith [q.2]
  · have hd : 0 < v.1.toReal - ε / L := by rw [sub_pos, div_lt_iff₀ hL]; linarith
    set H : ℝ≥0 := (v.1.toReal - ε / L).toNNReal
    have eH : (H : ℝ) = v.1.toReal - ε / L := Real.coe_toNNReal _ hd.le
    have hH : (H : ℝ≥0∞) < v.1 := by
      rw [hx, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, eH, ENNReal.coe_toNNReal_eq_toReal]
      have : 0 < ε / L := div_pos hε0 hL
      linarith
    have low : ∀ a : Side, ∃ δ > 0, ∀ t ≤ H, δ ≤ sidePath v a t := fun a => by
      refine low_of_positive (g := sideLeft v a) hH (fun t => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => h4 a t ht)
      · exact continuousWithinAt_Ioi_iff_Ici.1 ((P142.cadlag_side v a).isRightContinuous t)
      · exact (P142.cadlag_side v a).tendsto_nhdsLT_leftLim t
      · have := h3 t ht
        cases a
        · exact this.1
        · exact this.2
    obtain ⟨δ1, d1, l1⟩ := low .left
    obtain ⟨δ2, d2, l2⟩ := low .right
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos hL (lt_min d1 d2))
    refine ⟨n, fun q hq i => ?_⟩
    have hq' : (q : ℝ) + ε < L * v.1.toReal := by
      have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hq
      rwa [ENNReal.coe_toReal, NNReal.coe_add] at this
    have hu : Real.toNNReal L⁻¹ * q ≤ H := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, eH, Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_le_iff₀ hL, mul_sub,
        mul_div_cancel₀ _ hL.ne']
      linarith
    refine hn.le.trans ?_
    change _ ≤ P661.limPath v L q i
    rw [P661.limPath_apply]
    fin_cases i
    · exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (l1 _ hu)) hL.le
    · exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (l2 _ hu)) hL.le

/-- What is used of a limit tree at one address. -/
def Sound (t : S12.PrimaryInput) (A : S12.Address) : Prop :=
  Good (P1311.start (t []), part (P661.nodePart (t A))) ∧ Firmly (part (P661.nodePart (t A)))

end CriticalFK.P1341
