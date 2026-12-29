import CriticalFK.P2013Fill

/-! P2013: a limit step with two times `τ₁ < τ₂` without jump, small oscillation before `τ₁` and a dip on each side before `τ₂` (`Cuts`); the
limit sets of the beginning and of the end, their topology and their distance. -/
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2013
open S07 S09 S48 P489

/-- `V` and `Δ` are the limits of `v P` and `D P` in the unit of the disk. -/
structure Cuts (v : CornerPath) (τ₁ τ₂ : ℝ≥0) (V Δ : ℝ) : Prop where
  V0 : 0 < V
  VΔ : 20 * V < Δ
  lt : τ₁ < τ₂
  live : (τ₂ : ℝ≥0∞) < v.1
  one : ∀ a, contourAfter v a τ₁ = contourBefore v a τ₁
  two : ∀ a, contourAfter v a τ₂ = contourBefore v a τ₂
  low : ∀ a r, 1 ≤ r → r ≤ contourBefore v a τ₁ → sidePath v a 0 - V/5 ≤ contourHeight v a r
  dip : ∀ a, ∃ m, 1 ≤ m ∧ m ≤ contourBefore v a τ₂ ∧ contourHeight v a m ≤ sidePath v a 0 - 9*Δ

/-- The point of the original rim at depth `c V` below the source. -/
def lev (v : CornerPath) (V c : ℝ) (a : Side) : ℝ := 1 - c * V / sidePath v a 0

/-- The beginning, with the rim down to depth `c V`; the end; the rim below depth `c V`. -/
def start (v : CornerPath) (τ₁ : ℝ≥0) (V c : ℝ) (a : Side) : Set ℝ := Icc (lev v V c a) (contourBefore v a τ₁)
def finish (v : CornerPath) (τ₂ : ℝ≥0) (a : Side) : Set ℝ := Icc (contourBefore v a τ₂) (contourEnd v a)
def below (v : CornerPath) (V c : ℝ) (a : Side) : Set ℝ := Icc 0 (lev v V c a)

section Heights
variable {v : CornerPath} {τ₁ τ₂ : ℝ≥0} {V Δ : ℝ} (C : Cuts v τ₁ τ₂ V Δ) (hv : CornerRegular v)
include C hv

theorem Cuts.side (a : Side) : 9*Δ ≤ sidePath v a 0 := by
  obtain ⟨m, h1, -, h2⟩ := C.dip a
  linarith [P183.height_nonneg hv a (zero_le_one.trans h1)]

theorem Cuts.lam (a : Side) : 0 < sidePath v a 0 := by linarith [C.side hv a, C.V0, C.VΔ]

theorem Cuts.lev_lt {c : ℝ} (hc : 0 < c) (a : Side) : lev v V c a < 1 := by
  have := div_pos (mul_pos hc C.V0) (C.lam hv a)
  unfold lev; linarith

theorem Cuts.lev_pos {c : ℝ} (hc : c ≤ 7) (a : Side) : 0 ≤ lev v V c a := by
  have h1 : c * V ≤ 7 * V := mul_le_mul_of_nonneg_right hc C.V0.le
  have : c * V / sidePath v a 0 ≤ 1 := (div_le_one (C.lam hv a)).2 (by linarith [C.side hv a, C.V0, C.VΔ])
  unfold lev; linarith

theorem Cuts.lev_height (c : ℝ) (a : Side) : lev v V c a * sidePath v a 0 = sidePath v a 0 - c * V := by
  unfold lev; have := (C.lam hv a).ne'; field_simp

theorem Cuts.start_height {c : ℝ} (hc : 1 ≤ c) {a : Side} {r : ℝ} (hr : r ∈ start v τ₁ V c a) :
    sidePath v a 0 - c * V ≤ contourHeight v a r := by
  rcases le_total r 1 with h1 | h1
  · rw [P183.height_le_one v a h1, ← C.lev_height hv]
    exact mul_le_mul_of_nonneg_right hr.1 (C.lam hv a).le
  · have h2 : V ≤ c * V := le_mul_of_one_le_left C.V0.le hc
    linarith [C.low a r h1 hr.2, C.V0]

omit C hv in
theorem Cuts.one_le (a : Side) (t : ℝ≥0) : 1 ≤ contourBefore v a t := by
  linarith [P183.before_ge v a t, t.2]

theorem Cuts.before_end (a : Side) : contourBefore v a τ₁ < contourBefore v a τ₂ ∧ contourBefore v a τ₂ < contourEnd v a :=
  ⟨(P183.before_le_after v a τ₁).trans_lt (P183.after_lt_before v a C.lt),
    (P183.before_le_after v a τ₂).trans_lt (P183.after_lt_end hv.2.1 a C.live)⟩

theorem Cuts.start_sub {c : ℝ} (hc : c ≤ 7) (a : Side) : start v τ₁ V c a ⊆ Icc 0 (contourEnd v a) := fun _ hr =>
  ⟨(C.lev_pos hv hc a).trans hr.1, hr.2.trans ((C.before_end hv a).1.trans (C.before_end hv a).2).le⟩

theorem Cuts.finish_sub (a : Side) : finish v τ₂ a ⊆ Icc 0 (contourEnd v a) := fun _ hr =>
  ⟨zero_le_one.trans ((Cuts.one_le a τ₂).trans hr.1), hr.2⟩

theorem Cuts.below_sub {c : ℝ} (hc : 0 < c) (a : Side) : below v V c a ⊆ Icc 0 (contourEnd v a) := fun _ hr =>
  ⟨hr.1, hr.2.trans ((C.lev_lt hv hc a).le.trans (P183.one_lt_end hv a).le)⟩

/-- Beginning and end are not in contact. -/
theorem Cuts.start_finish (hp : Polarity v) {c : ℝ} (h1 : 1 ≤ c) (h7 : c ≤ 7) {u w : S07.Occurrence v}
    (hu : u.val.2 ∈ start v τ₁ V c u.val.1) (hw : w.val.2 ∈ finish v τ₂ w.val.1) : ¬ Contact v u w := by
  have hcV : c * V ≤ 7 * V := mul_le_mul_of_nonneg_right h7 C.V0.le
  refine no_contact (A := early v (lev v V c) τ₁) (B := later v τ₂) hv hp (fun a => sidePath v a 0 - c * V) (fun a => ?_)
    (fun u hu => C.start_height hv h1 hu) (early_tip (fun a => (C.lev_lt hv (by linarith) a).le) C.one) later_tip ?_ hu hw
  · linarith [C.side hv a, C.V0, C.VΔ]
  · intro a r r' hr hr'
    obtain ⟨m, m1, m2, m3⟩ := C.dip a
    have h3 : contourBefore v a τ₁ < m := by
      by_contra hcon
      linarith [C.low a m m1 (not_lt.1 hcon), C.V0, C.VΔ]
    refine ⟨m, mem_uIcc_of_le (hr.2.trans h3.le) (m2.trans hr'.1), ?_⟩
    linarith [C.V0, C.VΔ]

/-- The beginning is not in contact with the lower rim. -/
theorem Cuts.start_below (hp : Polarity v) {c c' : ℝ} (h1 : 1 ≤ c) (h7 : c ≤ 7) (hcc : c < c') {u w : S07.Occurrence v}
    (hu : u.val.2 ∈ start v τ₁ V c u.val.1) (hw : w.val.2 ∈ below v V c' w.val.1) : ¬ Contact v u w := by
  have hcV : c * V ≤ 7 * V := mul_le_mul_of_nonneg_right h7 C.V0.le
  have hcV' : c * V < c' * V := mul_lt_mul_of_pos_right hcc C.V0
  refine no_contact (A := early v (lev v V c) τ₁) (B := outer (lev v V c')) hv hp (fun a => sidePath v a 0 - c * V) (fun a => ?_)
    (fun u hu => C.start_height hv h1 hu) (early_tip (fun a => (C.lev_lt hv (by linarith) a).le) C.one)
    (outer_tip fun a => C.lev_lt hv (by linarith) a) ?_ hu hw
  · linarith [C.side hv a, C.V0, C.VΔ]
  · intro a r r' hr hr'
    refine ⟨r', right_mem_uIcc, ?_⟩
    rw [P183.height_le_one v a (hr'.2.trans (C.lev_lt hv (by linarith) a).le)]
    have h2 := mul_le_mul_of_nonneg_right hr'.2 (C.lam hv a).le
    have h3 := C.lev_height hv c' a
    dsimp only at h2 h3 ⊢
    linarith
end Heights

section Sets
variable {X : StepData} {τ₁ τ₂ : ℝ≥0} {V Δ : ℝ} (C : Cuts X.path τ₁ τ₂ V Δ) (h : StepGeometry X)
include C h

omit C in
theorem tip_one (a : Side) : branchPoint X.branch a 1 = X.branch.exploration.geometry.trunk 0 := by
  have := P183.point_state (label_of h) a (t := 0) true (by rw [ENNReal.coe_zero]; exact (label_of h).1.1) (by simp)
  rwa [show stateCoordinate (branchPath X.branch) a 0 true = 1 from (P183.no_duration_zero _ a).2] at this

omit C in
theorem icc_connected {I : Side → Set ℝ} (hI : ∀ a, I a ⊆ Icc 0 (contourEnd X.path a)) (hc : ∀ a, IsPreconnected (I a)) {z : ℂ}
    (hz : ∀ a, ∃ r ∈ I a, branchPoint X.branch a r = z) : IsConnected (skel X I) := by
  obtain ⟨r, hr, hrz⟩ := hz .left
  refine ⟨⟨z, mem_iUnion.2 ⟨.left, r, hr, hrz⟩⟩, isPreconnected_iUnion ⟨z, mem_iInter.2 fun a => ?_⟩ fun a => ?_⟩
  · obtain ⟨r, hr, hrz⟩ := hz a; exact ⟨r, hr, hrz⟩
  · exact (hc a).image _ (((label_of h).2.2.2 a).2.mono (hI a))

theorem start_connected {c : ℝ} (h0 : 0 < c) (h7 : c ≤ 7) : IsConnected (skel X (start X.path τ₁ V c)) :=
  icc_connected h (C.start_sub (label_of h).1 h7) (fun _ => isPreconnected_Icc) (z := X.branch.exploration.geometry.trunk 0)
    fun a => ⟨1, ⟨(C.lev_lt (label_of h).1 h0 a).le, Cuts.one_le a τ₁⟩, tip_one h a⟩

theorem finish_connected : IsConnected (skel X (finish X.path τ₂)) :=
  icc_connected h (C.finish_sub (label_of h).1) (fun _ => isPreconnected_Icc) (z := X.branch.parent.chart X.branch.parent.target)
    fun a => ⟨contourEnd X.path a, right_mem_Icc.2 (C.before_end (label_of h).1 a).2.le, P183.point_end (label_of h) a⟩

variable (hk : P2012.Rims X)
include hk

theorem sets_near {c : ℝ} (h0 : 0 < c) (h7 : c ≤ 7) : IsCompact (fill X (start X.path τ₁ V c)) ∧ IsConnected (fill X (start X.path τ₁ V c)) ∧
    fill X (start X.path τ₁ V c) ⊆ closedBall 0 1 :=
  have hs := C.start_sub (label_of h).1 h7
  have hc := start_connected C h h0 h7
  ⟨fill_compact h hk hs (fun _ => isCompact_Icc) hc.1, fill_connected h hk hc, fill_ball h hk hs⟩

theorem sets_far : IsCompact (fill X (finish X.path τ₂)) ∧ IsConnected (fill X (finish X.path τ₂)) ∧
    fill X (finish X.path τ₂) ⊆ closedBall 0 1 :=
  have hs := C.finish_sub (label_of h).1
  have hc := finish_connected C h
  ⟨fill_compact h hk hs (fun _ => isCompact_Icc) hc.1, fill_connected h hk hc, fill_ball h hk hs⟩

theorem near_far {c : ℝ} (h1 : 1 ≤ c) (h7 : c ≤ 7) : Disjoint (fill X (start X.path τ₁ V c)) (fill X (finish X.path τ₂)) :=
  fill_disjoint h hk (C.start_sub (label_of h).1 h7) (C.finish_sub (label_of h).1)
    fun _ _ hu hw => C.start_finish (label_of h).1 (polar_of h) h1 h7 hu hw

theorem near_below {c c' : ℝ} (h1 : 1 ≤ c) (h7 : c ≤ 7) (hcc : c < c') :
    Disjoint (fill X (start X.path τ₁ V c)) (fill X (below X.path V c')) :=
  fill_disjoint h hk (C.start_sub (label_of h).1 h7) (C.below_sub (label_of h).1 (by linarith))
    fun _ _ hu hw => C.start_below (label_of h).1 (polar_of h) h1 h7 hcc hu hw

omit hk in
theorem below_skel {c : ℝ} (h0 : 0 < c) : IsCompact (skel X (below X.path V c)) :=
  skel_compact h (C.below_sub (label_of h).1 h0) fun _ => isCompact_Icc
end Sets

end CriticalFK.P2013
