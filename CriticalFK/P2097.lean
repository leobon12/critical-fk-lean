import CriticalFK.P2097Limit
import CriticalFK.P2012Plan

/-! P2097: `P2012.Gap2`: along a subsequence the disk in use is the detached disk of one jump, and this jump is a gate. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2097
open I01 S08 S09 P579 P1491 P2012 P2013

variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}

/-- The side of the protected half. -/
def bside (e : PassageCase) : F14.Side := if e.half.coordinate = 0 then .left else .right

theorem idx_bside : idx (bside e) = e.half.coordinate := by
  unfold idx bside
  rcases Fin.exists_fin_two.1 ⟨e.half.coordinate, rfl⟩ with h | h <;> rw [h] <;> simp

theorem cont_bside : continuumSide (bside e) = sideOf e.half.coordinate := by
  unfold sideOf bside
  split_ifs <;> rfl

section Numbers
variable (S : Stage red d e ρ w J h τ s X view σ)
include S

theorem recd (n : ℕ) : Rec e (ρ n) (unitPerimeter (ρ n)) (w n).2 := rec_of S.valid (S.tested n)

theorem flow {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ l, Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l := by
  refine exists_flow S.traced hU S.clock (fun n => ?_) ?_ fun n u hu => (drew_main (S.joined n)).fill hu
  · have h1 : 1 < (w n).2.trace.perimeter := one_of fun h0 => by
      have h2 := (recd S n).cut.2
      rw [h0] at h2; exact absurd h2 (Nat.not_lt_zero _)
    exact_mod_cast h1
  · filter_upwards [S.traced.target] with n h1
    exact ⟨h1.1, h1.2, steps_lengths _ (w n).2.main (w n).2.target (w n).2.coins h1.1 h1.2⟩

theorem all_readable : ∀ᶠ n in atTop, Readable (w n).2 := S.traced.target.mono fun _ h1 => readable h1.1 h1.2

theorem tau_pos : 0 < τ := by
  have h1 := (Nat.zero_le _).trans_lt (recd S 0).cut.1
  rw [S.base 0, Nat.floor_pos] at h1
  have h2 := (recd S 0).hr
  have h3 : (0:ℝ) < τ := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  exact_mod_cast h3

theorem outs : 0 < e.regime.outerBefore ∧ 0 < e.regime.outerAfter := by
  obtain ⟨h1, h2, -⟩ := S.valid.1
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h2
  exact ⟨h1.trans h3, h1.trans h4⟩
end Numbers

section Clock
variable {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0} (S : Stage red d e ρ w J h τ s X view σ)
  (F : Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l)
include S F

omit F in
theorem at_coe {q : ℚ} (hq : 0 ≤ q) : (at' s q : ℝ) = q / s :=
  Real.coe_toNNReal _ (div_nonneg (by exact_mod_cast hq) S.traced.size_pos.le)

theorem base_time : Tendsto (fun n => ((w n).2.base : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (at' s τ : ℝ)) :=
  (F.cut_ratio S.clock (tau_pos S)).congr fun n => by rw [S.base n]

theorem past_time : Tendsto (fun n => (((w n).2.base - outerCut e (ρ n) false : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U
    (𝓝 (((τ - e.regime.outerBefore : ℚ) : ℝ) / s)) := by
  have h1 := (base_time S F).sub (F.cut_ratio S.clock (outs S).1)
  have e1 : (at' s τ : ℝ) - (cutTime s e.regime.outerBefore : ℝ) = ((τ - e.regime.outerBefore : ℚ) : ℝ) / s := by
    rw [at_coe S (tau_pos S).le, show (cutTime s e.regime.outerBefore : ℝ) = _ from at_coe S (outs S).1.le]
    push_cast; ring
  rw [e1] at h1
  refine h1.congr fun n => ?_
  rw [Nat.cast_sub (recd S n).cut.1.le, sub_div]; rfl

theorem future_time : Tendsto (fun n => (((w n).2.base + outerCut e (ρ n) true : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U
    (𝓝 (T₂ e τ s : ℝ)) := by
  have h1 := (base_time S F).add (F.cut_ratio S.clock (outs S).2)
  have e1 : (T₂ e τ s : ℝ) = (at' s τ : ℝ) + (cutTime s e.regime.outerAfter : ℝ) := by
    rw [at_coe S (tau_pos S).le, show (cutTime s e.regime.outerAfter : ℝ) = _ from at_coe S (outs S).2.le,
      show (T₂ e τ s : ℝ) = _ from at_coe S (add_pos (tau_pos S) (outs S).2).le]
    push_cast; ring
  rw [e1]
  refine h1.congr fun n => ?_
  rw [Nat.cast_add, add_div]; rfl

/-- The height at the base. -/
theorem base_height (C : Cut e τ s X) (b : F14.Side) :
    Tendsto (fun n => len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n b (w n).2.base) U (𝓝 (mid τ s X (continuumSide b))) := by
  have hq := tau_pos S
  have h1 : (at' s τ : ℝ≥0∞) < X.path.1 := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal
    (div_le_div_of_nonneg_right (by have := S.valid.1.1; push_cast; have : (0:ℝ) < e.regime.eta := by exact_mod_cast this
                                    linarith) S.traced.size_pos.le))) C.live
  obtain ⟨p, hp⟩ := to_mid F (base_time S F) h1
  have h2 := F.mid_side hp b
  have h3 : S07.sideJump X.path (continuumSide b) (at' s τ) = 0 := by
    by_contra h4
    exact S.quiet τ hq _ ⟨Real.toNNReal_pos.2 (div_pos (by exact_mod_cast hq) S.traced.size_pos), h1, h4⟩
  have h4 : stateHeight X.path (continuumSide b) (at' s τ) p = mid τ s X (continuumSide b) := by
    unfold S07.sideJump at h3
    unfold stateHeight mid
    split_ifs <;> linarith
  rwa [h4] at h2

/-- The bounds of the samples in the unit of the disk. -/
theorem bound_limit (C : Cut e τ s X) (κ : ℝ) :
    Tendsto (fun n => len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n (bside e) (w n).2.base +
      κ * unitPerimeter (ρ n) / (drawnMain red (w n).2 (J n)).trace.perimeter) U (𝓝 (mid τ s X (sideOf e.half.coordinate) + κ / s)) := by
  have h1 := (base_height S F C (bside e)).add (F.unit_ratio.const_mul κ)
  rw [cont_bside, mul_one_div] at h1
  exact h1.congr fun n => by rw [mul_div_assoc]

omit S F in
theorem len_rise (n u : ℕ) : len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n (bside e) u =
    len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n (bside e) (w n).2.base +
      (rise e (w n).2 u : ℝ) / (drawnMain red (w n).2 (J n)).trace.perimeter := by
  rw [Flow.len_zero n (bside e) u, Flow.len_zero n (bside e) (w n).2.base, idx_bside, add_assoc, ← add_div]
  unfold rise
  push_cast
  change _ + _ = _ + (_ + (_ - (((drawnMain red (w n).2 (J n)).trace.path ((w n).2.base : ℕ) e.half.coordinate : ℤ) : ℝ))) / _
  rw [add_sub_cancel]; rfl

omit S in
theorem ge_of_rise {κ : ℝ} {n u : ℕ} (hu : κ * unitPerimeter (ρ n) < rise e (w n).2 u) :
    len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n (bside e) (w n).2.base +
      κ * unitPerimeter (ρ n) / (drawnMain red (w n).2 (J n)).trace.perimeter ≤
    len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n (bside e) u := by
  rw [len_rise n u]
  exact add_le_add_right (div_le_div_of_nonneg_right hu.le (F.pos n).le) _

omit S in
theorem le_of_rise {κ : ℝ} {n u : ℕ} (hu : (rise e (w n).2 u : ℝ) < κ * unitPerimeter (ρ n)) :
    len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n (bside e) u ≤
    len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n (bside e) (w n).2.base +
      κ * unitPerimeter (ρ n) / (drawnMain red (w n).2 (J n)).trace.perimeter := by
  rw [len_rise n u]
  exact add_le_add_right (div_le_div_of_nonneg_right hu.le (F.pos n).le) _

omit F in
theorem past_pos : 0 < τ - e.regime.outerBefore := by
  by_contra hc
  have h1 : (τ : ℝ) ≤ e.regime.outerBefore := by exact_mod_cast (by linarith [not_lt.1 hc] : τ ≤ e.regime.outerBefore)
  have h2 := (recd S 0).cut.1
  rw [S.base 0] at h2
  exact absurd h2 (not_lt.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_right h1 (recd S 0).hr.le)))

theorem past_lim : Tendsto (fun n => (((w n).2.base - outerCut e (ρ n) false : ℕ) : ℝ) /
    F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (T₁ e τ s : ℝ)) := by
  rw [show (T₁ e τ s : ℝ) = _ from at_coe S (past_pos S).le]
  exact past_time S F

omit S F in
theorem half_of (hk : e.kind ≠ .none) : half e = some (sideOf e.half.coordinate, e.half.forward) := by
  unfold half; rw [ite_eq_right hk]

omit S F in
theorem ten : 10 * (e.regime.D : ℝ) / s = 10 * DD e s := by unfold DD; ring

/-- The initial wall. -/
theorem wall_gate (C : Cut e τ s X) (hk : e.kind = .initialWall) :
    Gated e τ s X (fun n => (w n).2) ρ σ 0 1 := by
  have hb := S.traced.geometry.2.2.1
  have hf := S.valid.2.2.2.2.1 (.inr hk)
  have hP := half_of (e := e) (by rw [hk]; decide)
  rw [hf] at hP
  have hT : 0 < T₁ e τ s := Real.toNNReal_pos.2 (div_pos (by exact_mod_cast past_pos S) S.traced.size_pos)
  have hK := between F (i₁ := fun _ => 0) (t₁ := 0) (b := bside e) (by simp) (past_lim S F) (bound_limit S F C (10 * (e.regime.D : ℝ)))
    (Eventually.of_forall fun n u _ hu => ge_of_rise F (by
      obtain ⟨k1, k2⟩ := (recd S n).wall hk u hu
      exact over_clear k1 k2))
  rw [cont_bside, ten] at hK
  have hb1 := C.win.bounds hb (sideOf e.half.coordinate)
  have lin : ∀ r ≤ 1, ht X.branch (sideOf e.half.coordinate) r = r * S07.sidePath X.path (sideOf e.half.coordinate) 0 := fun r hr => ite_eq_left hr
  refine ⟨fun a ha => ?_, fun a ha => ?_, ⟨fun a b hab => .inr ⟨rfl, rfl⟩, fun a ha => ?_, fun a ha => ?_⟩, fun hh => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · obtain rfl : sideOf e.half.coordinate = a := by rw [hP] at ha; simpa using ha
    refine ⟨le_rfl, zero_lt_one, hb1.1, ?_, fun r hr => ?_, fun t p hp h1 => ?_⟩
    · obtain ⟨r, hr, h1⟩ := C.right (sideOf e.half.coordinate) (by rw [hP]; simp)
      have h2 := C.win.bounds hb (sideOf e.half.coordinate)
      have h3 := C.lo_lt (sideOf e.half.coordinate)
      have h4 : inn₁ e τ s X (sideOf e.half.coordinate) ≤ inn₂ e τ s X (sideOf e.half.coordinate) := by
        obtain ⟨q, hq, -⟩ := C.base (sideOf e.half.coordinate); exact hq.1.trans hq.2
      rw [lin 0 zero_le_one, zero_mul]
      exact (ht_nonneg hb _ (by linarith [hr.1])).trans h1
    · refine contour_ge hb.1 hT C.win.live.bot_lt (fun q h1 h2 h3 => hK q h1 h2 h3) ?_ (hr.2.trans_eq (C.win.lo _).1) (by linarith [hr.2])
      exact (P183.no_duration_zero _ _).2.trans_le hr.1
    · linarith [(tip_mem hb hp).1, h1.2]
  · rw [hP] at ha; simp at ha
  · obtain rfl : sideOf e.half.coordinate = a := by rw [hP] at ha; simpa using ha
    intro r hr r' hr' hrr
    rw [lin r hr.2, lin r' hr'.2]
    refine mul_le_mul_of_nonneg_right hrr ?_
    have := ht_nonneg hb (sideOf e.half.coordinate) (r := 1) zero_le_one
    rwa [lin 1 le_rfl, one_mul] at this
  · rw [hP] at ha; simp at ha
  · simp [PassageCase.hasHelper, hk] at hh

omit S F in
theorem dd_pos (S : Stage red d e ρ w J h τ s X view σ) : 0 < DD e s := by linarith [S.nums.1, S.nums.2]

omit S F in
theorem ext_ge (S : Stage red d e ρ w J h τ s X view σ) : 10 * (e.regime.D : ℝ) / s ≤ (e.regime.exterior : ℝ) / s :=
  div_le_div_of_nonneg_right (P1930.reals S.valid.1).2.2.1.le S.traced.size_pos.le

/-- Gain: the jump of the disk in use is a gate in the past. -/
theorem gain_gate (C : Cut e τ s X) (hh : e.hasHelper = true) (hf : e.half.forward = false) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : X.piece j = some c) (hσ : ∀ n, σ j n = ((w n).2.aperture e (ρ n)).step) :
    ∃ g₀ g₁ : ℝ, Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁ := by
  have hb := S.traced.geometry.2.2.1
  have hP := half_of (e := e) (P1930.kind_ne hh).2.1
  rw [hf] at hP
  set a := sideOf e.half.coordinate with ha
  have hD := dd_pos S
  have hE := ext_ge S
  rw [ten] at hE
  have hs := S.traced.size_pos
  have num : ∀ᶠ n in U, ((w n).2.aperture e (ρ n)).step ≤ (w n).2.base - outerCut e (ρ n) false ∧
      (rise e (w n).2 ((w n).2.aperture e (ρ n)).step : ℝ) < -((e.regime.exterior : ℝ) * unitPerimeter (ρ n)) ∧
      ∀ u, ((w n).2.aperture e (ρ n)).step < u → u ≤ (w n).2.base - outerCut e (ρ n) false → (e.regime.exterior : ℝ) * unitPerimeter (ρ n) < rise e (w n).2 u := by
    filter_upwards [F.ultra (all_readable S)] with n hn
    obtain ⟨q, hq⟩ := P1930.raw_of S.valid.1 hh (S.tested n).1
    exact gain hn hq S.valid hh hf
  obtain ⟨a', hpc⟩ := pc_exists S.traced.geometry hc
  have hj' := hpc.2.jump
  have tA := F.step_time hc
  simp only [hσ] at tA
  have hle : c.time ≤ T₁ e τ s := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto tA (past_lim S F) (num.mono fun n hn =>
    div_le_div_of_nonneg_right (by exact_mod_cast hn.1) (P165.time_pos (F.one n)).le))
  have hlt : c.time < T₁ e τ s := lt_of_le_of_ne hle fun h1 => S.quiet _ (past_pos S) a' (by rw [show Real.toNNReal _ = c.time from h1.symm]; exact hj')
  have hl : (c.time : ℝ≥0∞) < X.path.1 := hj'.2.1
  have hK := between F (b := bside e) tA (past_lim S F) (bound_limit S F C (e.regime.exterior : ℝ))
    (num.mono fun n hn u h1 h2 => ge_of_rise F (hn.2.2 u h1 h2))
  rw [cont_bside] at hK
  have hK' : ∀ t, c.time < t → t < T₁ e τ s → (t : ℝ≥0∞) < X.path.1 → mid τ s X a + 10 * DD e s ≤ S07.sidePath X.path a t :=
    fun t h1 h2 h3 => (add_le_add_right hE _).trans (hK t h1 h2 h3)
  have hup : mid τ s X a + 10 * DD e s ≤ S07.sidePath X.path a c.time := right_ge hlt hl hK'
  obtain ⟨p, hp⟩ := to_mid F tA hl
  have hlow : stateHeight X.path a c.time p ≤ mid τ s X a - 10 * DD e s := by
    have h1 := F.mid_side hp (bside e)
    rw [cont_bside] at h1
    have h2 := le_of_tendsto_of_tendsto h1 (bound_limit S F C (-(e.regime.exterior : ℝ))) (num.mono fun n hn => le_of_rise F (by
      rw [neg_mul]; exact hn.2.1))
    rw [neg_div] at h2
    linarith
  have hdn : S07.sideLeft X.path a c.time ≤ mid τ s X a - 10 * DD e s := by
    cases p
    · simpa [stateHeight] using hlow
    · exfalso
      have h3 : S07.sidePath X.path a c.time ≤ mid τ s X a - 10 * DD e s := by simpa [stateHeight] using hlow
      linarith
  have hj : S07.IsJump X.path (c.time, a) := ⟨hj'.1, hl, by unfold S07.sideJump; intro h0; linarith⟩
  rw [one_side hb.1 hj' hj] at hpc
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 hj
  obtain ⟨t1, t2⟩ := P142.height_tips (a := a) hb.1 hl
  refine ⟨bef X.branch a c.time, aft X.branch a c.time, fun a₁ h1 => ?_, fun a₁ h1 => ?_, ⟨fun a₁ b h1 => .inl ⟨c.time, ?_⟩, fun a₁ h1 => ?_,
    fun a₁ h1 => ?_⟩, fun _ => ⟨j, c, hpc, hσ, fun _ => ⟨rfl, rfl⟩, fun h1 => ?_⟩, fun h1 => absurd h1 (P1930.kind_ne hh).2.2⟩
  · obtain rfl : a = a₁ := by rw [hP] at h1; simpa using h1
    have hlo := C.win.lo a
    have hbd := C.win.bounds hb a
    refine ⟨by linarith, b2, ?_, t1.trans_le hdn, fun r hr => ?_, fun t p hp => no_tip hp⟩
    · rw [hlo.1]; exact (P183.after_lt_before _ a hlt).le
    · exact contour_ge hb.1 hlt hl hK' hr.1 (hr.2.trans_eq hlo.1) (by linarith [hr.2])
  · rw [hP] at h1; simp at h1
  · obtain rfl : a = a₁ := by rw [hP] at h1; simp at h1; exact h1.1
    exact ⟨⟨hl, .inl rfl⟩, ⟨hl, .inr rfl⟩⟩
  · obtain rfl : a = a₁ := by rw [hP] at h1; simpa using h1
    exact aperture_up hb.1 hj (show S07.sideLeft X.path a c.time ≤ S07.sidePath X.path a c.time by linarith)
  · rw [hP] at h1; simp at h1
  · rw [hf] at h1; cases h1

/-- Loss: the jump of the disk in use is a gate in the future. -/
theorem loss_gate (C : Cut e τ s X) (hh : e.hasHelper = true) (hf : e.half.forward = true) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : X.piece j = some c) (hσ : ∀ n, σ j n = ((w n).2.aperture e (ρ n)).step) :
    ∃ g₀ g₁ : ℝ, Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁ := by
  have hb := S.traced.geometry.2.2.1
  have hP := half_of (e := e) (P1930.kind_ne hh).2.1
  rw [hf] at hP
  set a := sideOf e.half.coordinate with ha
  have hD := dd_pos S
  have hE := ext_ge S
  rw [ten] at hE
  have hs := S.traced.size_pos
  have num : ∀ᶠ n in U, (w n).2.base + outerCut e (ρ n) true ≤ ((w n).2.aperture e (ρ n)).step ∧
      (rise e (w n).2 (((w n).2.aperture e (ρ n)).step + 1) : ℝ) < -((e.regime.exterior : ℝ) * unitPerimeter (ρ n)) ∧
      ∀ u, (w n).2.base + outerCut e (ρ n) true ≤ u → u ≤ ((w n).2.aperture e (ρ n)).step → (e.regime.exterior : ℝ) * unitPerimeter (ρ n) < rise e (w n).2 u := by
    filter_upwards [F.ultra (all_readable S), F.ultra (S.traced.jump j c hc 1 one_pos)] with n hn h1
    obtain ⟨q, hq⟩ := P1930.raw_of S.valid.1 hh (S.tested n).1
    obtain ⟨g1, g2, g3⟩ := loss hn hq S.valid hh hf
    exact ⟨g1, g2 (hσ n ▸ h1.1), g3⟩
  obtain ⟨a', hpc⟩ := pc_exists S.traced.geometry hc
  have hj' := hpc.2.jump
  have tA := F.step_time hc
  simp only [hσ] at tA
  have hle : T₂ e τ s ≤ c.time := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (future_time S F) tA (num.mono fun n hn =>
    div_le_div_of_nonneg_right (by exact_mod_cast hn.1) (P165.time_pos (F.one n)).le))
  have hlt : T₂ e τ s < c.time := lt_of_le_of_ne hle fun h1 => S.quiet _ (add_pos (tau_pos S) (outs S).2) a' (by
    rw [show Real.toNNReal _ = c.time from h1]; exact hj')
  have hl : (c.time : ℝ≥0∞) < X.path.1 := hj'.2.1
  have hl2 : (T₂ e τ s : ℝ≥0∞) < X.path.1 := (ENNReal.coe_lt_coe.2 hlt).trans hl
  have hK := between F (b := bside e) (future_time S F) tA (bound_limit S F C (e.regime.exterior : ℝ))
    (num.mono fun n hn u h1 h2 => ge_of_rise F (hn.2.2 u h1.le h2))
  rw [cont_bside] at hK
  have hK' : ∀ t, T₂ e τ s < t → t < c.time → (t : ℝ≥0∞) < X.path.1 → mid τ s X a + 10 * DD e s ≤ S07.sidePath X.path a t :=
    fun t h1 h2 h3 => (add_le_add_right hE _).trans (hK t h1 h2 h3)
  have hup : mid τ s X a + 10 * DD e s ≤ S07.sideLeft X.path a c.time := left_ge hlt hl.le hK'
  have tA' : Tendsto (fun n => ((((w n).2.aperture e (ρ n)).step + 1 : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U
      (𝓝 (c.time : ℝ)) := by
    have h0 : Tendsto (fun n => 1 / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds (P33.tendsto_peelingTime.comp F.lim)
    have h1 := tA.add h0
    rw [add_zero] at h1
    exact h1.congr fun n => by rw [← add_div]; push_cast; rfl
  obtain ⟨p, hp⟩ := to_mid F tA' hl
  have hlow : stateHeight X.path a c.time p ≤ mid τ s X a - 10 * DD e s := by
    have h1 := F.mid_side hp (bside e)
    rw [cont_bside] at h1
    have h2 := le_of_tendsto_of_tendsto h1 (bound_limit S F C (-(e.regime.exterior : ℝ))) (num.mono fun n hn => le_of_rise F (by
      rw [neg_mul]; exact hn.2.1))
    rw [neg_div] at h2
    linarith
  have hdn : S07.sidePath X.path a c.time ≤ mid τ s X a - 10 * DD e s := by
    cases p
    · exfalso
      have h3 : S07.sideLeft X.path a c.time ≤ mid τ s X a - 10 * DD e s := by simpa [stateHeight] using hlow
      linarith
    · simpa [stateHeight] using hlow
  have hj : S07.IsJump X.path (c.time, a) := ⟨hj'.1, hl, by unfold S07.sideJump; intro h0; linarith⟩
  rw [one_side hb.1 hj' hj] at hpc
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 hj
  obtain ⟨t1, t2⟩ := P142.height_tips (a := a) hb.1 hl
  refine ⟨aft X.branch a c.time, bef X.branch a c.time, fun a₁ h1 => ?_, fun a₁ h1 => ?_, ⟨fun a₁ b h1 => .inl ⟨c.time, ?_⟩, fun a₁ h1 => ?_,
    fun a₁ h1 => ?_⟩, fun _ => ⟨j, c, hpc, hσ, fun h1 => ?_, fun _ => ⟨rfl, rfl⟩⟩, fun h1 => absurd h1 (P1930.kind_ne hh).2.2⟩
  · rw [hP] at h1; simp at h1
  · obtain rfl : a = a₁ := by rw [hP] at h1; simpa using h1
    have hhi : high e τ s X a = bef X.branch a (T₂ e τ s) ∧ high e τ s X a = aft X.branch a (T₂ e τ s) := by
      rcases C.win.hi with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2 a
      · exact absurd hl2 (not_lt.2 h2)
    refine ⟨b3.le, b2, ?_, t2.trans_le hdn, fun r hr => ?_, fun t p hp => no_tip hp⟩
    · rw [hhi.2]; exact (P183.after_lt_before _ a hlt).le
    · exact contour_ge hb.1 hlt hl2 hK' (hhi.2.symm.trans_le hr.1) hr.2 (hr.2.trans_lt (b2.trans b3))
  · obtain rfl : a = a₁ := by rw [hP] at h1; simp at h1; exact h1.1
    exact ⟨⟨hl, .inr rfl⟩, ⟨hl, .inl rfl⟩⟩
  · rw [hP] at h1; simp at h1
  · obtain rfl : a = a₁ := by rw [hP] at h1; simpa using h1
    exact aperture_down hb.1 hj (show S07.sidePath X.path a c.time ≤ S07.sideLeft X.path a c.time by linarith)
  · rw [hf] at h1; cases h1
end Clock

/-- The step of the disk in use is one of finitely many jumps. -/
theorem steps_finite (S : Stage red d e ρ w J h τ s X view σ) (hh : e.hasHelper = true) :
    ∃ T : Finset ℕ, (∀ j ∈ T, (X.piece j).isSome) ∧ ∀ᶠ n in atTop, ∃ j ∈ T, σ j n = ((w n).2.aperture e (ρ n)).step := by
  have hD := dd_pos S
  have hs := S.traced.size_pos
  obtain ⟨T, h1, h2⟩ := S.traced.others (DD e s / 2) (half_pos hD)
  refine ⟨T, h1, ?_⟩
  have h3 := (S.traced.size.inv₀ hs.ne').const_mul (e.regime.D : ℝ)
  have h4 : DD e s / 2 < (e.regime.D : ℝ) * s⁻¹ := by
    rw [← div_eq_mul_inv]; exact half_lt_self hD
  filter_upwards [h2, h3.eventually_const_lt h4, (S.traced.per_tendsto S.clock).eventually_gt_atTop 0] with n h5 h6 h7
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ := P1930.raw_of S.valid.1 hh (S.tested n).1
  have h8 := (h5 _ (P1930.step_le hq S.valid hh) hc).1
  have h9 : ((drawnMain red (w n).2 (J n)).child ((w n).2.aperture e (ρ n)).step).filling = (w n).2.offspring e (ρ n) :=
    (P1930.disks (S.joined n) hq S.valid hh).filling
  rw [h9] at h8
  rw [inv_div, ← mul_div_assoc] at h6
  have := div_le_div_of_nonneg_right (large hq S.valid).le h7.le
  linarith

theorem Gap2_of : CriticalFK.P2012.Gap2 := by
  intro red d e ρ w J h τ s X view σ S C
  have same : ∀ {g₀ g₁ : ℝ}, Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ g₀ g₁ : ℝ,
      Gated e τ s X (fun n => (w (θ n)).2) (fun n => ρ (θ n)) (fun j n => σ j (θ n)) g₀ g₁ := fun H => ⟨id, strictMono_id, _, _, H⟩
  by_cases h0 : e.kind = .none
  · have hP : half e = none := by unfold half; rw [ite_eq_left h0]
    refine same (g₀ := 0) (g₁ := 1) ⟨fun a ha => ?_, fun a ha => ?_, ⟨fun a b ha => ?_, fun a ha => ?_, fun a ha => ?_⟩, fun hh => ?_, fun _ => ⟨rfl, rfl⟩⟩
    · rw [hP] at ha; cases ha
    · rw [hP] at ha; cases ha
    · rw [hP] at ha; cases ha
    · rw [hP] at ha; cases ha
    · rw [hP] at ha; cases ha
    · simp [PassageCase.hasHelper, h0] at hh
  by_cases h1 : e.kind = .initialWall
  · obtain ⟨l, F⟩ := flow S (U := Ultrafilter.of atTop) (Ultrafilter.of_le _)
    exact same (wall_gate S F C h1)
  have hh : e.hasHelper = true := by
    have h2 := S.valid.2.2.1
    unfold PassageCase.hasHelper
    cases hk : e.kind <;> simp_all
  obtain ⟨T, h2, h3⟩ := steps_finite S hh
  obtain ⟨j, hj, h4⟩ : ∃ j ∈ T, ∃ᶠ n in atTop, σ j n = ((w n).2.aperture e (ρ n)).step := by
    by_contra hc
    push Not at hc
    have h5 := (Filter.eventually_all_finset T).2 fun j hj => hc j hj
    obtain ⟨n, ⟨j, hj, h6⟩, h7⟩ := (h3.and h5).exists
    exact h7 j hj h6
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h2 j hj)
  obtain ⟨θ, hθ, h5⟩ := Filter.extraction_of_frequently_atTop h4
  refine ⟨θ, hθ, ?_⟩
  have S' := S.comp hθ
  obtain ⟨l, F⟩ := flow S' (U := Ultrafilter.of atTop) (Ultrafilter.of_le _)
  cases hf : e.half.forward
  · exact gain_gate S' F C hh hf hc h5
  · exact loss_gate S' F C hh hf hc h5

end CriticalFK.P2097
#print axioms CriticalFK.P2097.Gap2_of
