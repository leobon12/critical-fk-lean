import CriticalFK.P472DensS

/-! P472, part 22: good samples which stay good after adding any of countably many flat functions; the jump of the side at a loop, read from the
cuts before it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07
open P114 (Same kf stq)
open P112 (Marks)
open P106 (Gen)
open P230 (rawT qT)

variable {h h' : HField} {d : MarkedD} {g g' : Geometry}

theorem Smp.same (S : Smp h' d g') (e : Same g' g) (C : Crit h g) : Smp h d g := by
  have h1 : cutReadout 2 (d, g') = cutReadout 2 (d, g) := same_run e
  exact ⟨C, S.marks, h1 ▸ S.matched, h1 ▸ S.corner, h1 ▸ S.clock⟩

theorem same_trans {g₁ g₂ g₃ : Geometry} (a : Same g₁ g₂) (b : Same g₁ g₃) : Same g₂ g₃ :=
  ⟨a.full.symm.trans b.full, a.driver.symm.trans b.driver, a.force.symm.trans b.force, a.exc.symm.trans b.exc⟩

theorem Fit.same {g₁ g₂ : Geometry} (e : Same g₁ g₂) (F : Fit d g₁) : Fit d g₂ := by
  refine ⟨F.toFit0.same e, ?_⟩
  have R := F.raw
  obtain ⟨a, b, c, e⟩ := e
  cases g₁; cases g₂
  simp only at a b c e
  subst a b c e
  exact ⟨R.zero, fun n x hx => R.cut n x hx⟩

/-- **Countably many shifts at once.** -/
theorem ae_family (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) (h6 : Q17_clock)
    (h7 : S44.CriticalReadout_measurable) (h8 : Q17_law) {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) {ι : Type} [Countable ι] {Φ : ι → HTest}
    (hΦ : ∀ i, Flat (Φ i)) :
    ∀ᵐ p ∂cutMix ρ, ∃ h g₀, Same p.2 g₀ ∧ Env h p.1 g₀ ∧ DFull p.1.1.1 ∧ ∀ i, Env h (Tj (Φ i) p.1) g₀ := by
  have a0 := ae_fit h1 h2 h3 h4 h5 h6 h7 h8 hρ
  have a1 : ∀ᵐ p ∂cutMix ρ, ∀ i, ∃ h g₀, Smp h (Tj (Φ i) p.1) g₀ ∧ Same p.2 g₀ ∧ Fit (Tj (Φ i) p.1) g₀ := ae_all_iff.2 fun i => ae_shift (hΦ i) a0
  filter_upwards [a0, a1] with p ⟨h, g₀, S, e, F⟩ b
  refine ⟨h, g₀, e, S.env F, F.parent, fun i => ?_⟩
  obtain ⟨h', g', S', e', F'⟩ := b i
  exact (S'.same (same_trans e' e) S.crit).env (F'.same (same_trans e' e))

theorem Env.good_cut (E : Env h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : Good4 (kf 2 (stateAt 2 d g x.time)) := by
  have hoff : (pinchRun 2 d g).offspring n = some (pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
  have e : (pinchChild 2 d g x).time = (quantumClock 2 d g x.time).toNNReal := rfl
  have := E.run.cut n _ hoff (by rw [e]; exact (E.smp.alive hx).2)
  rw [e] at this; unfold stq at this
  rwa [E.smp.back_at hx] at this

/-! ### Cuts before a loop -/

/-- Loops closed before the time `b`, with trunk times which tend to that of `b`. -/
theorem Crit.before (C : Crit h g) (hd : Marks d) {b : ℝ≥0} (hb : 0 < b) : ∃ (N : ℕ → ℕ) (X : ℕ → PinchDisk S05.D),
    (∀ k, rawCut 2 d g (N k) = some (X k)) ∧ (∀ k, g.clock (X k).time < g.clock b) ∧ Tendsto (fun k => g.clock (X k).time) atTop (𝓝 (g.clock b)) := by
  have h0 := C.clock_pos hb
  obtain ⟨v, -, v2, v3⟩ := exists_seq_strictMono_tendsto' h0
  have key : ∀ k, ∃ n x, rawCut 2 d g n = some x ∧ v k < g.clock x.time ∧ g.clock x.time < g.clock b := fun k => by
    obtain ⟨n, j, a, b', hn, e, T, h1, h2, h3⟩ := Smp.tour_between C (v2 k).2
    obtain ⟨m, x, hx, ht, -⟩ := C.loop_raw 2 hd hn e T
    exact ⟨m, x, hx, by rw [ht, h3]; exact h1, by rw [ht, h3]; exact h2⟩
  choose N X h1 h2 h3 using key
  exact ⟨N, X, h1, h3, tendsto_of_tendsto_of_tendsto_of_le_of_le v3 tendsto_const_nhds (fun k => (h2 k).le) fun k => (h3 k).le⟩

theorem Smp.clock_zero (S : Smp h d g) : quantumClock 2 d g 0 = 0 := by
  by_contra k
  have h3 := lt_of_le_of_ne (S.nonneg 0) (Ne.symm k)
  obtain ⟨n, hn, -, i2⟩ := S.dense le_rfl h3 (S.lt_dur 0).le
  have i3 := S.mono (show (0 : ℝ≥0) ≤ rawT d g n from zero_le)
  exact absurd i2 (not_lt.2 i3)

theorem Smp.raw_pos (S : Smp h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : 0 < x.time := by
  by_contra k
  have h4 := (S.alive hx).1
  rw [nonpos_iff_eq_zero.1 (not_lt.1 k), S.clock_zero, Real.toNNReal_zero] at h4
  exact lt_irrefl _ h4

theorem Smp.lift_tend (S : Smp h d g) {b : ℝ≥0} {t : ℕ → ℝ≥0} (h1 : ∀ k, g.clock (t k) < g.clock b)
    (h2 : Tendsto (fun k => g.clock (t k)) atTop (𝓝 (g.clock b))) :
    (∀ k, quantumClock 2 d g (t k) < quantumClock 2 d g b) ∧ Tendsto (fun k => quantumClock 2 d g (t k)) atTop (𝓝 (quantumClock 2 d g b)) := by
  have m := S.crit.tour.clock.2.1
  have lt : ∀ {s u : ℝ≥0}, g.clock s < g.clock u → quantumClock 2 d g s < quantumClock 2 d g u := fun {s u} hsu =>
    lt_of_le_of_ne (S.mono (le_of_lt (m.reflect_lt hsu))) fun k => hsu.ne ((S.eq_iff s u).1 k)
  refine ⟨fun k => lt (h1 k), tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun k => (lt (h1 k)).trans hc⟩⟩
  have hz := S.clock_zero
  -- a time with a value between
  have h4 : max c 0 < quantumClock 2 d g b ∨ quantumClock 2 d g b = 0 := by
    rcases (S.nonneg b).lt_or_eq with k | k
    · exact Or.inl (max_lt hc k)
    · exact Or.inr k.symm
  rcases h4 with h4 | h4
  swap
  · exact Eventually.of_forall fun k => absurd (lt (h1 k)) (by rw [h4]; exact not_lt.2 (S.nonneg _))
  set c' := (max c 0 + quantumClock 2 d g b) / 2 with hc'
  have c1 : max c 0 < c' := by rw [hc']; linarith
  have c2 : c' < quantumClock 2 d g b := by rw [hc']; linarith
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le : 0 ≤ b) S.cont.continuousOn
    ⟨by rw [hz]; exact (le_max_right c 0).trans c1.le, c2.le⟩
  have h5 : g.clock u < g.clock b := by
    by_contra k
    have := lt_or_eq_of_le (not_lt.1 k)
    rcases this with k | k
    · exact absurd (lt k) (not_lt.2 (by rw [hu]; exact c2.le))
    · have := (S.eq_iff b u).2 k
      rw [hu] at this; exact absurd this c2.ne'
  filter_upwards [h2.eventually (lt_mem_nhds h5)] with k hk
  calc c ≤ max c 0 := le_max_left _ _
    _ < c' := c1
    _ = quantumClock 2 d g u := hu.symm
    _ < _ := lt hk

/-- **The jump of the side at a loop**, read from cuts before it. -/
theorem Smp.jump_at (S : Smp h d g) (R : Raw d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hp : x.positive = true)
    {N : ℕ → ℕ} {X : ℕ → PinchDisk S05.D} (hX : ∀ k, rawCut 2 d g (N k) = some (X k)) (h1 : ∀ k, g.clock (X k).time < g.clock x.time)
    (h2 : Tendsto (fun k => g.clock (X k).time) atTop (𝓝 (g.clock x.time))) :
    Tendsto (fun k => sideValue (splitAt 2 d g (X k).time) x.side) atTop (𝓝 (sideValue (splitAt 2 d g x.time) x.side - x.perimeter)) := by
  have hoff : (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
  obtain ⟨a, a1, a2, a3, a4⟩ := S.matched.1 n _ hoff
  set t := (quantumClock 2 d g x.time).toNNReal with ht
  have e1 : (pinchChild 2 d g x).time = t := rfl
  have e2 : (pinchChild 2 d g x).perimeter = x.perimeter := rfl
  have e3 : (pinchChild 2 d g x).side = x.side := rfl
  have e4 : (pinchChild 2 d g x).positive = x.positive := rfl
  rw [e1] at a2 a3 a4
  rw [e2] at a3
  rw [e4] at a4
  rw [e3] at a1
  have h3 := a4.1 hp
  rw [abs_of_pos h3, ← P184.jump_eq, a1] at a3
  obtain ⟨u1, u2⟩ := S.lift_tend h1 h2
  have val : ∀ {m : ℕ} {y : PinchDisk S05.D}, rawCut 2 d g m = some y →
      (cutReadout 2 (d, g)).exploration.lengths.val (quantumClock 2 d g y.time).toNNReal = splitAt 2 d g y.time := fun {m y} hy => R.cut m y hy
  -- the left limit along the cuts
  have h5 : Tendsto (fun k => (quantumClock 2 d g (X k).time).toNNReal) atTop (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto _).comp u2, Eventually.of_forall fun k => ?_⟩
    exact (Real.toNNReal_lt_toNNReal_iff ((S.nonneg _).trans_lt (u1 k))).2 (u1 k)
  have h6 := ((cutReadout 2 (d, g)).exploration.lengths.2.tendsto_nhdsLT_leftLim t).comp h5
  have hc : Continuous fun z : Split => sideValue z x.side := by
    cases x.side
    · exact continuous_fst
    · exact continuous_snd
  have h7 := (hc.tendsto _).comp h6
  have h8 : sideValue (Function.leftLim (cutReadout 2 (d, g)).exploration.lengths.val t) x.side = sideValue (splitAt 2 d g x.time) x.side - x.perimeter := by
    rw [← val hx, a3]
    have : ∀ (z : LengthPath) (i : Bool), sideValue (Function.leftLim z.val t) i = sideValue (z.val t) i - sideValue (S05.jump z t) i := fun z i => by
      unfold S05.jump S05.pre
      cases i
      · show _ = (z.val t).1 - ((z.val t).1 - (Function.leftLim z.val t).1); simp [sideValue]
      · show _ = (z.val t).2 - ((z.val t).2 - (Function.leftLim z.val t).2); simp [sideValue]
    exact this _ _
  rw [h8] at h7
  refine h7.congr fun k => ?_
  show sideValue ((cutReadout 2 (d, g)).exploration.lengths.val _) _ = _
  rw [val (hX k)]

end CriticalFK.P472
