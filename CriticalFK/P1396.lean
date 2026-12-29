import CriticalFK.P1396Run
import CriticalFK.P1393
import CriticalFK.P581Charge

/-! P1396 (Gap8 of the plan P575): the first run which consumes a slot at distance zero from the
target has a strict descending record at bounded scaled error from the depth of the target. Before
the limit this is a deterministic fact on the slots of one disk; the bound two passes to the limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1396
open I01 F14 S19 P587 P580

/-- The slot of a label is a slot of the child. -/
lemma slot_lt (z : HelperSample) {u : ℕ} {H : ℤ} {y : ℕ} (h : z.trace.apertureSlot u H = some y) :
    y < (z.trace.fillingAt u).1 := by
  have hT : z.trace = balancedTrace z.main.code := rfl
  cases hx : z.trace.steps[u]?.map Prod.fst with
  | none =>
    unfold SegmentTrace.apertureSlot at h
    rw [hx] at h
    dsimp only at h
    split_ifs at h with h1
    obtain ⟨rfl,h2,h3⟩ := h1
    have hv : ValidWord z.trace.perimeter (z.trace.steps.map Prod.fst) := by
      rw [hT, P574.trace_word]; exact run_valid _ _ _ (code_facts z.main.disk.1 z.main.disk.2).1
    have hw := width z.trace hv le_rfl
    have hJ : (z.trace.fillingAt z.trace.steps.length).1 =
        endPerimeter z.trace.perimeter (z.trace.steps.map Prod.fst) := by
      rw [hT, disk_perimeter z.main, ← hT]
      conv_lhs => rw [← List.length_map (f := Prod.fst) (as := z.trace.steps)]
      exact child_end _ _
    rw [List.take_of_length_le (by simp), ← hJ] at hw
    have := Option.some.inj h
    omega
  | some x =>
    have hJ : (z.trace.fillingAt u).1 = x.child := by
      rw [hT]
      refine (disk_perimeter z.main u).trans (child_get _ _ _ _ ?_)
      rw [List.getElem?_map, ← hx, hT]
    rw [hJ]
    unfold SegmentTrace.apertureSlot at h
    rw [hx] at h
    rcases x with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side <;> dsimp only at h <;>
      split_ifs at h with h1 <;> have h2 := Option.some.inj h
    · simp only [Step.child]; omega
    · simp only [Step.child]; omega
    · rw [← h2]; exact (inner_cast h1.1 _).1
    · have h3 : 0 < runs.reverse.sum := by rw [List.sum_reverse]; exact h1.1
      rw [← h2]
      have := (inner_cast h3 (z.trace.floor u - H).toNat).1
      rwa [List.sum_reverse] at this

lemma lt_of_div {x : ℝ≥0∞} {P : ℝ} {m : ℝ} (hP : 0 < P) (h : ENNReal.ofReal m < x / ENNReal.ofReal P) :
    ENNReal.ofReal (m*P) < x := by
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hP).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul' hP.le] at h
  exact h

variable {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2} {past : Bool}

/-- A run which consumes near the target, but does not start near it and is the first such run,
has a finite ladder error, at most two units. -/
theorem ladder_le (hP : 1 ≤ P) {k : ℕ}
    (hc : (helperReading z t r P a i past k).consumption < 1)
    (hs : ENNReal.ofReal 2 < (helperReading z t r P a i past k).seedDistance)
    (hb : ∀ k' < k, ENNReal.ofReal 2 < (helperReading z t r P a i past k').consumption) :
    (helperReading z t r P a i past k).ladder ≤ 2 := by
  have hP0 : 0 < P := by linarith
  by_cases hA : (readAperture z t r a i past).kind = .none ∨
      (readAperture z t r a i past).kind = .initialWall
  · exfalso
    unfold readAperture at hA
    unfold helperReading at hc
    dsimp only at hc
    rw [ite_eq_left hA] at hc
    exact absurd hc (by simp [noReading])
  cases hy : z.trace.apertureSlot (readAperture z t r a i past).step
      (z.trace.label (t a).toNat i) with
  | none =>
    exfalso
    unfold readAperture at hA hy
    unfold helperReading at hc
    dsimp only at hc
    rw [ite_eq_right hA, hy] at hc
    exact absurd hc (by simp [noReading])
  | some y =>
    rw [consumption_read hA hy] at hc
    have hs' : ENNReal.ofReal 2 < seedDist z t (readAperture z t r a i past).step y k /
        ENNReal.ofReal P := by
      have h := P1393.dist_reading z t r P a i past k false
      change (helperReading z t r P a i past k).seedDistance = P1393.distAt z t _
        (readAperture z t r a i past) P k false at h
      unfold P1393.distAt at h
      rw [ite_eq_right hA, hy] at h
      rw [h] at hs
      exact hs
    set A := readAperture z t r a i past with hAd
    have hyJ := slot_lt z hy
    -- the consumed slot
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hP0).ne') (Or.inl ENNReal.ofReal_ne_top),
      one_mul] at hc
    unfold consumptionDistance at hc
    simp only [iInf_lt_iff] at hc
    obtain ⟨x,⟨hxJ,hin,hout⟩,hxs⟩ := hc
    have hxs' := (ENNReal.ofReal_lt_ofReal_iff hP0).1 hxs
    have hM1 := Nat.le_ceil P
    have hM2 : ((⌈P⌉₊ : ℕ) : ℝ) ≤ 2*P := by have := Nat.ceil_lt_add_one hP0.le; linarith
    obtain ⟨q,b,hq,hpl,hrec⟩ := run_record (z.trace.fillingAt A.step) (seedSlot z t A.step)
      (fun i => (runTape z d A.step i).coins) (M := ⌈P⌉₊) hyJ hxJ (by
        intro k' hk' x' hx' h1 h2
        have h3 := hb k' hk'
        rw [consumption_read hA hy] at h3
        have h4 := (lt_of_div hP0 h3).trans_le (iInf₂_le x' ⟨hx',h1,h2⟩)
        exact hM2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h4)) (by
        intro x₀ hx₀
        have h4 := lt_of_div hP0 hs'
        unfold seedDist at h4
        rw [hx₀] at h4
        exact hM2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h4)) hin hout (hxs'.le.trans hM1)
    -- the charge
    have hcharge : chargeAt z t r a i past k =
        some ⟨A,y,helperPolygons z t A.step k,q,(runTape z d A.step k).tail,b⟩ := by
      have e : z.trace.aperture (z.trace.label (t a).toNat i) past
        (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊) = A := rfl
      have e2 : scheduledRun z t A.step k = some q := hq
      have e3 : (helperPolygons z t A.step k).place y = some (q.key,b) := hpl
      unfold chargeAt
      dsimp only
      rw [e, ite_eq_right hA, hy]
      simp only [Option.bind_eq_bind, Option.bind_some, e2, e3, ite_true]
    rw [(P581.source_read hcharge).2]
    obtain ⟨j,v,hv,herr⟩ := hrec (runTape z d A.step k).tail
    have hl : (⟨A,y,helperPolygons z t A.step k,q,(runTape z d A.step k).tail,b⟩ : Charge).ladderError ≤
        ENNReal.ofReal (2*P) := by
      unfold Charge.ladderError
      refine (iInf_le _ j).trans ((iInf₂_le v hv).trans (ENNReal.ofReal_le_ofReal ?_))
      refine le_trans ?_ (show S20.cyclicSeparation (z.trace.fillingAt A.step).1 y x + 1 ≤ 2*P by linarith)
      exact herr
    refine (ENNReal.div_le_div_right hl _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hP0, mul_div_assoc, div_self hP0.ne', mul_one]
    simp

lemma continuous_ladder : Continuous HelperReading.ladder := by
  have h := P574.helperHomeo.continuous
  exact h.snd.snd.snd.snd.snd.snd.snd.snd

lemma perAt_one {r : ℝ} (hr : 100 ≤ r) : 1 ≤ P574.perAt r := by
  have h1 : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.pi^2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have h3 : (1/8 : ℝ) ≤ 2 / Real.pi^2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h4 : (1:ℝ) ≤ 2 / Real.pi^2 * r := by nlinarith
  unfold P574.perAt
  nlinarith

/-- The same bound at a limit point of actual readings. -/
theorem point_ladder {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters} {φ : ℕ → ℕ}
    {w : PassageArray c.moment} {L : Filter (ℕ × P576.Sample c)} [L.NeBot]
    (hw : P576.IsPoint c s φ w L) (a : Fin c.moment) (i : Fin 2) (b : Bool)
    (k : Fin (2*c.moment)) (hc : (((w 0 a).aperture i b).helper k).consumption < 1)
    (hs : ENNReal.ofReal 2 < (((w 0 a).aperture i b).helper k).seedDistance)
    (hb : ∀ k' : Fin (2*c.moment), k' < k →
      ENNReal.ofReal 2 < (((w 0 a).aperture i b).helper k').consumption) :
    (((w 0 a).aperture i b).helper k).ladder ≤ 2 := by
  have hd : ∀ (q : Bool) (k : Fin (2*c.moment)),
      Tendsto (fun x => P1393.dist q ((P576.apertureOf c s φ 0 a i b x).helper k)) L
        (𝓝 (P1393.dist q (((w 0 a).aperture i b).helper k))) := fun q k =>
    ((P1393.continuous_dist q k).tendsto _).comp (P576.point_aperture hw 0 a i b)
  refine le_of_tendsto ((continuous_ladder.tendsto _).comp (P576.point_helper hw 0 a i b k)) ?_
  have h1 := (hd true k).eventually (gt_mem_nhds hc)
  have h2 := (hd false k).eventually (lt_mem_nhds hs)
  have h3 : ∀ᶠ x in L, ∀ k' : Fin (2*c.moment), k' < k →
      ENNReal.ofReal 2 < P1393.dist true ((P576.apertureOf c s φ 0 a i b x).helper k') :=
    eventually_all.2 fun k' => by
      by_cases h : k' < k
      · filter_upwards [(hd true k').eventually (lt_mem_nhds (hb k' h))] with x hx _ using hx
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [h1, h2, h3, (hw.2 0).eventually_ge_atTop 100] with x h1 h2 h3 h4
  exact ladder_le (perAt_one h4) h1 h2 fun k' hk' => h3 ⟨k',hk'.trans k.2⟩ hk'

theorem Gap8_of : CriticalFK.P575.Gap8 := by
  intro _ _ _ _ _ _ c buffers s interval hb hs hf φ ν hν a
  have hl := P574.liftFacts c buffers s interval hs hf
  filter_upwards [P576.ae_isPoint hs hl hν] with w ⟨L,hL,hw⟩ _ hdich k hk
  set g := P575.selected (w 0 a) with hg
  unfold interferingHelper at hk
  split_ifs at hk with h
  obtain ⟨hk1,hk2,j,hj,hkj⟩ := Nat.find_spec h
  have hkv : k.val = Nat.find h := by rw [← Option.some.inj hk]
  have hcon : (g.helper k).consumption = 0 := by
    rw [← Option.some.inj hk]; exact hk2
  -- earlier runs do not consume near the target
  have hearly : ∀ k' : Fin (2*c.moment), k' < k → (g.helper k').consumption = ∞ := by
    intro k' hk'
    refine (hdich k').2.resolve_left fun h0 => ?_
    have hlt : k'.val < Nat.find h := by rw [← hkv]; exact hk'
    exact Nat.find_min h hlt ⟨k'.2,h0,j,hj,hlt.trans hkj⟩
  -- the run does not start near the target
  have hseed : (g.helper k).seedDistance = ∞ := by
    refine (hdich k).1.resolve_left fun h0 => ?_
    unfold nearHelper at hj
    split_ifs at hj with h'
    have hjv : j.val = Nat.find h' := by rw [← Option.some.inj hj]
    exact Nat.find_min h' (by rw [← hjv, hkv]; exact hkj) ⟨k.2,h0⟩
  refine lt_of_le_of_lt (point_ladder hw a _ _ k (c := c) ?_ ?_ ?_) (by simp : (2:ℝ≥0∞) < ∞)
  · exact hcon.trans_lt one_pos
  · exact (ENNReal.ofReal_lt_top).trans_eq hseed.symm
  · exact fun k' hk' => (ENNReal.ofReal_lt_top).trans_eq (hearly k' hk').symm

end CriticalFK.P1396
