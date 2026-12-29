import CriticalFK.P766JLen

/-! P766: the readouts behind a link for the path `jumpReadout`; copies of lemmas of `P470Read`, `P470Lens`, `P470Two`. -/

set_option autoImplicit false
noncomputable section
namespace CriticalFK.P766.J
open CriticalFK.P470

/-! ### From `P470Read` -/

section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal BoundedContinuousFunction Classical
open S05 S07 S44
open S04 (DiskAut autMap)
open P112 (Marks)
open P100 (Fine2 Cuts state)
open P104 (cn ctest testF GoodD canonD area mk1_eq)
open LQGMetric (CoordJ)

variable {h h' : HField} {d d' : MarkedD} {g g' : Geometry}

theorem post_ctest (R : RawOK h d g) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    postValue (pinchRun 2 d g) t (ctest 2 Φ) = Φ (LQGMetric.pairJ hWin (cn 2 (state 2 d g (completeAt 2 d g t)))) := by
  rw [← ctest_cn (good_state R _)]
  unfold postValue
  have e : (pinchRun 2 d g).remaining t = some (stateAt 2 d g (completeAt 2 d g t)) := ite_eq_left ht
  rw [e]; rfl

theorem post_dead {t : ℝ≥0} (ht : ¬ (t : ℝ≥0∞) < duration 2 d g) (F : MarkedD → ℝ≥0∞) : postValue (pinchRun 2 d g) t F = 0 := by
  unfold postValue
  have e : (pinchRun 2 d g).remaining t = none := ite_eq_right ht
  rw [e]

/-- The disk of a jump. -/
theorem payload_of (R : RawOK h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (G : S05.D → ℝ≥0∞) :
    jumpPayload (pinchRun 2 d g) (base d g x.time, x.side) G = G (x.disk.1, incomingPrime d g x) := by
  have hofs : ∀ m, (pinchRun 2 d g).offspring m = (rawCut 2 d g m).map (pinchChild 2 d g) := fun _ => rfl
  have hex : ∃ m c, (pinchRun 2 d g).offspring m = some c ∧ c.time = base d g x.time ∧ c.side = x.side :=
    ⟨n, pinchChild 2 d g x, by rw [hofs, hx]; rfl, rfl, rfl⟩
  have e : cutAt (pinchRun 2 d g) (base d g x.time) x.side = some (pinchChild 2 d g x) := by
    unfold cutAt
    rw [dite_eq_left hex]
    obtain ⟨c, hc, h1, h2⟩ := Nat.find_spec hex
    rw [hofs] at hc
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
    have : Nat.find hex = n := R.uniq _ _ y x hy hx (by
      have : base d g y.time = base d g x.time := h1
      rw [← R.coe, ← R.coe, this]) h2
    rw [this, hofs, hx]; rfl
  unfold jumpPayload
  dsimp only
  rw [e]; rfl

theorem payload_none {t : ℝ≥0} {i : Bool} (hn : ¬ ∃ n x, rawCut 2 d g n = some x ∧ base d g x.time = t ∧ x.side = i) (G : S05.D → ℝ≥0∞) :
    jumpPayload (pinchRun 2 d g) (t, i) G = 0 := by
  have hex : ¬ ∃ m c, (pinchRun 2 d g).offspring m = some c ∧ c.time = t ∧ c.side = i := by
    rintro ⟨m, c, hc, h1, h2⟩
    change (rawCut 2 d g m).map (pinchChild 2 d g) = _ at hc
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact hn ⟨m, y, hy, h1, h2⟩
  unfold jumpPayload cutAt
  dsimp only
  rw [dite_eq_right hex]

section Link

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0}

variable (P : Par f φ d d' g g' x₀ ⊤ ⊤) (h0 : ¬ InTour g x₀) (R : RawOK h d g) (R' : RawOK h' d' g')

include P h0 R R'

/-- **Remaining disks behind a link.** -/
theorem raw_post (hy : f d'.2 = d.2) (t : ℝ≥0) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    postValue (pinchRun 2 d g) (base d g x₀ + t) (ctest 2 Φ) = postValue (pinchRun 2 d' g') t (ctest 2 Φ) := by
  by_cases ht : ((base d g x₀ + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g
  · obtain ⟨h1, h2⟩ := raw_complete P h0 R R' ht
    rw [post_ctest R ht, post_ctest R' ((raw_dur P h0 R R' t).1 ht), link_cn P hy R.fine R'.fine h1 ENNReal.coe_lt_top, h2]
  · rw [post_dead ht, post_dead (mt (raw_dur P h0 R R' t).2 ht)]

/-- **Disks of the jumps behind a link.** -/
theorem raw_payload {t : ℝ≥0} (ht : 0 < t) (i : Bool) {G : S05.D → ℝ≥0∞} (hG : RootInvariant 2 G) :
    jumpPayload (pinchRun 2 d g) (base d g x₀ + t, i) G = jumpPayload (pinchRun 2 d' g') (t, i) G := by
  by_cases hex : ∃ n x, rawCut 2 d g n = some x ∧ base d g x.time = base d g x₀ + t ∧ x.side = i
  · obtain ⟨n, x, hx, e, rfl⟩ := hex
    obtain ⟨m, y, hy, a1, a2, -, -, -, a6⟩ := raw_mate P h0 R R' hx (by rw [e]; exact lt_add_of_pos_right _ ht)
    have e' : base d' g' y.time = t := add_left_cancel (a1.symm.trans e)
    rw [← e, payload_of R hx, ← e', ← a2, payload_of R' hy, a6 G hG]
  · rw [payload_none hex, payload_none]
    rintro ⟨m, y, hy, e, rfl⟩
    obtain ⟨n, x, hx, a1, a2, -⟩ := raw_mate' P h0 R R' hy
    exact hex ⟨n, x, hx, by rw [a1, e], a2.symm⟩

end Link

end

/-! ### From `P470Lens` -/

section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal BoundedContinuousFunction Classical
open S05 S07 S44 S11
open P112 (Marks)
open P100 (Fine2 Cuts)
open P230 (posi rawT qT)

variable {h h' : HField} {d d' : MarkedD} {g g' : Geometry}

theorem lens_path (d : MarkedD) (g : Geometry) (a : S07.Side) (t : ℝ≥0) :
    sidePath (lenPath d g) a t = sideValue ((pinchRun 2 d g).lengths.val t) (toBool a) := by
  cases a <;> rfl

/-- **The increments are the limits of the raw sums.** -/
theorem raw_limit (G : Good h d g) (R : RawOK h d g) (a : S07.Side) {e t : ℝ≥0} (ht : ((e + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g) :
    Tendsto (rawSum d g (toBool a) e (e + t)) (𝓝[>] 0)
      (𝓝 (sidePath (lenPath d g) a (e + t) - sidePath (lenPath d g) a e)) := by
  have h1 := P229.increment_limit G.recov a (le_add_of_nonneg_right zero_le : e ≤ e + t) ht ∅
  have h2 : localIncrement (lenPath d g) a e (e + t) ∅ = sidePath (lenPath d g) a (e + t) - sidePath (lenPath d g) a e := by
    simp [localIncrement]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hM := G.clk.matched
  have hq : ∀ {n x}, rawCut 2 d g n = some x → base d g x.time = qT d g n := fun hx => by
    rw [(raw_state hx).2.2.2.2.1]; rfl
  symm
  refine finsum_mem_eq_of_bijOn (qT d g) ⟨?_, ?_, ?_⟩ ?_
  · rintro n ⟨x, hx, hs, k1, k2⟩
    obtain ⟨b, c1, c2, c3⟩ := cut_jump hM hx
    obtain rfl : b = a := P230.toBool_inj (c1.symm.trans hs)
    rw [hq hx] at k1
    refine ⟨k1, ?_, Finset.notMem_empty _⟩
    rw [c3]
    split_ifs
    · exact k2.trans_le (le_abs_self _)
    · rw [abs_neg]; exact k2.trans_le (le_abs_self _)
  · rintro n ⟨x, hx, hs, -⟩ m ⟨y, hy, hs', -⟩ e
    refine R.uniq n m x y hx hy ?_ (hs.trans hs'.symm)
    rw [← R.coe, ← R.coe, hq hx, hq hy, e]
  · rintro u ⟨k1, k2, -⟩
    have hj : IsJump (lenPath d g) (u, a) := ⟨zero_le.trans_lt k1.1, (ENNReal.coe_le_coe.2 k1.2).trans_lt ht, fun h0 => by
      rw [h0, abs_zero] at k2; exact absurd hδ (not_lt.2 k2.le)⟩
    obtain ⟨n, x, hx, hu, hs⟩ := jump_cut hM hj
    obtain ⟨b, c1, c2, c3⟩ := cut_jump hM hx
    obtain rfl : b = a := P230.toBool_inj (c1.symm.trans hs)
    refine ⟨n, ⟨x, hx, hs, by rw [hq hx, hu]; exact k1, ?_⟩, hu⟩
    rw [← hu, c3] at k2
    have hp : 0 ≤ x.perimeter := by rw [(raw_state hx).2.1]; exact ENNReal.toReal_nonneg
    split_ifs at k2
    · rwa [abs_of_nonneg hp] at k2
    · rwa [abs_neg, abs_of_nonneg hp] at k2
  · rintro n ⟨x, hx, hs, -⟩
    obtain ⟨b, c1, c2, c3⟩ := cut_jump hM hx
    obtain rfl : b = a := P230.toBool_inj (c1.symm.trans hs)
    rw [c3]
    simp only [rawVal, hx, Option.elim_some]

theorem raw_val (G : Good h d g) (R : RawOK h d g) (i : Bool) {e t : ℝ≥0} (ht : ((e + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g) :
    limUnder (𝓝[>] (0 : ℝ)) (rawSum d g i e (e + t)) =
      sideValue ((pinchRun 2 d g).lengths.val (e + t)) i - sideValue ((pinchRun 2 d g).lengths.val e) i := by
  cases i
  · exact (raw_limit G R .left ht).limUnder_eq
  · exact (raw_limit G R .right ht).limUnder_eq

theorem len_dead (G : Good h d g) {t : ℝ≥0} (ht : ¬ (t : ℝ≥0∞) < duration 2 d g) : (pinchRun 2 d g).lengths.val t = 0 :=
  G.reg.2.2.2.2.2.1 t (not_lt.1 ht)

/-- **The lengths of a good exploration are the raw lengths.** -/
theorem rawLen_good (G : Good h d g) (R : RawOK h d g) : rawLen ((pinchRun 2 d g).lengths.val 0) d g = (pinchRun 2 d g).lengths := by
  refine rawLen_of fun t => ?_
  unfold rawFun
  split_ifs with ht
  · have ht' : ((0 + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g := by rwa [zero_add]
    refine split_ext fun i => ?_
    have := raw_val G R i ht'
    rw [zero_add] at this
    rw [side_add]
    cases i
    · show _ + limUnder _ _ = _; rw [this]; ring
    · show _ + limUnder _ _ = _; rw [this]; ring
  · exact (len_dead G ht).symm

section Link

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0}

variable (P : Par f φ d d' g g' x₀ ⊤ ⊤) (h0 : ¬ InTour g x₀) (R : RawOK h d g) (R' : RawOK h' d' g')

include P h0 R R'

/-- **The raw lengths behind a link are the shifted lengths.** -/
theorem raw_shift (G : Good h d g) :
    rawLen ((pinchRun 2 d g).lengths.val (base d g x₀)) d' g' = shiftL (pinchRun 2 d g).lengths (base d g x₀) := by
  refine rawLen_of fun t => ?_
  rw [shiftL_val]
  unfold rawFun
  have hi := raw_dur P h0 R R' t
  by_cases ht : ((base d g x₀ + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g
  · rw [ite_eq_left (hi.1 ht)]
    refine split_ext fun i => ?_
    have := raw_val G R i ht
    rw [side_add]
    have e : rawSum d' g' i 0 t = rawSum d g i (base d g x₀) (base d g x₀ + t) := funext fun δ => (raw_sum P h0 R R' i t δ).symm
    cases i
    · show _ + limUnder _ _ = _; rw [e, this]; ring
    · show _ + limUnder _ _ = _; rw [e, this]; ring
  · rw [ite_eq_right (mt hi.2 ht)]; exact (len_dead G ht).symm

end Link

end

/-! ### From `P470Two` -/

section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open S05 S07 S11 S44
open S04 (DiskAut autMap)
open P112 (Cht Marks)
open P100 (Fine2 Cuts state)
open P114 (Ma)
open P230 (rawT size posi qT cnt born)

section Source

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

end Source

variable {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}

/-- The clock is continuous from the left. -/
theorem base_left {d : MarkedD} {g : Geometry} (A : Clk d g) {s u : ℝ≥0} (h : u < base d g s) : ∃ r < s, u < base d g r := by
  obtain ⟨v, h1, h2⟩ := exists_between h
  have hv : (v : ℝ≥0∞) < duration 2 d g := (ENNReal.coe_lt_coe.2 h2).trans (clock_lt A s)
  have e : base d g (completeAt 2 d g v) = v := by unfold base; rw [clock_complete A hv, Real.toNNReal_coe]
  refine ⟨completeAt 2 d g v, ?_, by rwa [e]⟩
  by_contra hc
  have := base_mono A (not_lt.1 hc)
  rw [e] at this
  exact absurd h2 (not_lt.2 this)

variable {h h' h₂ : HField}

theorem Fork.base_before (F : Fork D x y y' J n ch t) (V : Views D x y y' J) (G : Good h ((D, x), y) (geo 0 x y J))
    (G' : Good h' ((D, x), y') (geo 0 x y' J)) :
    ∃ φ, φ ch.time = t ∧ Par id φ ((D, x), y') ((D, x), y) (geo 0 x y' J) (geo 0 x y J) 0 ch.time t ∧
      ∀ s < ch.time, base ((D, x), y') (geo 0 x y' J) s = base ((D, x), y) (geo 0 x y J) (φ s) := by
  obtain ⟨φ, ht, -, P⟩ := F.linkA V
  refine ⟨φ, ht, P, fun s hs => ?_⟩
  have := link_base P G' G (not_tour_zero _) (zero_le : 0 ≤ s) (ENNReal.coe_lt_coe.2 hs)
  rwa [base_zero, zero_add] at this

/-- **The two separations have the same quantum time.** -/
theorem Fork.base_eq (F : Fork D x y y' J n ch t) (V : Views D x y y' J) (G : Good h ((D, x), y) (geo 0 x y J))
    (G' : Good h' ((D, x), y') (geo 0 x y' J)) : base ((D, x), y) (geo 0 x y J) t = base ((D, x), y') (geo 0 x y' J) ch.time := by
  obtain ⟨φ, ht, P, hb⟩ := Fork.base_before F V G G'
  refine le_antisymm (le_of_forall_lt fun u hu => ?_) (le_of_forall_lt fun u hu => ?_)
  · obtain ⟨r, hr, hu'⟩ := base_left G.clk hu
    obtain ⟨s, -, hs, rfl⟩ := P.onto r (ENNReal.coe_lt_coe.2 hr)
    have hs' : s < ch.time := ENNReal.coe_lt_coe.1 hs
    rw [← hb s hs'] at hu'
    exact hu'.trans_le (base_mono G'.clk hs'.le)
  · obtain ⟨s, hs, hu'⟩ := base_left G'.clk hu
    rw [hb s hs] at hu'
    exact hu'.trans_le (base_mono G.clk (ENNReal.coe_lt_coe.1 (P.maps s zero_le (ENNReal.coe_lt_coe.2 hs))).le)

end

end CriticalFK.P766.J
