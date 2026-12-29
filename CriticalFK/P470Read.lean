import CriticalFK.P470Raw

/-! P470, part 18: the readouts behind a link: lifetime, remaining disks (canonical field), disks of the jumps, sums of the jumps. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P470
open S05 S07 S44
open S04 (DiskAut autMap)
open P112 (Marks)
open P100 (Fine2 Cuts state)
open P104 (cn ctest testF GoodD canonD area mk1_eq)
open LQGMetric (CoordJ)

variable {h h' : HField} {d d' : MarkedD} {g g' : Geometry}

theorem good_state (R : RawOK h d g) (s : ℝ≥0) : GoodD (state 2 d g s) := by
  obtain ⟨h1, h2⟩ := area_state R.marks R.fin R.fine s
  refine ⟨(P229.state_marks R.marks R.fin.gen s).1, ?_, h1⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h2] with z hz hc
  exact hc (by simpa using hz)

theorem ctest_cn {d : MarkedD} (H : GoodD d) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    ctest 2 Φ d = Φ (LQGMetric.pairJ hWin (cn 2 d)) := by
  unfold ctest testF
  rw [ite_eq_left H]
  unfold cn canonD
  rw [mk1_eq H.1]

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

/-- The jump of a cut. -/
def rawVal (d : MarkedD) (g : Geometry) (n : ℕ) : ℝ := (rawCut 2 d g n).elim 0 fun x => if x.positive then x.perimeter else - x.perimeter
/-- The cuts larger than `δ` on one side in a window of quantum times. -/
def rawBig (d : MarkedD) (g : Geometry) (i : Bool) (s t : ℝ≥0) (δ : ℝ) : Set ℕ :=
  {n | ∃ x, rawCut 2 d g n = some x ∧ x.side = i ∧ base d g x.time ∈ Ioc s t ∧ δ < x.perimeter}
def rawSum (d : MarkedD) (g : Geometry) (i : Bool) (s t : ℝ≥0) (δ : ℝ) : ℝ := ∑ᶠ n ∈ rawBig d g i s t δ, rawVal d g n

section Link
variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0}
variable (P : Par f φ d d' g g' x₀ ⊤ ⊤) (h0 : ¬ InTour g x₀) (R : RawOK h d g) (R' : RawOK h' d' g')
include P h0 R R'

theorem raw_base {s : ℝ≥0} (hs : x₀ ≤ s) : base d g s = base d g x₀ + base d' g' (φ s) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, R.coe, R.coe, R'.coe]
  exact (raw_clock P h0 R R'.tour R'.lps hs).2

theorem raw_lt {t : ℝ≥0} {s : ℝ≥0} (h : ((base d g x₀ + t : ℝ≥0) : ℝ) < quantumClock 2 d g s) :
    x₀ ≤ s ∧ (t : ℝ) < quantumClock 2 d' g' (φ s) := by
  have hs : x₀ ≤ s := by
    by_contra hc
    have := R.mono (not_le.1 hc).le
    rw [NNReal.coe_add, R.coe] at h
    linarith [t.coe_nonneg]
  refine ⟨hs, ?_⟩
  rw [(raw_clock P h0 R R'.tour R'.lps hs).2, NNReal.coe_add, R.coe] at h
  linarith

theorem raw_lt' {t : ℝ≥0} {s : ℝ≥0} (hs : x₀ ≤ s) (h : (t : ℝ) < quantumClock 2 d' g' (φ s)) :
    ((base d g x₀ + t : ℝ≥0) : ℝ) < quantumClock 2 d g s := by
  rw [(raw_clock P h0 R R'.tour R'.lps hs).2, NNReal.coe_add, R.coe]
  linarith

theorem raw_dur (t : ℝ≥0) : ((base d g x₀ + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g ↔ (t : ℝ≥0∞) < duration 2 d' g' := by
  have key : ∀ {d : MarkedD} {g : Geometry} (t : ℝ≥0), (t : ℝ≥0∞) < duration 2 d g ↔ ∃ s, (t : ℝ) < quantumClock 2 d g s := by
    intro d g t
    unfold duration
    rw [lt_iSup_iff]
    refine exists_congr fun s => ?_
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe, Real.lt_toNNReal_iff_coe_lt]
  rw [key, key]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨φ s, (raw_lt P h0 R R' hs).2⟩
  · rintro ⟨s', hs'⟩
    obtain ⟨s, hs, -, rfl⟩ := P.onto s' ENNReal.coe_lt_top
    exact ⟨s, raw_lt' P h0 R R' hs hs'⟩

theorem raw_complete {t : ℝ≥0} (ht : ((base d g x₀ + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g) :
    x₀ ≤ completeAt 2 d g (base d g x₀ + t) ∧ φ (completeAt 2 d g (base d g x₀ + t)) = completeAt 2 d' g' t := by
  have hne := complete_ne ht
  have hne' := complete_ne ((raw_dur P h0 R R' t).1 ht)
  set s := completeAt 2 d g (base d g x₀ + t) with hs
  have h1 : x₀ ≤ s := le_csInf hne fun r hr => (raw_lt P h0 R R' hr).1
  refine ⟨h1, le_antisymm (le_csInf hne' fun r' hr' => ?_) ?_⟩
  · obtain ⟨r, hr, -, rfl⟩ := P.onto r' ENNReal.coe_lt_top
    have : s ≤ r := csInf_le (OrderBot.bddBelow _) (raw_lt' P h0 R R' hr hr')
    rcases this.lt_or_eq with k | k
    · exact (P.mono _ _ h1 k ENNReal.coe_lt_top).le
    · rw [k]
  · refine le_of_forall_gt_imp_ge_of_dense fun r' hr' => ?_
    obtain ⟨r, hr, -, rfl⟩ := P.onto r' ENNReal.coe_lt_top
    have hsr : s < r := by
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with k | k
      · exact absurd (P.mono _ _ hr k ENNReal.coe_lt_top) (not_lt.2 hr'.le)
      · rw [k] at hr'; exact lt_irrefl _ hr'
    obtain ⟨u, hu, hur⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).1 hsr
    obtain ⟨u1, u2⟩ := raw_lt P h0 R R' hu
    exact (csInf_le (OrderBot.bddBelow {s : ℝ≥0 | (t : ℝ) < quantumClock 2 d' g' s}) u2).trans (P.mono _ _ u1 hur ENNReal.coe_lt_top).le

/-- **Remaining disks behind a link.** -/
theorem raw_post (hy : f d'.2 = d.2) (t : ℝ≥0) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    postValue (pinchRun 2 d g) (base d g x₀ + t) (ctest 2 Φ) = postValue (pinchRun 2 d' g') t (ctest 2 Φ) := by
  by_cases ht : ((base d g x₀ + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g
  · obtain ⟨h1, h2⟩ := raw_complete P h0 R R' ht
    rw [post_ctest R ht, post_ctest R' ((raw_dur P h0 R R' t).1 ht), link_cn P hy R.fine R'.fine h1 ENNReal.coe_lt_top, h2]
  · rw [post_dead ht, post_dead (mt (raw_dur P h0 R R' t).2 ht)]

/-- The mates of the cuts after the start. -/
theorem raw_mate {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hb : base d g x₀ < base d g x.time) :
    ∃ m y, rawCut 2 d' g' m = some y ∧ base d g x.time = base d g x₀ + base d' g' y.time ∧ y.side = x.side ∧ y.positive = x.positive ∧
      y.perimeter = x.perimeter ∧ bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m) ∧
      ∀ F : S05.D → ℝ≥0∞, RootInvariant 2 F → F (x.disk.1, incomingPrime d g x) = F (y.disk.1, incomingPrime d' g' y) := by
  have h1 : x₀ < x.time := by
    by_contra hc
    exact absurd (Real.toNNReal_le_toNNReal (R.mono (not_lt.1 hc))) (not_le.2 hb)
  obtain ⟨m, y, hy, a1, a2, a3, a4, a5, a6⟩ := link_mate P R.tour R.lps R'.tour R'.lps h0 R.cuts hx h1 ENNReal.coe_lt_top
  exact ⟨m, y, hy, by rw [raw_base P h0 R R' h1.le, a1], a4, a3, a5, a2, a6⟩

theorem raw_mate' {m : ℕ} {y : PinchDisk S05.D} (hy : rawCut 2 d' g' m = some y) :
    ∃ n x, rawCut 2 d g n = some x ∧ base d g x.time = base d g x₀ + base d' g' y.time ∧ y.side = x.side ∧ y.positive = x.positive ∧
      y.perimeter = x.perimeter ∧ bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m) ∧
      ∀ F : S05.D → ℝ≥0∞, RootInvariant 2 F → F (x.disk.1, incomingPrime d g x) = F (y.disk.1, incomingPrime d' g' y) := by
  obtain ⟨n, x, hx, h1, h2, h3, h4⟩ := P.onto_cut hy ENNReal.coe_lt_top
  obtain ⟨m', y', hy', a1, a2, a3, a4, a5, a6⟩ := link_mate P R.tour R.lps R'.tour R'.lps h0 R.cuts hx h1 ENNReal.coe_lt_top
  obtain rfl : m' = m := link_region_inj P hy' hy (a2.symm.trans h4)
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  exact ⟨n, x, hx, by rw [raw_base P h0 R R' h1.le, a1], a4, a3, a5, a2, a6⟩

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

/-- **Sums of the jumps behind a link.** -/
theorem raw_sum (i : Bool) (t : ℝ≥0) (δ : ℝ) :
    rawSum d g i (base d g x₀) (base d g x₀ + t) δ = rawSum d' g' i 0 t δ := by
  have key : ∀ n ∈ rawBig d g i (base d g x₀) (base d g x₀ + t) δ, ∃ m ∈ rawBig d' g' i 0 t δ,
      bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m) ∧ rawVal d g n = rawVal d' g' m := by
    rintro n ⟨x, hx, rfl, h1, h2⟩
    obtain ⟨m, y, hy, a1, a2, a3, a4, a5, -⟩ := raw_mate P h0 R R' hx h1.1
    refine ⟨m, ⟨y, hy, a2, ⟨?_, ?_⟩, a4 ▸ h2⟩, a5, ?_⟩
    · have := h1.1; rw [a1] at this; exact pos_of_lt_add_right this
    · have := h1.2; rw [a1] at this; exact (add_le_add_iff_left _).1 this
    · simp only [rawVal, hx, hy, Option.elim_some, a3, a4]
  choose! ψ k1 k2 k3 using key
  have hr : ∀ m ∈ rawBig d' g' i 0 t δ, ∃ y, rawCut 2 d' g' m = some y := fun m hm => hm.imp fun _ h => h.1
  have hr2 : ∀ m ∈ rawBig d g i (base d g x₀) (base d g x₀ + t) δ, ∃ y, rawCut 2 d g m = some y := fun m hm => hm.imp fun _ h => h.1
  refine finsum_mem_eq_of_bijOn ψ ⟨k1, ?_, ?_⟩ k3
  · intro n hn m hm e
    obtain ⟨x, hx⟩ := hr2 n hn
    obtain ⟨y, hy⟩ := hr2 m hm
    exact P100.raw_index hx hy (by rw [k2 n hn, k2 m hm, e])
  · rintro m ⟨y, hy, rfl, h1, h2⟩
    obtain ⟨n, x, hx, a1, a2, a3, a4, a5, -⟩ := raw_mate' P h0 R R' hy
    have hn : n ∈ rawBig d g y.side (base d g x₀) (base d g x₀ + t) δ :=
      ⟨x, hx, a2.symm, ⟨by rw [a1]; exact lt_add_of_pos_right _ h1.1, by rw [a1]; gcongr; exact h1.2⟩, a4 ▸ h2⟩
    obtain ⟨z, hz⟩ := hr _ (k1 n hn)
    exact ⟨n, hn, link_region_inj P hz hy ((k2 n hn).symm.trans a5)⟩

end Link
end CriticalFK.P470
