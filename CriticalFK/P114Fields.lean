import CriticalFK.P114Seam
import CriticalFK.P114Regular
import CriticalFK.P114HorizontalMain

/-! P114: L4.8b, all clauses but the last one. The last clause (negative apertures, the
transmitted old arc) is isolated as `NegativeAperture`; it is NOT proved here. Deterministic part. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05

/-- The last clause of `ApertureInheritance`. -/
def NegativeAperture (e : E) (S : ℕ → ℝ≥0) : Prop :=
  ∀ k c, e.offspring k = some c → Survives e c.time → c.positive = false →
    ∀ n a h, S n < c.time → e.remaining (S n) = some a → 0 < h →
    h < sideValue (e.lengths.val (S n)) c.side → h ∈ aperture e.lengths c.side c.time →
    StrictBetween e.lengths c.side (S n) c.time h →
      a.point c.side h = c.image (h - sideValue (e.lengths.val c.time) c.side) ∧
      primeAccess a.chart (a.prime c.side h) =
        primeAccess c.chart (c.prime (h - sideValue (e.lengths.val c.time) c.side))

/-- What a cut disk of the run is. -/
theorem child_fields {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ} {c : PinchDisk S05.D}
    (h : (pinchRun γ d g).offspring n = some c) : ∃ c', rawCut γ d g n = some c' ∧
      c.chart = c'.chart ∧ c.root = c'.root ∧ c.boundary = c.disk.1.2.2 ∧
      c.perimeter = ((c.disk.1.2.2 : Measure ℂ) univ).toReal ∧
      c.prime = fun q => S04.boundaryLabel c.disk.1.2.2 (incomingPrime d g c')
        ((if (c.side != c.positive) = true then q else -q) / c.perimeter) := by
  change (rawCut γ d g n).map (pinchChild γ d g) = some c at h
  obtain ⟨c', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨c', h1, rfl, rfl, ?_, ?_, rfl⟩
  all_goals
    unfold rawCut at h1
    dsimp only at h1
    split_ifs at h1 with h2
    all_goals rw [← Option.some.inj h1]; rfl

/-- What a post state of the run is. -/
theorem state_fields {γ : ℝ} (hγ : γ ≠ 2) {d : MarkedD} {g : Geometry} {t : ℝ≥0} {b : Component S05.D}
    (h : (pinchRun γ d g).remaining t = some b) :
    b.boundary = b.disk.1.2.2 ∧ b.target ∈ S04.boundaryCircle ∧
      (∀ i, b.prime i = fun q => S04.boundaryLabel b.disk.1.2.2 b.target
        ((if i = true then q else -q) / ((b.disk.1.2.2 : Measure ℂ) univ).toReal)) ∧
      ((pinchRun γ d g).lengths.val t ∈ positiveSplits →
        total ((pinchRun γ d g).lengths.val t) = ((b.disk.1.2.2 : Measure ℂ) univ).toReal) := by
  change (if (t : ℝ≥0∞) < duration γ d g then
    some (stateAt γ d g (completeAt γ d g t)) else none) = some b at h
  split_ifs at h with h1
  have hb := Option.some.inj h
  subst hb
  refine ⟨rfl, P91.circleFrom_mem (by simp [S04.boundaryCircle]) _, fun i => rfl, fun hp => ?_⟩
  have e : (pinchRun γ d g).lengths.val t = splitAt γ d g (completeAt γ d g t) := by
    change (lengthReadout γ d g).val t = _ at *
    change (lengthReadout γ d g).val t ∈ _ at hp
    rw [lengthReadout_ne_two hγ] at hp ⊢
    dsimp only at hp ⊢
    split_ifs at hp ⊢ with h2
    · simp only [h1, ite_true]
    · exact absurd hp.1 (lt_irrefl _)
  rw [e]
  unfold splitAt total
  simp only [add_sub_cancel]
  rfl

/-- **The aperture property from the negative clause**, for one run. -/
theorem aperture_of_negative {γ : ℝ} (hγ : γ ≠ 2) {d : MarkedD} {g : Geometry} {S S' : ℕ → ℝ≥0}
    (hcl : ClosureProperty (pinchRun γ d g) S') (hseam : SeamEquality (pinchRun γ d g))
    (hpos : ∀ t, Survives (pinchRun γ d g) t → (pinchRun γ d g).lengths.val t ∈ positiveSplits)
    (hon : ∀ t i, Survives (pinchRun γ d g) t → sideValue (jump (pinchRun γ d g).lengths t) i ≠ 0 →
      ∃! c, (∃ n, (pinchRun γ d g).offspring n = some c) ∧ c.time = t ∧ c.side = i)
    (hoff : ∀ n c, (pinchRun γ d g).offspring n = some c →
      c.perimeter = |sideValue (jump (pinchRun γ d g).lengths c.time) c.side| ∧
      (c.positive = true ↔ 0 < sideValue (jump (pinchRun γ d g).lengths c.time) c.side))
    (hread : ∀ n c, (pinchRun γ d g).offspring n = some c → 0 < c.time ∧ 0 < c.perimeter)
    (hpin : ∀ n c, rawCut γ d g n = some c → incomingPrime d g c ∈ S04.boundaryCircle ∧
      c.chart (incomingPrime d g c) = c.root)
    (hone : ∀ t, 0 < t → Survives (pinchRun γ d g) t →
      ∃ i, sideValue (jump (pinchRun γ d g).lengths t) i = 0)
    (hstate : ∀ k c, (pinchRun γ d g).offspring k = some c → Survives (pinchRun γ d g) c.time →
      0 < c.perimeter → (∃ m, S' m = c.time) ∧ ∀ i,
      (pinchRun γ d g).lengths.val c.time ∈ positiveSplits →
      sideValue (jump (pinchRun γ d g).lengths c.time) i ≠ 0 →
        (∃ b, (pinchRun γ d g).remaining c.time = some b ∧ Reg b.disk.1.2.2) ∧
        ∃ c', cutAt (pinchRun γ d g) c.time i = some c' ∧ Reg c'.disk.1.2.2)
    (hneg : NegativeAperture (pinchRun γ d g) S) :
    ApertureInheritance (pinchRun γ d g) S := by
  set e := pinchRun γ d g with he
  intro k c hc hs
  obtain ⟨ht0, hl⟩ := hread k c hc
  obtain ⟨hper, hsgn⟩ := hoff k c hc
  have hj : sideValue (jump e.lengths c.time) c.side ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hper; exact hl.ne' hper
  obtain ⟨⟨m, hm⟩, hst⟩ := hstate k c hc hs hl
  obtain ⟨⟨b, hb, hbR⟩, c', hc', hcR⟩ := hst c.side (hpos _ hs) hj
  have hcc : c' = c := by
    have hex : ∃ n c'', e.offspring n = some c'' ∧ c''.time = c.time ∧ c''.side = c.side :=
      ⟨k, c, hc, rfl, rfl⟩
    unfold cutAt at hc'
    rw [dite_eq_left hex] at hc'
    obtain ⟨c'', h1, h2, h3⟩ := Nat.find_spec hex
    have h4 : c'' = c' := Option.some.inj (h1.symm.trans hc')
    subst h4
    exact (hon c.time c.side hs hj).unique ⟨⟨_, h1⟩, h2, h3⟩ ⟨⟨k, hc⟩, rfl, rfl⟩
  subst hcc
  obtain ⟨c0, h0, hchart, hroot, hbd, hmass, hprime⟩ := child_fields hc
  obtain ⟨hpc, hproot⟩ := hpin k c0 h0
  have hlen := (Reg.length hcR).2
  rw [← hmass, ← hbd] at hlen
  have hrun : Runs c'.boundary c'.perimeter (incomingPrime d g c0) c'.prime := by
    have := runs_label hl hlen hpc (c'.side != c'.positive)
    rw [hprime]
    simpa only [hbd] using this
  have fc := (hcl.2.1 k c' hc).1
  have fb : ContinuousOn b.chart (Metric.closedBall 0 1) := (hcl.1 m b (by rw [hm]; exact hb)).1
  have hcont : Continuous c'.image :=
    continuousOn_univ.1 (fc.comp hrun.cont.continuousOn fun q _ => circle_sub (hrun.mem q))
  have hrt : c'.chart (incomingPrime d g c0) = c'.root := by rw [hchart, hroot]; exact hproot
  have hjs : sideValue (jump e.lengths c'.time) c'.side =
      sideValue (e.lengths.val c'.time) c'.side - sideValue (pre e.lengths c'.time) c'.side :=
    P101.side_sub _ _ _
  refine ⟨hl, hper, ?_, ?_, hcont.continuousOn, hrun.law, ?_, ?_, hsgn, fun hp b' hb' => ?_,
    fun hn => hneg k c' hc hs hn⟩
  · show c'.chart (c'.prime 0) = _
    rw [hrun.zero, hrt]
  · show c'.chart (c'.prime c'.perimeter) = _
    rw [hrun.last, hrt]
  · rw [← hrun.onto, image_image]; rfl
  · obtain ⟨i, hi⟩ := hone c'.time ht0 hs
    have : i = !c'.side := by
      cases hs' : c'.side <;> cases i <;> simp_all
    rwa [this] at hi
  · obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hb)
    obtain ⟨hB1, hB2, hB3, hB4⟩ := state_fields hγ hb
    have hsum := hB4 (hpos _ hs)
    have hBl := Reg.length hbR
    have hrunb : Runs b'.boundary ((b'.disk.1.2.2 : Measure ℂ) univ).toReal b'.target
        (b'.prime c'.side) := by
      rw [hB1, hB3]
      exact runs_label hBl.1 hBl.2 hB2 c'.side
    have hup : sideValue (pre e.lengths c'.time) c'.side + c'.perimeter =
        sideValue (e.lengths.val c'.time) c'.side := by
      rw [hper, abs_of_pos (hsgn.1 hp), hjs]; ring
    have hle : sideValue (e.lengths.val c'.time) c'.side ≤ total (e.lengths.val c'.time) := by
      have := hpos _ hs
      unfold total sideValue
      split_ifs
      · linarith [this.1]
      · linarith [this.2]
    have := positive_points hseam hc hp hs hb hl hrun hrunb fc fb (pre_nonneg hpos _ _ hs)
      (by rw [hup, ← hsum]; exact hle)
    rwa [hup] at this

end CriticalFK.P114
