import CriticalFK.P463Readout
import CriticalFK.P155Right
import CriticalFK.P156Readout

/-! P768, part 1: matching of the actual offspring with the length jumps is an almost measurable event of the samples.
The event is a Borel set of records: it reads the time, side, sign and perimeter of the numbered disks and the measurable list
of the jumps, never a chart. So the version of the readout with clipped charts (P463) is enough. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P768
open S07

instance : Countable Side := Function.Injective.countable (f := fun a : Side => decide (a = .left))
  (by rintro (_ | _) (_ | _) h <;> simp_all)

theorem all_meas {X ι : Type*} [MeasurableSpace X] [Countable ι] {p : ι → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∀ i, p i x} := measurableSet_setOfPred.2 (Measurable.forall fun i => measurableSet_setOfPred.1 (h i))

theorem some_meas {X ι : Type*} [MeasurableSpace X] [Countable ι] {p : ι → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∃ i, p i x} := measurableSet_setOfPred.2 (Measurable.exists fun i => measurableSet_setOfPred.1 (h i))

/-- What `MatchedJumps` reads in the slot `n`: time, side, sign, perimeter. -/
def slot (n : ℕ) (b : CriticalBranch) : Bool × ℝ≥0 × Bool × Bool × ℝ :=
  (b.exploration.offspring n).elim (false, 0, false, false, 0) fun c => (true, c.time, c.side, c.positive, c.perimeter)

theorem measurable_slot (n : ℕ) : Measurable (slot n) := by
  have h : Measurable fun c : S05.PinchDisk S05.D => (true, c.time, c.side, c.positive, c.perimeter) := by
    have k : Measurable fun c : S05.PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
      c.perimeter, c.root, c.chart, c.prime, c.boundary) := comap_measurable _
    exact measurable_const.prodMk (k.snd.fst.prodMk (k.snd.snd.fst.prodMk (k.snd.snd.snd.fst.prodMk k.snd.snd.snd.snd.fst)))
  exact (MoT.S06P1.measurable_elim _ h).comp (P155.meas_offspring n)

/-- `MatchedJumps` with countable quantifiers. -/
def Matched' (b : CriticalBranch) : Prop :=
  (∀ n, (slot n b).1 = true → ∃ a, toBool a = (slot n b).2.2.1 ∧
    (0 < (slot n b).2.1 ∧ ((slot n b).2.1 : ℝ≥0∞) < (branchPath b).1 ∧ sideJump (branchPath b) a (slot n b).2.1 ≠ 0) ∧
    (slot n b).2.2.2.2 = |sideJump (branchPath b) a (slot n b).2.1| ∧
    ((slot n b).2.2.2.1 = true ↔ 0 < sideJump (branchPath b) a (slot n b).2.1)) ∧
  ∀ k, (P142.code (jumpEnumeration (branchPath b) k)).1 = 1 →
    ∃ n, ((slot n b).1 = true ∧ (slot n b).2.1 = (P142.code (jumpEnumeration (branchPath b) k)).2.1 ∧
        (slot n b).2.2.1 = toBool (P142.code (jumpEnumeration (branchPath b) k)).2.2) ∧
      ∀ m, ((slot m b).1 = true ∧ (slot m b).2.1 = (P142.code (jumpEnumeration (branchPath b) k)).2.1 ∧
        (slot m b).2.2.1 = toBool (P142.code (jumpEnumeration (branchPath b) k)).2.2) → m = n

theorem matched_iff (b : CriticalBranch) : MatchedJumps b ↔ Matched' b := by
  have hs : ∀ n (t : ℝ≥0) (s : Bool), (∃ c, b.exploration.offspring n = some c ∧ c.time = t ∧ c.side = s) ↔
      ((slot n b).1 = true ∧ (slot n b).2.1 = t ∧ (slot n b).2.2.1 = s) := by
    intro n t s
    unfold slot
    cases b.exploration.offspring n <;> simp
  unfold MatchedJumps Matched'
  refine and_congr (forall_congr' fun n => ?_) ⟨fun h k hk => ?_, fun h j hj => ?_⟩
  · unfold slot
    cases b.exploration.offspring n <;> simp [IsJump]
  · rcases he : jumpEnumeration (branchPath b) k with _ | j
    · simp [he, P142.code] at hk
    · obtain ⟨n, h1, h2⟩ := h j (((P142.isJumpEnumeration.2 _).1 j).2 ⟨k, he⟩)
      exact ⟨n, (hs _ _ _).1 h1, fun m hm => h2 m ((hs _ _ _).2 hm)⟩
  · obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 j).1 hj
    have h' := h k (by simp [hk, P142.code])
    rw [hk] at h'
    obtain ⟨n, h1, h2⟩ := h'
    exact ⟨n, (hs _ _ _).2 h1, fun m hm => h2 m ((hs _ _ _).1 hm)⟩

theorem measurableSet_matched : MeasurableSet {b : CriticalBranch | MatchedJumps b} := by
  simp only [matched_iff]
  have hp : Measurable (@branchPath S05.D) := measurable_branchPath
  have hsl := measurable_slot
  have hj : ∀ (a : Side) n, Measurable fun b : CriticalBranch => sideJump (branchPath b) a (slot n b).2.1 := fun a n =>
    (P156.measurable_sideJump a).comp (hp.prodMk (hsl n).snd.fst)
  have hc : ∀ k, Measurable fun b : CriticalBranch => P142.code (jumpEnumeration (branchPath b) k) := fun k =>
    (P156.measurable_code k).comp hp
  have hB : Measurable toBool := measurable_of_countable _
  have hbool : ∀ {f : CriticalBranch → Bool}, Measurable f → MeasurableSet {b | f b = true} := fun hf =>
    hf (measurableSet_singleton true)
  have hslot : ∀ n k, MeasurableSet {b : CriticalBranch | (slot n b).1 = true ∧
      (slot n b).2.1 = (P142.code (jumpEnumeration (branchPath b) k)).2.1 ∧
      (slot n b).2.2.1 = toBool (P142.code (jumpEnumeration (branchPath b) k)).2.2} := fun n k =>
    (hbool (hsl n).fst).inter ((measurableSet_eq_fun (hsl n).snd.fst (hc k).snd.fst).inter
      (measurableSet_eq_fun (hsl n).snd.snd.fst (hB.comp (hc k).snd.snd)))
  refine MeasurableSet.inter (all_meas fun n => ?_) (all_meas fun k => ?_)
  · refine (hbool (hsl n).fst).imp (some_meas fun a => ?_)
    refine (measurableSet_eq_fun measurable_const (hsl n).snd.snd.fst).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · exact (measurableSet_lt measurable_const (hsl n).snd.fst).inter
        ((measurableSet_lt (hsl n).snd.fst.coe_nnreal_ennreal hp.fst).inter
          (measurableSet_eq_fun (hj a n) measurable_const).compl)
    · exact measurableSet_eq_fun (hsl n).snd.snd.snd.snd (hj a n).abs
    · exact (hbool (hsl n).snd.snd.snd.fst).iff (measurableSet_lt measurable_const (hj a n))
  · refine ((hc k).fst (measurableSet_singleton 1)).imp (some_meas fun n => ?_)
    exact (hslot n k).inter (all_meas fun m => (hslot m k).imp (MeasurableSet.const _))

/-- Clipping the charts changes nothing in the matching. -/
theorem matched_clip (b : CriticalBranch) : MatchedJumps (P463.clB b) ↔ MatchedJumps b := by
  have hs : ∀ n, slot n (P463.clB b) = slot n b := by
    intro n
    show ((b.exploration.offspring n).map P463.clP).elim _ _ = (b.exploration.offspring n).elim _ _
    cases b.exploration.offspring n <;> rfl
  have hp : branchPath (P463.clB b) = branchPath b := rfl
  simp only [matched_iff, Matched', hs, hp]

theorem nullMeasurable_matched (H : S44.CritMap_exists) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    NullMeasurableSet {p | MatchedJumps (cutReadout 2 p)} (S44.cutLaw z) := by
  have h := (P463.readout_clipped H z hz).1.nullMeasurableSet_preimage measurableSet_matched
  convert h using 1
  ext p
  exact (matched_clip _).symm

end CriticalFK.P768

#print axioms CriticalFK.P768.nullMeasurable_matched
