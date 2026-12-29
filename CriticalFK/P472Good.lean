import CriticalFK.P472RawAe

/-! P472, part 17e: a good sample with good surfaces has good states at all cuts, and its cut disks have good boundary measures. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open CriticalFK.S05 S44 S07
open P114 (Same kf stq)
open P112 (Marks)
open P104 (LM)
open P106 (Gen)
open S04 (CircleLength)
open MoT.Anc6 (ofStrip)

variable {h : HField} {g : Geometry} {d : S05.MarkedD}

theorem Smp.pos (S : Smp h d g) {t : ℝ≥0} (ht : Survives (pinchRun 2 d g) t) : (pinchRun 2 d g).lengths.val t ∈ positiveSplits :=
  S.corner.2.2.2.1 t ht

/-- **A good sample**, all together. -/
structure Env (h : HField) (d : S05.MarkedD) (g : Geometry) : Prop where
  smp : Smp h d g
  run : Good4R d g
  zero : Good4 (kf 2 (stq 2 d g 0))
  raw : Raw d g
  child : ∀ n x, rawCut 2 d g n = some x → Child4 x

theorem Env.raw_zero (E : Env h d g) : (pinchRun 2 d g).lengths.val 0 = splitAt 2 d g (completeAt 2 d g 0) := by
  rw [E.smp.complete_zero]; exact E.raw.zero

theorem Env.raw_cut (E : Env h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) {t : ℝ≥0}
    (ht : t = (quantumClock 2 d g x.time).toNNReal) : (pinchRun 2 d g).lengths.val t = splitAt 2 d g (completeAt 2 d g t) := by
  rw [ht, E.smp.back_at hx]; exact E.raw.cut n x hx

/-- Almost every time has the raw split. -/
theorem Env.raw_ae (E : Env h d g) : ∀ᵐ t : ℝ, 0 < t → (t.toNNReal : ℝ≥0∞) < duration 2 d g →
    (pinchRun 2 d g).lengths.val t.toNNReal = splitAt 2 d g (completeAt 2 d g t.toNNReal) := by
  filter_upwards [path_ae E.smp.path_ne] with t a h0 h1
  refine (a h0).trans ?_
  unfold P475.rawSplit
  exact ite_eq_left h1

theorem Smp.env (S : Smp h d g) (F : Fit d g) : Env h d g := by
  refine ⟨S, ⟨S.sound, fun t ht => S.pos ht, fun n c hc ht => ?_, fun n c hc ht => ?_⟩, ?_, F.raw, fun n x hx => S.child F.child hx⟩
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g n).map (pinchChild 2 d g) = some c from hc)
    refine (GS_surf ?_).good'
    have e : (pinchChild 2 d g x).time = (quantumClock 2 d g x.time).toNNReal := rfl
    rw [e]; unfold stq; rw [S.back_at hx]; exact F.state n x hx
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g n).map (pinchChild 2 d g) = some c from hc)
    have e : (pinchChild 2 d g x).time = (quantumClock 2 d g x.time).toNNReal := rfl
    rw [e, S.back_at hx]; exact F.raw.cut n x hx
  · refine (GS_surf ?_).good'
    unfold stq
    rw [S.complete_zero]; exact F.zero

/-- **Almost every sample is good**, for random splits. -/
theorem ae_env (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) (h6 : Q17_clock)
    (h7 : S44.CriticalReadout_measurable) (h8 : Q17_law) {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    ∀ᵐ p ∂cutMix ρ, ∃ h g₀, Env h p.1 g₀ ∧ Same p.2 g₀ := by
  filter_upwards [ae_fit h1 h2 h3 h4 h5 h6 h7 h8 hρ] with p ⟨h, g₀, S, e, F⟩
  exact ⟨h, g₀, S.env F, e⟩

end CriticalFK.P472
