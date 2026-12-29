import CriticalFK.P1065Defs
import CriticalFK.P1065Traces
import CriticalFK.P1096Geometry
import CriticalFK.P1063

/-! Plan for P1018.Gap3: one whole-plane field, two one-rooted laws. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1065
open S10 P801 P1018

/-- Conditioning on the countably generated base record. -/
def Freezing : Prop :=
  ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω) (g : d.Ω → PlaneField)
    (v : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v → MeetingBounds d P g v →
    ∀ N : Set d.Ω, @MeasurableSet d.Ω d.mΩ N → 0 < P N →
      ∃ P' : @Measure d.Ω d.mΩ, IsMeeting d P' ℛ g v ∧ MeetingBounds d P' g v ∧
        Frozen d P' ∧ 0 < P' N

/-- The sphere law is Gibbs at the pole. For a disk of `mixedDiskSamples` the
signed nodes have fresh fields and a fresh first layer given the outside:
P203SignedConditional, P203Generations.generationLayer_reveals,
P203CellEnumeration. Pass the characters on recorded events of finite mass
through `LocalDiskLimit` (total variation; a pole-avoiding side lies in one
fieldBall) and glue the lifts normalized at the side. Trace identification
needs only convergence in probability of sleeves (P206GaussianBoundary).
Only sides avoiding the pole occur. -/
def Gap1 : Prop := S43.U6_1a → ∀ Q : ProbabilityMeasure WallSample,
  P203.SphereGeometry false (Q : Measure WallSample) →
  P203.LocalDiskLimit false (Q : Measure WallSample) → RootLaw pole (Q : Measure WallSample)

/-- Transport one-rooted freshness by a generator. Field marginal and
validity: movedLaw_fst (P1065Field), P1063Walls. Change of variables for
Green kernels and masses: P38Inversion, P1063Field; sides:
P204WallCoordinates. A side which contains the image or preimage of the
coordinate pole needs removal of one point: smallCarpet_zero and
eq_of_chart_eq (P1065Field), P200.U6_1c_removal_of. -/
def Gap2 : Prop := ∀ ρ : Measure WallSample, RootLaw pole ρ →
  ∀ g : Generator, RootLaw (g.homeo pole) (movedLaw ρ g)

/-- Exhaust the pairs of sides by countably many experiments. In a window of
wall shapes which is compact away from the root take the OUTERMOST wall: at
most one per sample, and the choice is recorded because SideFresh records the
walls outside. Disintegrate over the field; the two systems are conditionally
independent. `K`, `K'` are the lifts of the two sides. The predicate `A` is
arbitrary: use P202.ae_map_of and dominating laws, never measurability of `A`.
P203Kernels, P206RecordKernel, P209.sep_finite. -/
def Gap3 : Prop := ∀ (a b : ST3.Sphere) (ρ σ : Measure WallSample)
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ],
  RootLaw a ρ → RootLaw b σ → OverlapCover a b ρ σ

/-- Joint record: base record, other wall, shift, and the field off the
intersection; the whole field on failure. On a disk inside both sides each
record is independent of the field given the field off the disk; conditional
independence given the field multiplies the two kernels; then exhaust the
random intersection by disks. The shift is seen off the other side.
Techniques of P1012Kernels, P1072 and P1073 (harmonic density). -/
def Gap4 : Prop := S43.U6_1a → JointLocality →
  ∀ (d : Overlap) (P : Measure d.Ω), IsOverlap d P → ∃ ℛ g v, IsMeeting d P ℛ g v

/-- Values of the joint mean. Compare the covariance loss near an arc of the
boundary of the other side with that side's OWN record (IsOverlap.other); on
a contained other side the covariances are equal, so the mean is its height.
Mean bounds by comparison in both signs. -/
def Gap5 : Prop := S43.U6_1a → JointLocality →
  ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω) (g : d.Ω → PlaneField)
    (v : d.Ω → ℂ → ℝ), IsOverlap d P → IsMeeting d P ℛ g v → MeetingBounds d P g v

/-- Regular conditional probabilities given the base record, which lies in the
child and joint records; all of them are countably generated. Use
P1152.ae_condDistrib_setIntegral (P1152Kernel) on countably many tests
(LQGMetric.distGen), then continuity in the test as in P1152Record. New point:
the window may be an EXTERIOR domain and the tests cross its boundary, so
`tendsto_cov` with a bounded ambient window does not apply; measurability is
P206.measurable_green_side (P206SideDomains). Conditional independence also
passes to fibres. No overlap half is claimed. -/
def Gap6 : Prop := Freezing

/-- STAR on the sphere. Prove that failure is null measurable (rational points
of open sides, countably many slots), freeze the base, map the base side to
the half-plane and remove the pole. The first layer is a local set with full
mean bounded by `2λ` around `c`; on a contained other side the joint mean is
`e` with `|e-c| ≥ 2λ`. Take the union by JointLocality.1 and apply
P802.Extremal_of through P1020.ae_component_subset; connectedness gives one
child. Off success reveal the whole field. -/
def Gap7 : Prop := S43.U6_1a → JointLocality → Freezing →
  ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω) (g : d.Ω → PlaneField)
    (v : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v → MeetingBounds d P g v →
    ∀ᵐ ω ∂P, ω ∈ d.G → (d.config ω).star

/-- Crosscuts on the sphere, for an other side which is NOT contained. Failure
is null measurable: P1065.properBoundary_iff (P1065Geometry) makes the arc a
countable condition. Freeze the base, choose the sign, and restrict everything
to the constant base side; this is a P1081.SphereIntersection of positive mass
(P1081Records). -/
def Gap8 : Prop := S43.U6_1a → JointLocality → CrosscutExclusion → Freezing →
  ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω) (g : d.Ω → PlaneField)
    (v : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v → MeetingBounds d P g v →
    ∀ᵐ ω ∂P, ω ∈ d.G →
      ¬ (d.other ω).side d.oside ⊆ (d.wall ω).side d.side → (d.config ω).cross

/-- A strictly contained child side cannot carry a crosscut. -/
theorem cross_of_star {x : Config} {p : Bool} (hv : ValidSystem p x.system)
    (hs : x.star) (hsub : x.other.side x.oside ⊆ x.base.side x.side)
    (ho : IsOpen (x.base.side x.side)) : x.cross := by
  intro hg
  obtain ⟨X, u, hX, h1, h2⟩ := hs hsub hg
  apply P1096.no_arc_of_closure_subset ho
  refine (closure_mono h1).trans ?_
  rw [closure_eq_self_union_frontier, (P209.sides (hv.1 X hX.1).1 u).frontierA]
  exact union_subset h2 hX.2.1

theorem configGood_of (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hF : S43.U6_1a) (hj : JointLocality) (hx : CrosscutExclusion)
    {d : Overlap} {P : Measure d.Ω} (hd : IsOverlap d P) :
    ∀ᵐ ω ∂P, ω ∈ d.G → ConfigGood (d.config ω) := by
  obtain ⟨ℛ, g, v, hm⟩ := h4 hF hj d P hd
  have hb := h5 hF hj d P ℛ g v hd hm
  filter_upwards [h7 hF hj h6 d P ℛ g v hm hb, h8 hF hj hx h6 d P ℛ g v hm hb,
    hm.isBase.valid] with ω hstar hcross hv hG
  refine ⟨hstar hG, ?_⟩
  by_cases hsub : (d.other ω).side d.oside ⊆ (d.wall ω).side d.side
  · exact cross_of_star (x := d.config ω) hv.1 (hstar hG) hsub
      (P209.sides (hv.1.1 _ hv.2).1 d.side).openA
  · exact hcross hG hsub

/-- The exact requested target. -/
theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) : P1018.Gap3 := by
  intro hF hj _ hx _ Q hg hl g
  have hQ : RootLaw pole (Q : Measure WallSample) := h1 hF Q hg hl
  have hM : RootLaw (g.homeo pole) (movedLaw (Q : Measure WallSample) g) := h2 _ hQ g
  have := hM.probability
  have key : ∀ (a b : ST3.Sphere) (ρ σ : Measure WallSample) [IsProbabilityMeasure ρ]
      [IsProbabilityMeasure σ], RootLaw a ρ → RootLaw b σ →
      ∀ᵐ y ∂fullPair ρ σ, ∀ (W V : S10.Wall) (s t : Side) (h : PlaneField) (c e : ℝ),
        Occurs y.2.1 W → Occurs y.2.2 V → a ∉ W.side s → b ∉ V.side t →
        IsRealLift y.1 h → AngularTrace h (sideChart W s) c →
        AngularTrace h (sideChart V t) e → ConfigGood ⟨y.2.1, W, s, V, t, e - c⟩ := by
    intro a b ρ σ _ _ hρ hσ
    obtain ⟨ι, _, d, P, hd, hA⟩ := h3 a b ρ σ hρ hσ
    exact hA ConfigGood fun n => configGood_of h4 h5 h6 h7 h8 hF hj hx (hd n)
  have hf := key pole (g.homeo pole) Q (movedLaw Q g) hQ hM
  have hb := ae_fullPair_swap (Q : Measure WallSample) (movedLaw Q g)
    (key (g.homeo pole) pole (movedLaw Q g) Q hM hQ)
  filter_upwards [ae_pairLaw_of Q hg.field g (hf.and hb), (P1063.Gap1_of Q hg g).2.2.2]
    with x hx hv h k j hh hk hhk hs ht
  obtain ⟨J, hJ, hf, hb⟩ := hx
  have hlift : IsRealLift J J.rep := Lib.N21_2.reduce_rep commonPeriod_pos J
  obtain ⟨i, hi⟩ := chart_aligned_of_lifts hh (k := J.rep) hJ
  have hm : OffZero h J.rep ((i : ℝ) * commonPeriod) := fun φ hφ => aligned_apply hi φ hφ
  have hn : OffZero k J.rep ((i : ℝ) * commonPeriod - (j : ℝ) * commonPeriod) := fun φ hφ => by
    rw [aligned_apply hi φ hφ, aligned_apply hhk φ hφ]
    ring
  have hn' : OffZero h J.rep ((i : ℝ) * commonPeriod - (j : ℝ) * commonPeriod -
      -((j : ℝ) * commonPeriod)) := by
    simpa only [sub_neg_eq_add, sub_add_cancel] using hm
  constructor
  · exact rootedComparison_of hv.1 hv.2 hm hn hs ht
      (fun V W t s c e hV hW hb' ha hc he => (hb V W t s J.rep c e hV hW hb' ha hlift hc he).1)
      (fun W V s t c e hW hV ha hb' hc he => (hf W V s t J.rep c e hW hV ha hb' hlift hc he).2)
  · exact rootedComparison_of hv.2 hv.1 hn hn' ht hs
      (fun W V s t c e hW hV ha hb' hc he => (hf W V s t J.rep c e hW hV ha hb' hlift hc he).1)
      (fun V W t s c e hV hW hb' ha hc he => (hb V W t s J.rep c e hV hW hb' ha hlift hc he).2)

#print axioms Gap3_plan

end CriticalFK.P1065
