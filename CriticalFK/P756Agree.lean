import CriticalFK.P756Prime
import CriticalFK.P756Path
import CriticalFK.P471FixedShift
import CriticalFK.P469Payload
import CriticalFK.S44Glue

/-! Nearby branches read the same jump disks up to any time before the end. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S05 S44 P471 P145
open S07 (branchPath cutReadout CornerRegular MatchedJumps IsJump branchJumpPayload toBool
  CriticalBranch sideJump)

/-- The second branch agrees with the first up to `T`, after a constant shift of the lengths. -/
structure Near (q : ℝ) (T : ℝ≥0) (b b' : CriticalBranch) : Prop where
  alive : (T : ℝ≥0∞) < (branchPath b').1
  shift : Shifted (q, -q) T (branchPath b) (branchPath b')
  payload : ∀ j : ℝ≥0 × S07.Side, j.1 ≤ T → IsJump (branchPath b) j → ∀ f,
    branchJumpPayload b' j f = branchJumpPayload b j f

theorem payload_agree {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}
    (H : CommonPrefix d d' g g' S) (hd : P112.Marks d) (hg : P100.Fair g) (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hmono : Monotone (quantumClock 2 d g)) (h0 : ∀ r, 0 ≤ quantumClock 2 d g r)
    {T : ℝ≥0} (hT : (T : ℝ) < quantumClock 2 d g S)
    (hM : MatchedJumps (cutReadout 2 (d, g))) (hM' : MatchedJumps (cutReadout 2 (d', g')))
    (hR' : CornerRegular (branchPath (cutReadout 2 (d', g'))))
    (hj' : ∀ j : ℝ≥0 × S07.Side, j.1 ≤ T → IsJump (branchPath (cutReadout 2 (d, g))) j →
      IsJump (branchPath (cutReadout 2 (d', g'))) j)
    {j : ℝ≥0 × S07.Side} (hjT : j.1 ≤ T) (hj : IsJump (branchPath (cutReadout 2 (d, g))) j)
    (f : S05.D → ℝ≥0∞) :
    branchJumpPayload (cutReadout 2 (d', g')) j f =
      branchJumpPayload (cutReadout 2 (d, g)) j f := by
  have hk := hj' j hjT hj
  obtain ⟨t, a⟩ := j
  obtain ⟨m, ⟨ch, h1, h2, h3⟩, hu⟩ := hM.2 _ hj
  dsimp only at h2 h3 hjT hu
  subst h2
  have h1' : (rawCut 2 d g m).map (pinchChild 2 d g) = some ch := h1
  obtain ⟨c, hc, hch⟩ := Option.map_eq_some_iff.1 h1'
  have hct : ((ch.time : ℝ≥0) : ℝ) = quantumClock 2 d g c.time := by
    rw [← hch]; exact Real.coe_toNNReal _ (h0 _)
  have hcS : c.time ≤ S := by
    by_contra hlt
    have h4 := hmono (not_le.1 hlt).le
    have h5 : ((ch.time : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 hjT
    linarith
  obtain ⟨c', hc', hdisk, htime⟩ := child_eq H hd hg hf hclock hc hcS
  set ch' := pinchChild 2 d' g' c' with hch'
  have h1n : (cutReadout 2 (d', g')).exploration.offspring m = some ch' := by
    change (rawCut 2 d' g' m).map (pinchChild 2 d' g') = some ch'
    rw [hc']; rfl
  rw [hch] at hdisk htime
  obtain ⟨a', ha', hja', -⟩ := hM'.1 m ch' h1n
  have haa : a' = a := by
    by_contra hne
    have h6 := hR'.2.2.2.2.2.2 ch.time
    have h7 : sideJump (branchPath (cutReadout 2 (d', g'))) a' ch.time ≠ 0 := by
      have := hja'.2.2
      rwa [htime] at this
    have h8 : sideJump (branchPath (cutReadout 2 (d', g'))) a ch.time ≠ 0 := hk.2.2
    cases a <;> cases a' <;> simp_all
  subst haa
  obtain ⟨m', -, hu'⟩ := hM'.2 _ hk
  have e' := P469.payload_of_unique h1n ha' (fun k x hx ht hs => by
    have e1 := hu' k ⟨x, hx, ht.trans htime, hs.trans ha'.symm⟩
    have e2 := hu' m ⟨ch', h1n, htime, ha'.symm⟩
    exact e1.trans e2.symm) f
  have e := P469.payload_of_unique h1 h3.symm (fun k x hx ht hs =>
    hu k ⟨x, hx, ht, hs.trans h3⟩) f
  rw [htime] at e'
  rw [e', e, hdisk]

/-- **Lemma A.** Almost surely, up to every time before the end, all branches with nearby
labels are close in the exact sense of `Near`. -/
theorem near_eventually (hcrit : CritMap_exists) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    (hQ : Q17_clock)
    {s u : ℝ} {v : ℕ → ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : LabelSequence (Measure.dirac (s, u, v)))
    (hgood : ∀ n, u < v n ∧ ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)),
      CornerRegular (branchPath (cutReadout 2 p)) ∧ MatchedJumps (cutReadout 2 p)) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < (branchPath (cutReadout 2 (labelSample c u w))).1 →
        ∀ᶠ n in atTop, Near (s * (v n - u)) T (cutReadout 2 (labelSample c u w))
          (cutReadout 2 (labelSample c (v n) w)) := by
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 :=
    fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hself : ∀ᵐ p ∂cutLaw (s * u, s * (1 - u)),
      CornerRegular (branchPath (cutReadout 2 p)) ∧ MatchedJumps (cutReadout 2 p) := by
    have h := hQ _ (splitLaw_dirac hz)
    rw [cutMix_dirac] at h
    exact h.mono fun p hp => ⟨hp.1, hp.2.2.1⟩
  filter_upwards [fixed_marks hs hu c, fixed_toured htransport hs hu c,
    fixed_clock_regular hcrit hdense hpath happroach htransport hs hu c,
    fixed_sequence_clock happroach htransport hv c,
    fixed_local_shift hcrit hdense hpath happroach htransport hs hu hv
      (fun n => ⟨(hgood n).1, (hgood n).2.mono fun _ h => h.1⟩) c,
    fixed_sample_ae htransport hs hu c hself,
    ae_all_iff.2 (fun n => fixed_sample_ae htransport hs (hvs n) c (hgood n).2)]
    with w hd hg hclock hpre hshift hme hn T hT
  have hT' : (T : ℝ≥0∞) < duration 2 (labelSample c u w).1 (labelSample c u w).2 := hT
  obtain ⟨S, hS⟩ := clock_above hT'
  filter_upwards [hpre S, hshift T hT'] with n hp hsh
  obtain ⟨H, he⟩ := hp
  have hal : (T : ℝ≥0∞) < (branchPath (cutReadout 2 (labelSample c (v n) w))).1 :=
    H.before_lifetime he hS
  have hshd : Shifted (s * (v n - u), -(s * (v n - u))) T
      (branchPath (cutReadout 2 (labelSample c u w)))
      (branchPath (cutReadout 2 (labelSample c (v n) w))) := by
    apply Subtype.ext
    funext r
    have hr : min r T ≤ T := min_le_right _ _
    have hr' : ((min r T : ℝ≥0) : ℝ≥0∞) < duration 2 (labelSample c u w).1 (labelSample c u w).2 :=
      (ENNReal.coe_le_coe.2 hr).trans_lt hT'
    have e1 := hsh _ hr
    have e2 := stored_sample hme.1 hr'
    change (pinchRun 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2).lengths.val (min r T) =
      (s * (v n - u), -(s * (v n - u))) +
        (pinchRun 2 (labelSample c u w).1 (labelSample c u w).2).lengths.val (min r T)
    rw [e1, e2]
    ext <;> simp <;> ring
  exact ⟨hal, hshd, fun j hjT hj f => payload_agree H hd hg.fair rfl he hclock.2.1 hclock.2.2 hS
    hme.2 (hn n).2 (hn n).1 (fun j hjT hj => (hshd.isJump hT hal hjT).2 hj) hjT hj f⟩

#print axioms near_eventually
end CriticalFK.P756
