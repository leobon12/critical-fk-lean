import CriticalFK.P930Clock
import CriticalFK.P474Plan
import CriticalFK.P474RandomFork
import CriticalFK.P474Targets
import CriticalFK.P149ChildSeparation

/-! Three independent residual obligations for P474.Gap4. The clock endpoint
comparison and the assembly, including repeated targets, are proved below. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P930
open S05 S07 P474

/-- A raw fork viewed in the actual marked disk, rather than the zero-field
geometric marks used in Q13. -/
def IsFork (d e : MarkedD) (g h : Geometry) (k : ℕ)
    (f : PinchDisk S05.D) (t : ℝ≥0) : Prop :=
  rawCut 2 d g k = some f ∧
  complementAt d g f.time = complementAt e h t ∧
  f.chart '' IGBlueprint.D = targetComponent e h t

/-- Rebase the geometric fork to the actual disk using P100.raw_iff; the raw
predicate, time and chart depend only on the two marks. SameUntil gives equal
complements by P474.complement_prefix. Continues gives a circle preimage of the
second target in the child chart. P112.Cht.img and P104.cap_sub give its collar,
since P112.trace_ne excludes the second target from the common past. Component
uniqueness then gives IsFork. -/
def Gap1 : Prop := ∀ (c : ℝ) (d : MarkedD) (y : ℂ) (J : Fld dWin),
  P112.Marks d → P112.Marks (d.1, y) →
  P100.Fair (S44.geo c d.1.2 d.2 J) → P100.Fair (S44.geo c d.1.2 y J) →
  ForkAtMarks c (d.1.2, d.2, y) J →
  ∃ k f t, IsFork d (d.1, y) (S44.geo c d.1.2 d.2 J)
    (S44.geo c d.1.2 y J) k f t

/-- A shared raw child must precede a fork. Use P149.bornRegion_before and
bornRegion_off_target. After the fork, reference children lie in its reference
target T, disjoint from the other target U. If the other child's birth is before
the fork, component maximality forces that child to equal T, contradicting its
own-target collar. A child equal to U is excluded by U's other-target collar. -/
def Gap2 : Prop := ∀ (d e : MarkedD) (g h : Geometry),
  P112.Marks d → P112.Marks e → P100.Fair g → P100.Fair h →
  (∀ n m a b, rawCut 2 d g n = some a → rawCut 2 d g m = some b →
    a.time = b.time → n = m) →
  ∀ k f t, IsFork d e g h k f t → ∀ n a m b,
    rawCut 2 d g n = some a → rawCut 2 e h m = some b →
    b.chart '' IGBlueprint.D = a.chart '' IGBlueprint.D → a.time < f.time

/-- Transfer absence of simultaneous side jumps to random lists. Prove universal
null measurability of SingleJumps by projecting the Borel set of a time with two
nonzero jumps, as in P149.cornerLocalBad_nullMeasurable. P149.L5_1_of gives it
under cornerLaw. Use P474.ae_bind_of_nullMeasurable, cutMix_path_law and
cutMix_branchPath_aemeasurable, then listCut_law. No fork geometry is used. -/
def Gap3 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ →
    (∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) →
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i,
      SingleJumps (branchPath (listBranch c w i))

theorem fork_collar_before {d e : MarkedD} {g h : Geometry}
    (hd : P112.Marks d) (he : P112.Marks e)
    (hg : P100.Fair g) (hh : P100.Fair h)
    {k : ℕ} {f : PinchDisk S05.D} {t s : ℝ≥0}
    (hf : IsFork d e g h k f t) (hs : s < f.time) :
    targetCollar (targetComponent d g s) e.2 := by
  obtain ⟨hc, hcomp, htarget⟩ := hf
  obtain ⟨hcut, -, rfl⟩ := P100.raw_iff.1 hc
  have hchart := hcut.chart hd hg
  have hsub := P149.bornRegion_before hcut.2.2.1 hs
  have himage : (P100.recd 2 d g (rationalPoint k)).chart '' IGBlueprint.D =
      bornRegion d g (rationalPoint k) := hchart.bij.image_eq
  rw [himage] at htarget
  exact targetCollar_mono hsub (htarget.symm ▸ (P112.target_spec he hh.1 t).2)

theorem noCommon_of_fork (H : Gap2) {d e : MarkedD} {g h : Geometry}
    (hd : P112.Marks d) (he : P112.Marks e)
    (hg : P100.Fair g) (hh : P100.Fair h)
    (hk : DyadicKey d g) (hm : MatchedJumps (cutReadout 2 (d, g)))
    (hi : IntrinsicClock (branchPath (cutReadout 2 (d, g))))
    (hs : SingleJumps (branchPath (cutReadout 2 (d, g))))
    {k : ℕ} {f : PinchDisk S05.D} {t : ℝ≥0} (hf : IsFork d e g h k f t) :
    S44.NoCommonChildAfter (cutReadout 2 (d, g)) (cutReadout 2 (e, h)) := by
  intro _ _ n a ha hsep m b hb heq
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some a at ha
  change (rawCut 2 e h m).map (pinchChild 2 e h) = some b at hb
  obtain ⟨a, hraw_a, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨b, hraw_b, rfl⟩ := Option.map_eq_some_iff.1 hb
  have hbefore := H d e g h hd he hg hh
    (fun _ _ _ _ ha hb ht => raw_time_unique hm hs ha hb ht)
    k f t hf n a m b hraw_a hraw_b heq
  have hclock := complete_before_raw hk hm hi hs hraw_a hf.1 hbefore
  obtain ⟨side, -, hj, -⟩ := hm.1 n _ (raw_offspring hraw_a)
  apply hsep
  exact unseparated_of_collar hd hg hj.2.1 (fork_collar_before hd he hg hh hf hclock)

theorem list_forks (hf : S44.Q13_fork)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      (freshMarked w.2.1.1 (w.1 i)).2 ≠ (freshMarked w.2.1.1 (w.1 j)).2 →
      ForkAtMarks c (w.2.1.1.2, (freshMarked w.2.1.1 (w.1 i)).2,
        (freshMarked w.2.1.1 (w.1 j)).2) w.2.2 := by
  have := marked_prob hz
  have := field_prob c
  let ν := μ.prod (S05.J 2 z)
  have H := fork_on_random_list hf ν c (X := listSource) (Y := listTargets)
    measurable_listSource measurable_listTargets (list_marks_good hz μ hu)
  exact ((measurePreserving_prodAssoc μ (S05.J 2 z) (S44.levelLaw c)).symm
    MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae H

theorem Gap4_of_plan (hf : S44.Q13_fork) (htr : S44.Q13_transport)
    (h : S44.P5_3) (hm : S44.P5_3_mixed)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P474.Gap4 := by
  intro z hz c μ hμ hu
  letI := hμ
  filter_upwards [list_forks hf hz c μ hu, list_regular htr hz c μ hu,
    good_on_random_list htr hm hz c μ hu, list_dyadicKey htr h hm hz c μ hu,
    h3 htr h z hz c μ hμ hu] with w hfork hreg hgood hkey hsingle
  intro i j
  let d := freshMarked w.2.1.1 (w.1 i)
  let e := freshMarked w.2.1.1 (w.1 j)
  let g := S44.geo c d.1.2 d.2 w.2.2
  let g' := S44.geo c e.1.2 e.2 w.2.2
  change S44.NoCommonChildAfter (cutReadout 2 (d, g)) (cutReadout 2 (e, g'))
  by_cases heq : d.2 = e.2
  · have hde : d = e := Prod.ext rfl heq
    have hgg : g = g' := by dsimp [g, g']; rw [hde]
    rw [← hde, ← hgg]
    exact noCommonChildAfter_self (hreg i).1 (hreg i).2.1 (hreg i).2.2
      (hgood i).2.2.2.2.1
  · obtain ⟨k, f, t, hft⟩ := h1 c d e.2 w.2.2 (hreg i).1 (hreg j).1
      (hreg i).2 (hreg j).2 (hfork i j heq)
    exact noCommon_of_fork h2 (hreg i).1 (hreg j).1 (hreg i).2 (hreg j).2
      (hkey i) (hgood i).2.2.2.2.1 (hgood i).2.2.2.2.2 (hsingle i) hft

end CriticalFK.P930
