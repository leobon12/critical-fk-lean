import CriticalFK.P928Versions

/-! Explicit coordinate readers for finite-launch requests and histories. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P928
open S07 P474

def childStep (b : BranchSeed) (s : LaunchState) (k : ℕ) (u : ℝ) : LaunchState :=
  (s.branch.exploration.offspring k).elim
    (S44.initialLaunch b.1 b.2.1 b.2.2) (fun ch => S44.childLaunch s ch u)

def postStep (b : BranchSeed) (s : LaunchState) (t : ℝ≥0) (u : ℝ) : LaunchState :=
  (s.branch.exploration.remaining t).elim
    (S44.initialLaunch b.1 b.2.1 b.2.2) (fun ch => S44.postLaunch s ch u)

def siteCode (r : LaunchSite) : ℕ × ℕ × ℕ × ℝ≥0 :=
  match r with
  | .root => (0, 0, 0, 0)
  | .same n => (1, n, 0, 0)
  | .child n k => (2, n, k, 0)
  | .post n t => (3, n, 0, t)

theorem measurable_siteCode : Measurable siteCode := comap_measurable _

theorem step_code (b : BranchSeed) (F : LaunchFamily) (r : LaunchSite × ℝ) :
    step b.1 b.2.1 b.2.2 F r =
      if (siteCode r.1).1 = 0 then
        S44.initialLaunch (freshMarked b.1.1 r.2) b.2.1 b.2.2
      else if (siteCode r.1).1 = 1 then
        { S44.initialLaunch (freshMarked (F (siteCode r.1).2.1).branch.parent.disk r.2)
            (F (siteCode r.1).2.1).constant (F (siteCode r.1).2.1).auxiliary
          with intoAncestor := (F (siteCode r.1).2.1).intoAncestor }
      else if (siteCode r.1).1 = 2 then
        childStep b (F (siteCode r.1).2.1) (siteCode r.1).2.2.1 r.2
      else postStep b (F (siteCode r.1).2.1) (siteCode r.1).2.2.2 r.2 := by
  rcases r with ⟨r, u⟩
  cases r <;> simp [step, siteCode, childStep, postStep]

theorem measurable_history (n : ℕ) : Measurable (fun F => abstractHistory F n) := by
  have hb : Measurable (fun s : LaunchState => s.branch) :=
    (comap_measurable (fun s : LaunchState =>
      (s.branch, s.auxiliary, s.constant, s.intoAncestor))).fst
  have hp : Measurable (fun b : CriticalBranch => b.parent) :=
    (comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).fst
  have he : Measurable (fun b : CriticalBranch => b.exploration) :=
    (comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).snd
  have hpc : Measurable (fun c : S05.Component S05.D =>
      (c.disk, c.chart, c.source, c.target, c.prime, c.boundary)) := comap_measurable _
  have hcd : Measurable (fun c : S05.PinchDisk S05.D => c.disk) :=
    (comap_measurable (fun c : S05.PinchDisk S05.D =>
      (c.disk, c.time, c.side, c.positive, c.perimeter, c.root,
        c.chart, c.prime, c.boundary))).fst
  apply measurable_pi_iff.2
  intro i
  have hbi : Measurable (fun F : LaunchFamily => (F i.val).branch) :=
    hb.comp (measurable_pi_apply i.val)
  have hpar := hpc.comp (hp.comp hbi)
  refine (hpar.fst.prodMk hpar.snd.snd.snd.fst).prodMk
    ((measurable_branchPath.comp hbi).prodMk ?_)
  apply measurable_pi_iff.2
  intro k
  exact (MoT.measurable_option_map hcd).comp ((P114.measurable_offspring k).comp (he.comp hbi))

theorem readable_same {X : Type} [MeasurableSpace X] {μ : Measure X}
    {s : X → LaunchState} (hs : Readable μ s) {u : X → ℝ}
    (hu : AEMeasurable u μ) :
    Readable μ (fun x =>
      { S44.initialLaunch (freshMarked (s x).branch.parent.disk (u x))
          (s x).constant (s x).auxiliary with intoAncestor := (s x).intoAncestor }) := by
  refine ⟨?_, hs.2⟩
  exact (measurable_fresh.comp_aemeasurable (hs.1.fst.fst.prodMk hu)).prodMk hs.1.snd

end CriticalFK.P928
