import CriticalFK.P1905
import CriticalFK.P1904

/-! P2005, part 2 (deterministic): two branches of one fresh disk. The branch j cuts the target i off at a negative jump (`stay_ex`); the branch i cuts the
target j off at the same time (`same_time`); what the branch i cuts off up to this time is disjoint from the piece which carries the target i (`early`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2005
open S07 P1862
open S10 (childDomain heightGap)
open S05 (MarkedD Geometry PinchDisk rawCut rationalPoint bornRegion quantumClock parentTrace targetComponent isPositiveBirth targetCollar)

/-- **Before the fork**: what the second exploration cuts off at an earlier quantum time is disjoint from the disk whose rim carries its target. -/
theorem nest_early {d e : MarkedD} {g h : Geometry} {c : ℝ} {J : Fld dWin} (hs : d.1 = e.1) (hd : P112.Marks d) (he : P112.Marks e)
    (hg : P100.Fair g) (hh : P100.Fair h) (rg : P474.EndpointRegular g) (rh : P474.EndpointRegular h)
    (eg : g = S44.geo c d.1.2 d.2 J) (eh : h = S44.geo c d.1.2 e.2 J)
    (hf : P474.ForkAtMarks c (d.1.2, d.2, e.2) J) (hmono : Monotone (quantumClock 2 e h))
    {n : ℕ} {raw : PinchDisk S05.D} (hr : rawCut 2 d g n = some raw)
    (hy : e.2 ∈ closure (bornRegion d g (rationalPoint n)))
    {n' : ℕ} {raw' : PinchDisk S05.D} (hr' : rawCut 2 e h n' = some raw')
    (hlt : quantumClock 2 e h raw'.time < quantumClock 2 d g raw.time) :
    Disjoint (raw'.chart '' IGBlueprint.D) (raw.chart '' IGBlueprint.D) := by
  obtain ⟨hneg, t, ⟨φ, hc, hm, h0, ht, hp⟩, hdom⟩ := P1904.fork_at hs hd he hg hh eg eh hf hr hy
  have htrace : ∀ r ≤ raw.time, parentTrace e h (φ r) = parentTrace d g r := fun r hr => P1904.trace_marks hs (hp r hr).1
  obtain ⟨hcut, -, er⟩ := P100.raw_iff.1 hr
  have hneg1 : ¬ isPositiveBirth g raw.time := by
    rw [er] at hneg ⊢
    exact of_decide_eq_false hneg
  have hneg2 : ¬ isPositiveBirth h (φ raw.time) := fun hb => hneg1
    ((P474.positiveBirth_prefix rg rh hc hm h0 (fun r hr => (hp r hr).2) le_rfl).2 hb)
  have H : ∀ r < raw.time, P474.ClockPrefix d e g h r φ := by
    intro r hrs
    have hc' := hc.mono (Icc_subset_Icc_right hrs.le)
    have hm' := hm.mono (Icc_subset_Icc_right hrs.le)
    have htr : ∀ v ≤ r, parentTrace e h (φ v) = parentTrace d g v := fun v hv => htrace v (hv.trans hrs.le)
    have hcol : targetCollar (targetComponent d g r) e.2 := by
      refine P982.collar_of_closure hd hg.1 hcut.sub
        (P149.bornRegion_before hcut.2.2.1 (by simpa only [er, P100.recd] using hrs)) hy he.2.1 ?_
      rintro ⟨v, hv, hve⟩
      exact P112.trace_ne he hh.1 (φ v) ((htr v hv.2).trans hve)
    exact ⟨hd, he, hg.1, hh.1, rg, rh, congrArg Prod.fst hs, hc', hm', h0, htr,
      fun v hv => P474.targets_prefix hd hg.1 he hh.1 hc' hm' h0 htr hcol hv, fun v hv => (hp v (hv.trans hrs.le)).2⟩
  have hclock := P1029.clock_of_strict hc hm h0 H hneg1 hneg2 2
  rw [ht] at hclock
  have hsoon : raw'.time ≤ t := by
    by_contra hn
    exact absurd (hclock.symm.le.trans (hmono (not_le.1 hn).le)) (not_le.2 hlt)
  obtain ⟨hcut', -, er'⟩ := P100.raw_iff.1 hr'
  have himg : raw'.chart '' IGBlueprint.D = bornRegion e h (rationalPoint n') := by
    rw [er']; exact (hcut'.chart he hh).bij.image_eq
  have e1 : raw'.time = (S05.birthTime e h (rationalPoint n')).toNNReal := by rw [er']; rfl
  rw [himg, hdom]
  refine (P149.bornRegion_off_target hcut'.2.2.1 hcut'.2.2.2).mono_right ?_
  rw [← e1]
  exact P103.target_antitone e h hsoon

/-- The disk at the fork contains the disk near the second target. -/
theorem fork_cap {d e : MarkedD} {g h : Geometry} {c : ℝ} {J : Fld dWin} (hs : d.1 = e.1) (hd : P112.Marks d) (he : P112.Marks e)
    (hg : P100.Fair g) (hh : P100.Fair h) (eg : g = S44.geo c d.1.2 d.2 J) (eh : h = S44.geo c d.1.2 e.2 J)
    (hf : P474.ForkAtMarks c (d.1.2, d.2, e.2) J) :
    ∃ n raw, rawCut 2 d g n = some raw ∧ raw.positive = false ∧ ∃ ε > 0, P104.cap e.2 ε ⊆ raw.chart '' IGBlueprint.D := by
  obtain ⟨m, f₀, hf₀, hneg, -, t, hsame, hcont⟩ := hf
  rw [← eg] at hf₀ hsame
  rw [← eh] at hsame hcont
  obtain ⟨hcut, hindex, rfl⟩ := P100.raw_iff.1 hf₀
  let f := P100.recd 2 d g (rationalPoint m)
  have hfr : rawCut 2 d g m = some f := P100.raw_iff.2 ⟨hcut, hindex, rfl⟩
  have hcomp : S05.complementAt d g f.time = S05.complementAt e h t := by
    obtain ⟨φ, hc, hm, h0, ht, htrace⟩ := hsame
    rw [← ht]
    exact (P474.complement_prefix (d := d) (e := e) hc hm h0 (fun r hr => P1904.trace_marks hs (htrace r hr).1) le_rfl).symm
  have hdom : f.chart '' IGBlueprint.D = targetComponent e h t :=
    P972.boundaryTarget_of d e g h hd he hg hh.1 m f t hfr hcomp ⟨_, hcont.1.2.1, hcont.2.1⟩
  have hoff : e.2 ∉ parentTrace e h '' Icc 0 t := by
    rintro ⟨s, -, hs⟩
    exact P112.trace_ne he hh.1 s hs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (P104.trace_closed hh.1 t).isOpen_compl e.2 hoff
  refine ⟨m, f, hfr, hneg, ε, hε, ?_⟩
  rw [hdom]
  exact P104.cap_sub he.2.1 (P112.target_spec he hh.1 t) hε fun x hx => ⟨hx.1, hball hx.2⟩

/-- A cut off disk stands at its jump. -/
theorem component_of {B : CriticalBranch} (hM : MatchedJumps B) {n : ℕ} {k : PinchDisk S05.D} (h : B.exploration.offspring n = some k) :
    ∃ a, IsJump (branchPath B) (k.time, a) ∧ jumpComponent B k.time a = some k ∧ (k.positive = true ↔ 0 < sideJump (branchPath B) a k.time) := by
  obtain ⟨a, h1, h2, -, h4⟩ := hM.1 n k h
  obtain ⟨ch, hc⟩ := P229.component_some hM h2
  obtain ⟨m, m1, m2, m3⟩ := P229.component_mem hc
  have e : m = n := (hM.2 _ h2).unique ⟨ch, m1, m2, m3⟩ ⟨k, h, rfl, h1.symm⟩
  subst e
  obtain rfl : ch = k := Option.some.inj (m1.symm.trans h)
  exact ⟨a, h2, hc, h4⟩

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- What is used of all branches of one fresh disk. -/
structure Disk (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ) (h : Fld dWin) : Prop where
  ctx : P212.Ctx d c x y h
  full : P1905.Fulls d c x y h
  ne : ∀ i j, i ≠ j → y i ≠ y j
  fine : ∀ j, P1904.Fine (S44.signedSample (c * heightGap) (P1904.mark j (d, x, y), h))
  fork : ∀ j i, y j ≠ y i → P474.ForkAtMarks (c * heightGap) (x, y j, y i) h
  len : ∃ s, 0 < s ∧ S04.CircleLength (d.2.2 : Measure ℂ) s

namespace Disk
variable (Y : Disk d c x y h) {i j : ℕ}
include Y

theorem unit (j : ℕ) : ‖y j‖ = 1 := (Y.ctx.mark j).2.1

/-- **The target i is cut off by the branch j at a negative jump**, strictly inside the interval which is jumped over. -/
theorem stay_ex (hij : i ≠ j) : ∃ e k, Piece (d, x, y) c h j e k ∧ ¬ 0 < sideJump (branchPath (br (d, x, y) c h j)) e.2 e.1 ∧
    Stay (d, x, y) c h j e i ∧ ¬ Disjoint (childDomain k) (P212.FS c x y h i) := by
  have F := Y.fine j
  have F' := Y.fine i
  have X := Y.ctx
  obtain ⟨n, raw, hr, hneg, ε, hε, hcap⟩ := fork_cap (d := P1904.mark j (d, x, y)) (e := P1904.mark i (d, x, y)) rfl F.marks F'.marks F.fair F'.fair rfl rfl
    (Y.fork j i (Y.ne j i hij.symm))
  have ho : (br (d, x, y) c h j).exploration.offspring n =
      some (S05.pinchChild 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) raw) := by
    show (rawCut 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) n).map _ = _
    rw [show rawCut 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) n = some raw from hr]; rfl
  obtain ⟨a, a1, a2, a3⟩ := component_of (B := br (d, x, y) c h j) F.matched ho
  set k := S05.pinchChild 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) raw with hk
  have hP : Piece (d, x, y) c h j (k.time, a) k := ⟨a1, a2⟩
  have hn : ¬ 0 < sideJump (branchPath (br (d, x, y) c h j)) a k.time := fun hp => by
    have : raw.positive = true := a3.2 hp
    rw [hneg] at this; exact absurd this (by decide)
  have hmeet : ¬ Disjoint (childDomain k) (P212.FS c x y h i) := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((X.tour i).lim.eventually (ball_mem_nhds (y i) hε))
    obtain ⟨u, hu, huD⟩ := P1905.leaves (X.mark i) (X.gen i) (lt_add_of_pos_right T one_pos)
    exact not_disjoint_iff.2 ⟨_, hcap ⟨huD, hT u hu.1.le⟩, by rw [P212.FS, (X.tour i).found]; exact Or.inr ⟨u, rfl⟩⟩
  exact ⟨(k.time, a), k, hP, hn, P1905.meets_stay X Y.full Y.ne hP hn hmeet, hmeet⟩

end Disk
end CriticalFK.P2005
