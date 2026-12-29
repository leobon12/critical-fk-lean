import CriticalFK.P1029
import CriticalFK.P972
import CriticalFK.P980Data

/-! P1904, part 1 (deterministic): two explorations of one field from one source. If the second target lies on the rim of a disk which the first
exploration cuts off, then everything which the second one cuts off at a later quantum time lies in this disk. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1904
open S05 S07

/-- The trace reads only the marks. -/
theorem trace_marks {d e : MarkedD} {g h : Geometry} {s t : ℝ≥0} (hs : d.1 = e.1)
    (H : parentTrace (geometricMarks d.1.2 e.2) h s = parentTrace (geometricMarks d.1.2 d.2) g t) : parentTrace e h s = parentTrace d g t := by
  obtain ⟨d1, y⟩ := d
  obtain ⟨e1, y'⟩ := e
  obtain rfl : d1 = e1 := hs
  exact H

/-- The fork, seen from the disk `raw` whose rim carries the second target. -/
theorem fork_at {d e : MarkedD} {g h : Geometry} {c : ℝ} {J : Fld dWin} (hs : d.1 = e.1) (hd : P112.Marks d) (he : P112.Marks e)
    (hg : P100.Fair g) (hh : P100.Fair h) (eg : g = S44.geo c d.1.2 d.2 J) (eh : h = S44.geo c d.1.2 e.2 J)
    (hf : P474.ForkAtMarks c (d.1.2, d.2, e.2) J) {n : ℕ} {raw : PinchDisk S05.D} (hr : rawCut 2 d g n = some raw)
    (hy : e.2 ∈ closure (bornRegion d g (rationalPoint n))) :
    raw.positive = false ∧ ∃ t, S44.SameUntil d.1.2 d.2 e.2 g h raw.time t ∧ raw.chart '' IGBlueprint.D = targetComponent e h t := by
  obtain ⟨m, f₀, hf₀, hneg, -, t, hsame, hcont⟩ := hf
  rw [← eg] at hf₀ hsame
  rw [← eh] at hsame hcont
  obtain ⟨hcut, hindex, rfl⟩ := P100.raw_iff.1 hf₀
  let f := P100.recd 2 d g (rationalPoint m)
  have hfr : rawCut 2 d g m = some f := P100.raw_iff.2 ⟨hcut, hindex, rfl⟩
  have hcomp : complementAt d g f.time = complementAt e h t := by
    obtain ⟨φ, hc, hm, h0, ht, htrace⟩ := hsame
    rw [← ht]
    exact (P474.complement_prefix (d := d) (e := e) hc hm h0 (fun r hr => trace_marks hs (htrace r hr).1) le_rfl).symm
  have hdom : f.chart '' IGBlueprint.D = targetComponent e h t :=
    P972.boundaryTarget_of d e g h hd he hg hh.1 m f t hfr hcomp ⟨_, hcont.1.2.1, hcont.2.1⟩
  have hoff : e.2 ∉ parentTrace e h '' Icc 0 t := by
    rintro ⟨s, -, hs⟩
    exact P112.trace_ne he hh.1 s hs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (P104.trace_closed hh.1 t).isOpen_compl e.2 hoff
  have hcap : P104.cap e.2 ε ⊆ f.chart '' IGBlueprint.D := by
    rw [hdom]
    exact P104.cap_sub he.2.1 (P112.target_spec he hh.1 t) hε fun x hx => ⟨hx.1, hball hx.2⟩
  have hcuts := (P100.raw_iff.1 hr).1
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.1 hy ε hε
  have hxf : x ∈ f.chart '' IGBlueprint.D := hcap ⟨hcuts.sub hx, by simpa only [Metric.mem_ball, dist_comm] using hdist⟩
  have hfchart : P112.Cht (bornRegion d g (rationalPoint m)) f.chart := hcut.chart hd hg
  have hxf' : x ∈ bornRegion d g (rationalPoint m) := hfchart.bij.image_eq ▸ hxf
  have hn : n = m := by
    by_contra hne
    exact Set.disjoint_left.1 (P149.rawCut_regions_disjoint hr hfr hne) hx hxf'
  have heq : raw = f := Option.some.inj (hr.symm.trans (hn ▸ hfr))
  rw [heq]
  exact ⟨hneg, t, hsame, hdom⟩

/-- **Nesting after the fork.** -/
theorem nest {d e : MarkedD} {g h : Geometry} {c : ℝ} {J : Fld dWin} (hs : d.1 = e.1) (hd : P112.Marks d) (he : P112.Marks e)
    (hg : P100.Fair g) (hh : P100.Fair h) (rg : P474.EndpointRegular g) (rh : P474.EndpointRegular h)
    (eg : g = S44.geo c d.1.2 d.2 J) (eh : h = S44.geo c d.1.2 e.2 J)
    (hf : P474.ForkAtMarks c (d.1.2, d.2, e.2) J) (hmono : Monotone (quantumClock 2 e h))
    {n : ℕ} {raw : PinchDisk S05.D} (hr : rawCut 2 d g n = some raw)
    (hy : e.2 ∈ closure (bornRegion d g (rationalPoint n)))
    {n' : ℕ} {raw' : PinchDisk S05.D} (hr' : rawCut 2 e h n' = some raw')
    (hlt : quantumClock 2 d g raw.time < quantumClock 2 e h raw'.time) :
    raw'.chart '' IGBlueprint.D ⊆ raw.chart '' IGBlueprint.D := by
  obtain ⟨hneg, t, ⟨φ, hc, hm, h0, ht, hp⟩, hdom⟩ := fork_at hs hd he hg hh eg eh hf hr hy
  have htrace : ∀ r ≤ raw.time, parentTrace e h (φ r) = parentTrace d g r := fun r hr => trace_marks hs (hp r hr).1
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
  have hlate : t < raw'.time := by
    by_contra hn
    exact absurd ((hmono (not_lt.1 hn)).trans hclock.le) (not_le.2 hlt)
  obtain ⟨hcut', -, er'⟩ := P100.raw_iff.1 hr'
  have himg : raw'.chart '' IGBlueprint.D = bornRegion e h (rationalPoint n') := by
    rw [er']; exact (hcut'.chart he hh).bij.image_eq
  rw [himg, hdom]
  exact P149.bornRegion_before hcut'.2.2.1 (by simpa only [er', P100.recd] using hlate)

end CriticalFK.P1904
