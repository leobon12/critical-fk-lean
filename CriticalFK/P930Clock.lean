import CriticalFK.P474ListChildren

/-! The clock comparison needed at a separating child. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P930
open S05 S07 P474

def SingleJumps (v : CornerPath) : Prop :=
  ∀ t, sideJump v .left t = 0 ∨ sideJump v .right t = 0

theorem offspring_time_unique {b : CriticalBranch} (hm : MatchedJumps b)
    (hs : SingleJumps (branchPath b)) {n m : ℕ} {c e : PinchDisk S05.D}
    (hc : b.exploration.offspring n = some c)
    (he : b.exploration.offspring m = some e) (ht : c.time = e.time) : n = m := by
  obtain ⟨a, ha, hj, -⟩ := hm.1 n c hc
  obtain ⟨a', ha', hj', -⟩ := hm.1 m e he
  have haa : a = a' := by
    have H := hs c.time
    rw [← ht] at hj'
    cases a <;> cases a' <;> simp_all [IsJump]
  subst a'
  exact (hm.2 _ hj).unique ⟨c, hc, rfl, ha.symm⟩
    ⟨e, he, ht.symm, ha'.symm⟩

theorem raw_offspring {d : MarkedD} {g : Geometry} {n : ℕ}
    {c : PinchDisk S05.D} (hc : rawCut 2 d g n = some c) :
    (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g c) := by
  change (rawCut 2 d g n).map _ = _
  rw [hc]; rfl

theorem raw_quantum_pos {d : MarkedD} {g : Geometry}
    (hm : MatchedJumps (cutReadout 2 (d, g))) {n : ℕ}
    {c : PinchDisk S05.D} (hc : rawCut 2 d g n = some c) :
    0 < quantumClock 2 d g c.time := by
  obtain ⟨a, -, hj, -⟩ := hm.1 n _ (raw_offspring hc)
  exact Real.toNNReal_pos.1 hj.1

theorem raw_time_unique {d : MarkedD} {g : Geometry}
    (hm : MatchedJumps (cutReadout 2 (d, g)))
    (hs : SingleJumps (branchPath (cutReadout 2 (d, g))))
    {n m : ℕ} {c e : PinchDisk S05.D}
    (hc : rawCut 2 d g n = some c) (he : rawCut 2 d g m = some e)
    (ht : c.time = e.time) : n = m :=
  offspring_time_unique hm hs (raw_offspring hc) (raw_offspring he)
    (congrArg (fun s => (quantumClock 2 d g s).toNNReal) ht)

/-- A child strictly before the fork has its inverse clock strictly before it.
The intermediate positive jump avoids any continuity assumption on the raw clock. -/
theorem complete_before_raw {d : MarkedD} {g : Geometry}
    (hk : DyadicKey d g) (hm : MatchedJumps (cutReadout 2 (d, g)))
    (hi : IntrinsicClock (branchPath (cutReadout 2 (d, g))))
    (hs : SingleJumps (branchPath (cutReadout 2 (d, g))))
    {n m : ℕ} {c e : PinchDisk S05.D}
    (hc : rawCut 2 d g n = some c) (he : rawCut 2 d g m = some e)
    (ht : c.time < e.time) :
    completeAt 2 d g (pinchChild 2 d g c).time < e.time := by
  have hp := raw_quantum_pos hm he
  have hle : (pinchChild 2 d g c).time ≤ (pinchChild 2 d g e).time :=
    Real.toNNReal_mono (dyadic_clock_le hk ht.le hp)
  have hlt : (pinchChild 2 d g c).time < (pinchChild 2 d g e).time := by
    apply lt_of_le_of_ne hle
    intro H
    have hnm := offspring_time_unique hm hs (raw_offspring hc) (raw_offspring he) H
    subst m
    have hce := Option.some.inj (hc.symm.trans he)
    exact ht.ne (congrArg PinchDisk.time hce)
  obtain ⟨T, hcT, hTe⟩ := exists_between hlt
  obtain ⟨a, -, hej, -⟩ := hm.1 m _ (raw_offspring he)
  have hTd : (T : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1 :=
    (ENNReal.coe_lt_coe.2 hTe).trans hej.2.1
  obtain ⟨u, hu, huj⟩ := intrinsic_positive_active hi .left hcT hTd
  obtain ⟨k, hkpos, hku, -⟩ := P230.jump_posi hm
    ⟨zero_le.trans_lt hu.1, (ENNReal.coe_le_coe.2 hu.2).trans_lt hTd, huj.ne'⟩ huj
  obtain ⟨f, hf, -⟩ := hkpos
  have heq : (quantumClock 2 d g f.time).toNNReal = u := by
    simpa only [P230.qT, (P230.raw_fields hf).2.1] using hku
  have hpf := raw_quantum_pos hm hf
  have hfe : f.time < e.time := by
    by_contra H
    have H' := Real.toNNReal_mono (dyadic_clock_le hk (le_of_not_gt H) hpf)
    rw [heq] at H'
    exact (hu.2.trans_lt hTe).not_ge H'
  have hcf : ((pinchChild 2 d g c).time : ℝ) < quantumClock 2 d g f.time := by
    have H := NNReal.coe_lt_coe.2 hu.1
    rw [← heq, Real.coe_toNNReal _ hpf.le] at H
    exact H
  have hle : completeAt 2 d g (pinchChild 2 d g c).time ≤ f.time :=
    csInf_le (OrderBot.bddBelow _) (show f.time ∈
      {s : ℝ≥0 | ((pinchChild 2 d g c).time : ℝ) < quantumClock 2 d g s} from hcf)
  exact hle.trans_lt hfe

end CriticalFK.P930
