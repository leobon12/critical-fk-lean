import CriticalFK.P1827Colour
import CriticalFK.K13Defs
import CriticalFK.K13Roots

/-! P1889, part 2: the blue root of an exploration whose signed field is a painted field has the blue side of the central loop as its
domain (`root_window`). Deterministic. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1889
open I01 S10 P705 K13 P1827

/-- **The blue root is the blue side of the central loop.** -/
theorem root_window {v : Input} {σ : Slice} {w : WallSample} (hw : w.1 = σ.1.1) (hP : Painted .marks v.2.1.1 w) (hG : GoodMarked v.2.1.1)
    (hc : ∃ W, S11.comparisonWalls σ.1.1 σ.1.2.2.1 = some W ∧ S10.WallParity false W ∧ W.loop.trace = frame v.2.1.1.1 '' v.2.1.1.2.1.trace)
    {n : ℕ} (hn : IsRoot σ true n) :
    (caller σ n).node.domain = win (pt ⁻¹' (frame v.2.1.1.1 '' S08.sideDomain v.2.1.1.2.1 v.2.1.1.2.2)) := by
  set s := v.2.1.1 with hs
  have ef : gaugeMap .marks s.1 = frame s.1 := gaugeMap_marks _
  obtain ⟨W, h1, h2, h3⟩ := hc
  obtain ⟨-, g1, g2, g3⟩ := hn
  obtain ⟨⟨-, hg⟩, ⟨i, hi⟩, -⟩ := hG
  have hsi : s.2.1.IsSimple := hi ▸ (hg i).1
  have hin : (OnePoint.infty : ST3.Sphere) ∉ s.2.1.trace := hi ▸ (hg i).2.1
  have h0 : s.1.2 0 ∉ s.2.1.trace := hi ▸ (hg i).2.2.1
  have hS := hP.good.nice.valid
  rw [hw] at hS
  -- the central wall is a wall of the first kind
  have hW : Occurs (walls false σ.1.1) W := by
    unfold S11.comparisonWalls at h1
    split_ifs at h1 with hm
    · have h4 := ((hS true).1 W ⟨_, h1⟩).2.1
      simp only [WallParity, ite_true, Bool.false_eq_true, ite_false] at h2 h4
      omega
    · exact ⟨_, h1⟩
  have hv := ((hS false).1 W hW).1
  have hL : W.loop = s.2.1.map (frame s.1) :=
    P192.simple_eq_of_trace hv.1 (P38.loop_map_simple _ hsi) (h3.trans (P38.loop_map_trace _ _).symm)
  obtain ⟨V, hV, hVW⟩ := hP.good.same.2 W (hw ▸ hW)
  obtain ⟨t, ht⟩ := wall_side hv hsi hin hL s.2.2
  have hLV : V.loop = gaugeLoop .marks s := by rw [hVW.1, hL, ← ef]; rfl
  -- its side with the name of the blue side is blue
  have hz : Zero4 (W.datum t) := by
    have key {u : Side} (hu : frame s.1 (s.1.2 0) ∈ W.side u) : Zero4 (W.datum u) ↔ I01.markBlue s := by
      have h5 : frame s.1 (s.1.2 0) ∈ V.side u := by rwa [P208.sameWall_side hVW]
      rw [← P208.sameWall_datum hVW, ← wallBlue_iff hP.good.valid hV h5, hLV, ← hP.blue, ef]
    have hm : I01.markBlue s ↔ frame s.1 (s.1.2 0) ∈ W.side t := by
      rw [ht, (frame s.1).injective.mem_set_image]; rfl
    by_cases hb : I01.markBlue s
    · exact (key (hm.1 hb)).2 hb
    · rw [zero4_opp h2 t]
      have h6 : frame s.1 (s.1.2 0) ∈ W.loop.traceᶜ := by
        rw [hL, P38.loop_map_trace, mem_compl_iff, (frame s.1).injective.mem_set_image]; exact h0
      have h7 := ((P209.sides hv t).union.ge h6).resolve_left fun h => hb (hm.2 h)
      exact fun h => hb ((key h7).1 h)
  -- the root is a side with datum 0 modulo 4
  let u : Side := if (S11.callerIndex n).2.1 then .left else .right
  have hsel : selectedWall (S11.comparisonWalls σ.1.1) (S11.callerIndex n).1 = W := by
    rw [g2]; simp only [selectedWall, h1, Option.getD_some]
  have ha := kind_zero g1
  have hroot : (caller σ n).node = (caller σ n).root := by
    unfold S11.UnroutedCaller.node
    have : (caller σ n).address = [] := ha
    rw [this]; rfl
  have hdom : (caller σ n).node.domain = sideWindow W u := by
    rw [hroot, ← hsel]; rfl
  have hmean : (caller σ n).node.mean = W.datum u / heightGap := by
    rw [hroot, ← hsel]; rfl
  have hu : Zero4 (W.datum u) := by
    obtain ⟨k, hk⟩ := g3.2 rfl
    refine ⟨k, ?_⟩
    have hg := P705.heightGap_pos.ne'
    rwa [hmean, div_eq_iff hg] at hk
  have : u = t := by
    refine (P209.side_cases t u).resolve_right fun h => ?_
    rw [h] at hu
    exact (zero4_opp h2 t).1 hz hu
  rw [hdom, ← ht, ← this]; rfl

end CriticalFK.P1889
