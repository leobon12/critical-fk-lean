import CriticalFK.P766JChild
import CriticalFK.P470Cone

/-! Copy of `P470Views` for the path `jumpReadout` (P766).
P470: one disk with two labels: almost surely the two views fit together. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut pinchRun pinchChild J K incomingPrime primePreimage total)
open S04 (boundaryLabel)
open F04 (positiveQuadrant)
open P112 (Marks)
open P100 (Fine2)

/-- The point with the label `ρ`. -/
def lab (ρ : ℝ) (S : S05.D) : ℂ := boundaryLabel S.1.2.2 S.2 ρ
/-- The sample with the second mark at `ρ`. -/
def inp (ρ : ℝ) (ω : S05.D × Fld dWin) : MarkedD × Fld dWin := ((ω.1, lab ρ ω.1), ω.2)
/-- A rooted disk and an independent field. -/
abbrev Pw (s : ℝ) : Measure (S05.D × Fld dWin) := (K 2 s).prod (levelLaw 0)

theorem measurable_lab (ρ : ℝ) : Measurable (lab ρ) := (P91.measurable_mark ρ).snd
theorem measurable_inp (ρ : ℝ) : Measurable (inp ρ) := (measurable_fst.prodMk ((measurable_lab ρ).comp measurable_fst)).prodMk measurable_snd

theorem K_prob' {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (K 2 s) := by
  have hz : ((s / 2, s / 2) : ℝ × ℝ) ∈ positiveQuadrant := ⟨half_pos hs, half_pos hs⟩
  have := J_prob hz
  have ht : total ((s / 2, s / 2) : ℝ × ℝ) = s := add_halves s
  have e : (J 2 (s / 2, s / 2)).map Prod.fst = K 2 (total ((s / 2, s / 2) : ℝ × ℝ)) := P91.prescribed_fst _
  rw [← ht, ← e]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this

instance K_fin (s : ℝ) : IsFiniteMeasure (K 2 s) := ⟨(P101.K_le (Or.inr rfl) s).trans_lt ENNReal.one_lt_top⟩

theorem inp_law {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : (Pw (total z)).map (inp (ratio z)) = sL z := by
  have := K_prob' (add_pos hz.1 hz.2 : 0 < total z)
  have k := Measure.map_prod_map (K 2 (total z)) (levelLaw 0) (f := fun S : S05.D => ((S, lab (ratio z) S) : MarkedD)) (g := id)
    (P91.measurable_mark _) measurable_id
  rw [Measure.map_id] at k
  exact k.symm

/-- An almost sure property of the sample with the split `z`. -/
theorem ae_inp {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {p : MarkedD × Fld dWin → Prop} (h : ∀ᵐ w ∂sL z, p w) :
    ∀ᵐ ω ∂Pw (total z), p (inp (ratio z) ω) := by
  rw [← inp_law hz] at h
  exact ae_of_ae_map (measurable_inp _).aemeasurable h

/-- The two views of one sample. -/
structure Dbl (z z' : ℝ × ℝ) (ω : S05.D × Fld dWin) (n n₂ : ℕ) (ch ch₂ : PinchDisk S05.D) (t t₂ : ℝ≥0) : Prop where
  smp : Smp z (inp (ratio z) ω)
  smp' : Smp z' (inp (ratio z') ω)
  pair : Pair (cF (inp (ratio z) ω)) (cF (inp (ratio z') ω)) ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 n n₂ ch ch₂ t t₂
  pair' : Pair (cF (inp (ratio z') ω)) (cF (inp (ratio z) ω)) ω.1.1 ω.1.2 (lab (ratio z') ω.1) (lab (ratio z) ω.1) ω.2 n₂ n ch₂ ch t₂ t
  /-- the field in the disk cut off is regular -/
  fok : FOK (chordField 0 (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).1.2
    (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).2 (Fork.fld ω.2 ch))

/-- The regularity of the field in the disk cut off gives the last two fields of a pair. -/
theorem fork_fine {z z' : ℝ × ℝ} {ω : S05.D × Fld dWin} {n : ℕ} {ch : PinchDisk S05.D} {t : ℝ≥0}
    (F : Fork ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 n ch t)
    (hc : ∀ n, NCut n (inp (ratio z') ω).1 (gE (inp (ratio z') ω)) → GoodMarks (xN n ((inp (ratio z') ω).1, gE (inp (ratio z') ω)))
      (yN n (lab (ratio z) ω.1) ((inp (ratio z') ω).1, gE (inp (ratio z') ω))) →
      FOK (chordField 0 (xN n ((inp (ratio z') ω).1, gE (inp (ratio z') ω))) (yN n (lab (ratio z) ω.1) ((inp (ratio z') ω).1, gE (inp (ratio z') ω)))
        (kF n (inp (ratio z') ω).1 (gE (inp (ratio z') ω)) ω.2))) :
    FOK (chordField 0 (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).1.2
      (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).2 (Fork.fld ω.2 ch)) ∧
    Fine2 (Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch) ∧
    ∀ r : ℝ≥0, 0 < r → ∃ n ∈ posi (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch) (Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch),
      0 < rawT (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch) (Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch) n ∧
      rawT (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch) (Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch) n < r := by
  have hcut : rawCut 2 (inp (ratio z') ω).1 (gE (inp (ratio z') ω)) n = some ch := F.cut
  have ex : xN n ((inp (ratio z') ω).1, gE (inp (ratio z') ω)) = (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).1.2 := by
    unfold xN; rw [hcut]; rfl
  have ey : yN n (lab (ratio z) ω.1) ((inp (ratio z') ω).1, gE (inp (ratio z') ω)) = (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).2 := by
    unfold yN; rw [hcut]; rfl
  have ek : kF n (inp (ratio z') ω).1 (gE (inp (ratio z') ω)) ω.2 = Fork.fld ω.2 ch := by
    unfold kF; rw [hcut]; rfl
  have hg : GoodMarks (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).1.2
      (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch).2 := F.cont.1
  have hf := hc n ⟨ch, hcut, F.neg⟩ (by rw [ex, ey]; exact hg)
  rw [ex, ey, ek] at hf
  have eg : Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch = S44.crit _ := S44.geometry_eq _ _ _ _ hg
  have hfin : Fine2 (Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 ch) := by rw [eg]; exact hf.fin
  exact ⟨hf, hfin, fun r hr => tour_early (by rw [eg]; exact hf.tour) hf.lps hg hfin hf.dense hr⟩

theorem ae_fork (H : Q13_fork) {s : ℝ} (hs : 0 < s) {ρ ρ' : ℝ} (hg : ∀ᵐ S ∂K 2 s, GoodMarks S.2 (lab ρ S) ∧ GoodMarks S.2 (lab ρ' S) ∧ lab ρ S ≠ lab ρ' S) :
    ∀ᵐ ω ∂Pw s, ∃ n ch t, Fork ω.1.1 ω.1.2 (lab ρ ω.1) (lab ρ' ω.1) ω.2 n ch t := by
  have := K_prob' hs
  have m : Measurable fun S : S05.D => ((S.2, lab ρ' S, lab ρ S) : ℂ × ℂ × ℂ) := measurable_snd.prodMk ((measurable_lab _).prodMk (measurable_lab _))
  have hms : MeasurableSet {e : ℂ × ℂ × ℂ | GoodMarks e.1 e.2.1 ∧ GoodMarks e.1 e.2.2 ∧ e.2.1 ≠ e.2.2} := by
    have h1 : Measurable fun e : ℂ × ℂ × ℂ => ((0 : ℝ), e.1, e.2.1) := measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst)
    have h2 : Measurable fun e : ℂ × ℂ × ℂ => ((0 : ℝ), e.1, e.2.2) := measurable_const.prodMk (measurable_fst.prodMk measurable_snd.snd)
    exact (h1 P231.measurableSet_marks).inter ((h2 P231.measurableSet_marks).inter (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)
  have hν : TwoTargets ((K 2 s).map fun S : S05.D => ((S.2, lab ρ' S, lab ρ S) : ℂ × ℂ × ℂ)) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance, (ae_map_iff m.aemeasurable hms).2 ?_⟩
    exact hg.mono fun S hS => ⟨hS.2.1, hS.1, hS.2.2.symm⟩
  have h := H 0 _ hν
  have k := Measure.map_prod_map (K 2 s) (levelLaw 0) m measurable_id
  rw [Measure.map_id] at k
  rw [k] at h
  have h1 := ae_of_ae_map (m.prodMap measurable_id).aemeasurable h
  filter_upwards [h1] with ω hω
  obtain ⟨n, ch, t, F⟩ := fork_of hω ω.1.1
  exact ⟨n, ch, t, F⟩

theorem Hyp.ae_dbl (H : Hyp) {z z' : ℝ × ℝ} (T : Typ z) (T' : Typ z') (ht : total z = total z') (hne : z ≠ z') :
    ∀ᵐ ω ∂Pw (total z), ∃ n n₂ ch ch₂ t t₂, Dbl z z' ω n n₂ ch ch₂ t t₂ := by
  have hs : 0 < total z := add_pos T.pos.1 T.pos.2
  have := K_prob' hs
  have a1 := ae_inp T.pos (H.ae_smp T)
  have a2 := ae_inp T'.pos (H.ae_smp T')
  rw [← ht] at a2
  have a0 : ∀ᵐ ω ∂Pw (total z), GoodMarks ω.1.2 (lab (ratio z) ω.1) ∧ GoodMarks ω.1.2 (lab (ratio z') ω.1) ∧ lab (ratio z) ω.1 ≠ lab (ratio z') ω.1 := by
    filter_upwards [a1, a2] with ω s1 s2
    refine ⟨s1.gm, s2.gm, fun h => hne ?_⟩
    have e : inp (ratio z) ω = inp (ratio z') ω := by unfold inp; rw [h]
    rw [← s1.pok.start, ← s2.pok.start, e]
  have a3 : ∀ᵐ S ∂K 2 (total z), GoodMarks S.2 (lab (ratio z) S) ∧ GoodMarks S.2 (lab (ratio z') S) ∧ lab (ratio z) S ≠ lab (ratio z') S :=
    (Measure.ae_ae_of_ae_prod a0).mono fun S hS => hS.exists.choose_spec
  have b1 := ae_fork H.fork hs a3
  have b2 := ae_fork H.fork hs (a3.mono fun S hS => ⟨hS.2.1, hS.1, hS.2.2.symm⟩)
  have c := ae_inp T'.pos (H.ae_child T'.pos (y := fun d => lab (ratio z) d.1) ((measurable_lab _).comp measurable_fst))
  have c' := ae_inp T.pos (H.ae_child T.pos (y := fun d => lab (ratio z') d.1) ((measurable_lab _).comp measurable_fst))
  rw [← ht] at c
  filter_upwards [a1, a2, b1, b2, c, c'] with ω s1 s2 ⟨n, ch, t, F⟩ ⟨n₂, ch₂, t₂, F₂⟩ hc hc'
  have V : Views ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio z') ω.1) ω.2 := ⟨s1.dok.marks, s2.dok.marks, s1.good.clk.fin, s2.good.clk.fin⟩
  obtain ⟨f1, f2, f3⟩ := fork_fine F hc
  obtain ⟨-, f5, f6⟩ := fork_fine (z := z') (z' := z) F₂ hc'
  exact ⟨n, n₂, ch, ch₂, t, t₂, s1, s2, ⟨V, s1.good, s2.good, s1.dok.fine, F, F₂, f2, f3, s1.own, s2.own, s1.cuts, s2.cuts⟩, ⟨V.symm, s2.good, s1.good, s1.dok.fine, F₂, F, f5, f6, s2.own, s1.own, s2.cuts, s1.cuts⟩, f1⟩

end CriticalFK.P766.J
