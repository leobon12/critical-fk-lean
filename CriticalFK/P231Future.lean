import CriticalFK.P231FutureTexts
import CriticalFK.P231Transfer
import CriticalFK.P231Glue
import CriticalFK.P231CallersOf
import CriticalFK.P231Charts

/-! P231: **C6.15-future over the exploration of S44**, from named statements and the clause `JumpNodeClause` of P5.7. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11
open S04 (DiskAut autMap)
open S07 (Node freshTreeUniforms freshMarked)

/-- The property of a tree. -/
def TreeFine (c : ℝ) (w : TreeSp) : Prop := (∀ v, w.2 v ∈ Ioo (0 : ℝ) 1) ∧ ∀ a st, nodeAt c a w = some st → GoodState st

/-- A given target is the target of its fraction. -/
theorem fresh_frac {d : S05.D} {s : ℝ} (hs : 0 < s) (H : S04.CircleLength (d.1.2.2 : Measure ℂ) s) (hx : d.2 ∈ S04.boundaryCircle)
    {y : ℂ} (hy : y ∈ S04.boundaryCircle) : freshMarked d (frac (d, y)) = (d, y) := by
  have e : S04.boundaryLabel (d.1.2.2 : Measure ℂ) d.2 (S04.lengthTurn (d.1.2.2 : Measure ℂ) d.2 y) = y := by
    rw [P91.coord_eq hs H]; exact P91.label_cdf_turn hs H hx hy
  exact Prod.ext rfl e

/-- The branch to a given target is good. -/
theorem end_node {c : ℝ} {d : S05.D} {J : Fld dWin} {y : ℂ} (hy : y ∈ S04.boundaryCircle)
    (h : ∀ᵐ u ∂freshTreeUniforms, TreeFine c ((d, J), Function.update u ([] : Node) (frac (d, y)))) : GoodNode c (d, y) J := by
  obtain ⟨u, hu⟩ := h.exists
  have g : GoodNode c (freshMarked d (Function.update u ([] : Node) (frac (d, y)) [])) J := hu.2 [] _ rfl
  rw [Function.update_self] at g
  obtain ⟨s, hs, H⟩ := g.len
  have e : freshMarked d (frac (d, y)) = (d, y) := fresh_frac (d := d) hs H g.marks.1 hy
  rwa [e] at g

theorem CritFuture_of_parts (h1 : CommonCallers) (h2 : CommonCharts) (hL : S04.L4_4_limit)
    (hT : ∀ c ρ, LengthLaw ρ → ∀ᵐ w ∂treeMix ρ c, TreeFine c w) : CritFuture := by
  intro d hd K U p q P hP Q hQ hPQ
  have := hP.1
  have back : ∀ {R : ComparisonBase → Prop}, (∀ᵐ b ∂P, R b) → ∀ᵐ w ∂Q, R w.1 := by
    intro R hR
    rw [← hPQ.1] at hR
    exact ae_of_ae_map measurable_fst.aemeasurable hR
  have i1 := ae_all_iff.2 fun k : ℤ => slots_tree (c := k * S10.heightGap) hL _ (hT _) hP.2.2.2.2 hPQ
  have i2 := ae_all_iff.2 fun k : ℤ => slots_good (c := k * S10.heightGap) hL _ (hT _) hP.2.2.2.2 hPQ
  have i3 := ae_all_iff.2 fun k : ℤ => slots_mass (c := k * S10.heightGap) hL hP.2.2.2.2 hPQ
  filter_upwards [back (h1 d hd K U p q P hP), back (h2 d hd K U p q P hP),
    back hP.2.2.2.1, i1, i2, i3] with w w1 w2 w3 w4 w5 w6 V hV
  constructor
  · intro s n r m hs hr hi he i hsi hsub hdes
    obtain ⟨k, hrk, hk⟩ := w1.2 s n r m hs hr hi he i hsi hsub hdes
    have hii := internal_mono hi hsub
    obtain ⟨hx, hy⟩ := hV.2 s i r k hsi hrk hii hk
    refine ⟨k, hrk, hk, hx, hy, fun j l ht => ?_⟩
    obtain ⟨A, hA, hM⟩ := w2 s i r k hsi hrk hii hk
    obtain ⟨a, ha⟩ := w1.1 s i hsi
    have ca : (slotCaller d w.1 s i).node.mean * S10.heightGap = a * S10.heightGap := by rw [ha]
    have cb : (slotCaller d w.1 r k).node.mean * S10.heightGap = a * S10.heightGap := by rw [← hk.2.1, ha]
    have ga := end_node ((w6 a s i hsi ca).2 j) (w5 a s i j hsi ca)
    have gb := end_node ((w6 a r k hrk cb).2 l) (w5 a r k l hrk cb)
    have hf := (w3.2.2 s i hsi).2.1
    have M := hM (w.2 s i).1 (w.2 r k).1
    unfold critBranch
    rw [ca, cb]
    exact Match.branch (A := A) ga gb ⟨M.field, M.scalar, mark_eq hA hf (le_of_eq ga.marks.1) (le_of_eq gb.marks.1) hx,
      mark_eq hA hf (le_of_eq ga.marks.2.1) (le_of_eq gb.marks.2.1) ht⟩ hA.2.2
  · have key : ∀ s n r m, Present d w.1 s n → Present d w.1 r m →
        InternalCaller (slotCaller d w.1 s n) (points U) →
        SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 r m) →
        sourcePoint w s n = sourcePoint w r m →
        ∀ᵐ u ∂freshTreeUniforms, critFuture d w s n u = critFuture d w r m u := by
      intro s n r m hs hr hi he hx
      obtain ⟨A, hA, hM⟩ := w2 s n r m hs hr hi he
      obtain ⟨a, ha⟩ := w1.1 s n hs
      have ca : (slotCaller d w.1 s n).node.mean * S10.heightGap = a * S10.heightGap := by rw [ha]
      have cb : (slotCaller d w.1 r m).node.mean * S10.heightGap = a * S10.heightGap := by rw [← he.2.1, ha]
      have M := hM (w.2 s n).1 (w.2 r m).1
      have hf := (w3.2.2 s n hs).2.1
      filter_upwards [w4 a s n hs ca, w4 a r m hr cb] with u ua ub
      have ga : GoodNode _ (freshMarked _ (u [])) _ := ua.2 [] _ rfl
      have gb : GoodNode _ (freshMarked _ (u [])) _ := ub.2 [] _ rfl
      funext v
      unfold critFuture
      rw [ca, cb]
      exact states_same ua.1 M.field M.boundary M.scalar
        (mark_eq hA hf (le_of_eq ga.marks.1) (le_of_eq gb.marks.1) hx) hA.2.2 ua.2 ub.2 v
    simp only [CritSharedFutures, ae_all_iff, eventually_imp_distrib_left]
    exact key

/-- **C6.15-future over S44.** -/
theorem CritFuture_of (hc : S44.R_jumpNodes) (h1 : S10.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.P6_1_local)
    (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique)
    (hq : S44.Q13_transport) : CritFuture :=
  CritFuture_of_parts (CommonCallers_of h1 hb hh hl) (CommonCharts_of hb hh hL hI) hL fun c _ hρ =>
    ae_nodes hc hL hI h1 ht he hu hq hρ c

end CriticalFK.P231
#print axioms CriticalFK.P231.CritFuture_of
