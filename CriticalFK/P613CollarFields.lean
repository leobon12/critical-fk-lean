import CriticalFK.P613Collar
import CriticalFK.P613RimFields
import CriticalFK.P613Labels
import MoT.SrfGroup

/-! P613: transport of fields and length labels across the common ring. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped Classical ENNReal
namespace CriticalFK.P613
open S49 ST3

theorem ringChart_conf {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) {W : Window} (hs : U ⊆ points W) :
    Conf a (ringWin r) W := by
  refine ⟨?_, ?_, ?_⟩
  · rw [P615.points_ringWin]; exact ha.hol
  · rw [P615.points_ringWin]; exact ha.inj.mono subset_union_left
  · rw [P615.points_ringWin]
    exact fun _ hz => hs (ha.image ▸ mem_image_of_mem a hz)

theorem annularChange_field {r R : ℝ} {U U' K K' : Set ℂ} {p p' : ℂ}
    {a b : ℂ → ℂ} {h h' : PField}
    (ha : P615.FullChart r U K p a) (hb : P615.FullChart r U' K' p' b)
    (hi : InjOn a (P615.cring r)) (hs : U ⊆ points pWin) (hs' : U' ⊆ points pWin)
    (hR : ring R ⊆ U)
    (he : chg 2 (ringWin r) a h = chg 2 (ringWin r) b h') :
    chg 2 (ringWin R) id h = chg 2 (ringWin R) (annularChange r a b) h' := by
  let v := Function.invFunOn a (P615.cring r)
  have hir : InjOn a (ring r) := ha.inj.mono subset_union_left
  have hv (z : ℂ) (hz : z ∈ ring R) : v z ∈ ring r ∧ a (v z) = z := by
    obtain ⟨w, hw, he⟩ := ha.image.symm ▸ hR hz
    have hcw : w ∈ P615.cring r := ⟨hw.1.le, hw.2.le⟩
    have hev : v z = w := by
      dsimp [v]; rw [← he]; exact hi.leftInvOn_invFunOn hcw
    exact ⟨hev ▸ hw, hev ▸ he⟩
  have hvconf : Conf v (ringWin R) (ringWin r) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [P615.points_ringWin]
      have hd := inverse_hol (P615.isOpen_ring r)
        (show ring r ⊆ P615.cring r from fun _ hz => ⟨hz.1.le, hz.2.le⟩) ha.hol hi
      rw [ha.image] at hd
      exact hd.mono hR
    · rw [P615.points_ringWin]
      intro z hz w hw he
      rw [← (hv z hz).2, ← (hv w hw).2, he]
    · rw [P615.points_ringWin, P615.points_ringWin]
      exact fun z hz => (hv z hz).1
  have he' := congrArg (chg 2 (ringWin R) v) he
  rw [chg_comp 2 (ringChart_conf ha.toRingChart hs) hvconf,
    chg_comp 2 (ringChart_conf hb.toRingChart hs') hvconf] at he'
  have hid : chg 2 (ringWin R) (a ∘ v) h = chg 2 (ringWin R) id h := by
    apply S03S2.chg_congr'
    rw [P615.points_ringWin]
    exact fun z hz => (hv z hz).2
  exact hid.symm.trans he'

theorem collar_length_covariant {R : ℝ} {f : ℂ → ℂ} {h h' : PField}
    (H : Collar R f) (honto : f '' S04.boundaryCircle = S04.boundaryCircle)
    (hc : Charted h) (hc' : Charted h')
    (he : chg 2 (ringWin R) id h = chg 2 (ringWin R) f h') :
    (circleLen 2 h).map f = circleLen 2 h' := by
  have hx := hc' R f H.radius.1 H.radius.2 H.hol H.cont H.inj H.maps.image_subset honto
  rw [← he, charted_restrict hc H.radius.1 H.radius.2] at hx
  exact hx

theorem collar_labels {R : ℝ} {f : ℂ → ℂ} {h h' : PField}
    (H : Collar R f) (he : (circleLen 2 h).map f = circleLen 2 h')
    (hp : 0 < perim 2 h) (hf : perim 2 h < ⊤)
    (hν : S04.CircleLength (circleLen 2 h) (perim 2 h).toReal)
    (hν' : S04.CircleLength (circleLen 2 h') (perim 2 h').toReal) :
    ∀ t, f (label 2 h t) = label 2 h' t := by
  have hc : ContinuousOn f S04.boundaryCircle := H.cont.mono subset_union_right
  have hs : perim 2 h' = perim 2 h := by
    unfold perim
    rw [← he, Measure.map_apply_of_aemeasurable (circle_aemeasurable hν.1 hc) MeasurableSet.univ]
    rfl
  rw [hs] at hν'
  exact fun t => label_covariant (ENNReal.toReal_pos hp.ne' hf.ne) hν hν' hc H.edge he
    (fun z hz w hw => collar_turn_order H hz hw) t

#print axioms annularChange_field
#print axioms collar_labels
end CriticalFK.P613
