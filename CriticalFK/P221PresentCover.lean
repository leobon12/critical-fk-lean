import CriticalFK.P221BoundedTransfer
import CriticalFK.P221Mesh
import CriticalFK.P215MeshTransfer

/-! A countable description of finiteness of macroscopic present nodes.
This event can be transferred to random wall sides and to raw restarts. -/
noncomputable section
open MeasureTheory Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

def PresentCover (D : Window) (m : ℝ) (h : Fld D) : Prop :=
  ∀ k : ℕ, ∃ F : Finset (List ℕ), ∀ a : List ℕ, a ∉ F →
    (sweepNode D m h a).present = true →
    ∃ j : ℕ, closure (points (sweepNode D m h a).domain) ⊆
      ball (rationalPoint j) (1 / ((k : ℝ) + 1))

theorem finite_large_present_of_cover {D : Window} {m : ℝ} {h : Fld D}
    (hc : PresentCover D m h) {ε : ℝ} (hε : 0 < ε) :
    {a : List ℕ | (sweepNode D m h a).present = true ∧
      ε ≤ diam (closure (points (sweepNode D m h a).domain))}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨F, hF⟩ := hc k
  apply F.finite_toSet.subset
  rintro a ⟨ha, hd⟩
  by_contra hn
  obtain ⟨j, hj⟩ := hF a hn ha
  have hle := diam_le_of_subset_closedBall
    (by positivity : 0 ≤ 1 / ((k : ℝ) + 1)) (hj.trans ball_subset_closedBall)
  linarith

theorem presentCover_of_finite {D : Window} {m : ℝ} {h : Fld D}
    (hb : Bornology.IsBounded (points D))
    (hf : ∀ ε > 0, {a : List ℕ | (sweepNode D m h a).present = true ∧
      ε ≤ diam (closure (points (sweepNode D m h a).domain))}.Finite) :
    PresentCover D m h := by
  intro k
  have hr : 0 < 1 / ((k : ℝ) + 1) := by positivity
  let F := hf _ (half_pos hr)
  refine ⟨F.toFinset, fun a ha hp => ?_⟩
  have hd : diam (closure (points (sweepNode D m h a).domain)) <
      (1 / ((k : ℝ) + 1)) / 2 := by
    apply lt_of_not_ge
    intro hn
    exact ha (F.mem_toFinset.mpr ⟨hp, hn⟩)
  exact P215.small_set_in_rational_ball
    (hb.subset (P214.sweepNode_domain_subset_root _ _ _ a)).closure hr hd

theorem meas_presentCover (hs : TwoValuedFamilySpec twoValuedFamily) :
    BoundedPropertyMeas PresentCover := by
  intro Ω _ V h N hh hb hN
  unfold PresentCover
  simp only [ofPred_forall, ofPred_exists]
  refine .iInter fun k => .iUnion fun F => .iInter fun a => .iInter fun _ => ?_
  have hA := P215.mnode_sweep hs hh hN a
  refine P212.meas_imp (measurableSet_eq_fun hA.pres measurable_const) ?_
  simp only [ofPred_exists]
  refine .iUnion fun j => ?_
  simpa only [Lib.N27_1Fin.points_win isOpen_ball] using
    (P212.meas_closure_sub hA.dom (measurable_const (a := win (ball (rationalPoint j)
      (1 / ((k : ℝ) + 1))))) (fun ω => hb.subset (hA.le ω)))

theorem presentCover_ae (hmesh : L6_8) : JordanPropertyAE PresentCover := by
  intro D hD m
  filter_upwards [finite_large_present_of hmesh D hD m _
    (Measure.AbsolutelyContinuous.refl _)] with h hh
  exact presentCover_of_finite hD.2 hh

theorem raw_presentCover_ae (h1 : U6_1a) (hmesh : L6_8)
    (D : Window) (hD : IsJordanWindow D) (m : ℝ) :
    ∀ᵐ h ∂gffLaw D (fun _ => m * heightGap),
      rawProperty PresentCover (rootNode D m h) :=
  bounded_raw_property_ae h1 (P210.L6_5_of h1)
    (meas_presentCover h1.1) (presentCover_ae hmesh) D hD m

/-- The Palm statement is needed only for bounded sides here. The event
quantifies over all raw restarts, including descendants of terminal cells. -/
theorem wall_rawPresentCover (h1 : U6_1a) (h2 : P6_1) (hmesh : L6_8) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) →
      rawProperty PresentCover (P211.sideNode J W s) := by
  refine ae_all_iff.mpr fun p => ?_
  exact P211.walls_all
    (fun Ω _ V h N hh hb hN => meas_bounded_rawProperty (meas_presentCover h1.1)
      h1.1 hh hb hN)
    (fun V hV c => raw_presentCover_ae h1 hmesh V hV c) h2.1 h2.2.1 p

end CriticalFK.P221
