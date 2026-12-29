import CriticalFK.P644FairSym
import CriticalFK.P644Reflect
import CriticalFK.P644SideA
import CriticalFK.P357Two
import CriticalFK.P209Glue
import CriticalFK.P1091Side

/-! P644, third part: the side layers of the image of a counted sample. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P644.Fair
open S10

theorem tv_all : P201.TV := ⟨P201.U6_1a_new.1, P201.U6_1a_new.2.1⟩

/-- The two-valued set with symmetric offsets does not see `h ↦ e h + c`. -/
theorem layer_mv {V : Window} (hV : IsDirichletDomain V) {e : ℝ} (he : e = 1 ∨ e = -1) (c m : ℝ) :
    ∀ᵐ T ∂gffLaw V (fun _ => m), (P202.tv V (e * m + c) (mv e c T)).trace = (P202.tv V m T).trace := by
  rcases he with rfl | rfl
  · filter_upwards [P357.layer_shift P201.U6_1a_new hV m c] with T hT
    have e1 : mv 1 c T = shift T c := by unfold mv; rw [one_smul]
    rw [e1, one_mul]; exact hT.1
  · have hg : 0 < 2 * heightGap := mul_pos two_pos heightGap_pos
    have h1 := P357.layer_shift P201.U6_1a_new hV m (c - 2 * m)
    rw [← P212.gffLaw_flip (P202.admissible_of_dirichlet hV) m] at h1
    filter_upwards [twoValued_flip tv_all hV m hg hg (by linarith),
      ae_of_ae_map (P212.measurable_flipF m).aemeasurable h1] with T h2 h3
    have e1 : mv (-1) c T = shift (P212.flipF m T) (c - 2 * m) := N25_2Pin.fld_ext fun φ => by
      rw [mv_apply, N25_2Pin.shift_apply, P212.flipF_apply]; ring
    rw [e1, show -1 * m + c = m + (c - 2 * m) by ring, h3.1]
    exact h2.1

theorem restrict_mv (V : Window) (e c : ℝ) (h : PlaneField) :
    restrictField V (mv e c h) = mv e c (restrictField V h) := by
  have e1 : ∀ (k : PlaneField) (φ : Test V), restrictField V k φ = k (InteractingSLE.GFF.testIncl V ⊤ φ) := fun k φ => by
    rw [Lib.N25_2.restrictField_eq le_top]; rfl
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [mv_apply, e1, e1, mv_apply]
  congr 2
  unfold mass
  rw [InteractingSLE.GFF.coe_testIncl le_top]

namespace Sym
variable (Y : Sym)

theorem measurable_c : Measurable Y.c :=
  (measurable_of_countable fun l : ℤ => Y.c₀ + Y.k l * commonPeriod).comp P209.measurable_level

/-- The layer of the image is the layer on the corresponding side. -/
theorem ae_layer (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    (s : Side) : ∀ᵐ x ∂wallCampbell Q, (sideLayer (Y.G x) s).trace = (sideLayer x (Y.π s)).trace := by
  obtain ⟨L, hm, he⟩ := P1013.exists_measurable_lift hQ
  let R : Set (Wall × PlaneField) :=
    {x | (P202.lay s (Y.T x.1, mv Y.e (Y.c x.1) x.2)).trace = (P202.lay (Y.π s) x).trace}
  have hmv : Measurable fun x : Wall × PlaneField => mv Y.e (Y.c x.1) x.2 := measurable_distOn_iff.2 fun φ => by
    simp only [mv_apply]
    exact (((measurable_distOn_apply φ).comp measurable_snd).const_mul _).add
      ((Y.measurable_c.comp measurable_fst).mul_const _)
  have hR : MeasurableSet R := P209.meas_trace_eq
    ((measurable_lay tv_all s).comp ((Y.mT.comp measurable_fst).prodMk hmv)) (measurable_lay tv_all _)
  have hkey : ∀ W : Wall, W.Valid → ∀ h : PlaneField, (W, h) ∈ R ↔
      (P202.tv (sideWindow W (Y.π s)) (Y.e * W.datum (Y.π s) + Y.c W)
        (mv Y.e (Y.c W) (restrictField (sideWindow W (Y.π s)) h))).trace =
      (P202.tv (sideWindow W (Y.π s)) (W.datum (Y.π s)) (restrictField (sideWindow W (Y.π s)) h)).trace := by
    intro W hW h
    show (P202.lay s (Y.T W, mv Y.e (Y.c W) h)).trace = _ ↔ _
    rw [P202.lay_eq (Y.valid W hW), P202.lay_eq hW, Y.window hW, Y.datum, restrict_mv]
    rfl
  have h1 := P1091.side_transfer hQ hm he (Y.π s) hR fun W hW hp μ _ hμ => by
    have h2 := layer_mv (P202.side_dirichlet hW hp (Y.π s)) Y.he (Y.c W) (W.datum (Y.π s))
    rw [← hμ] at h2
    filter_upwards [ae_of_ae_map (N2_3R.measurable_restrictField le_top).aemeasurable h2] with k hk
    exact (hkey W hW k).2 hk
  filter_upwards [h1, ae_off_pole hC hQ, P1013.ae_counted_valid hQ, hQ.2.2.2.2.2.2.1] with x h2 h3 hW hL
  have h4 := (hkey x.2 hW _).1 (h2 h3)
  have h5 : liftAtWall (Y.G x).1.1 (Y.G x).2 = mv Y.e (Y.c x.2) (liftAtWall x.1.1 x.2) := Y.lift_eq hW hL
  have h6 : sideLayer (Y.G x) s = P202.tv (sideWindow (Y.T x.2) s) ((Y.T x.2).datum s)
    (restrictField (sideWindow (Y.T x.2) s) (liftAtWall (Y.G x).1.1 (Y.G x).2)) := rfl
  rw [h6, h5, Y.window hW, Y.datum, restrict_mv]
  exact h4

end Sym
end CriticalFK.P644.Fair
