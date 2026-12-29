import CriticalFK.P1206Record
import CriticalFK.P1206Move
import CriticalFK.P1206Trace
import CriticalFK.P1897Callers
import CriticalFK.P227NodesAll
import CriticalFK.P211Side
import CriticalFK.P1901Off
import MoT.S06P3B

/-! P2055, part 1: **the canonical lift of a moved wall is the moved lift, without a period** (`no_period`). The boundary trace of the lift on a bounded side can be read in ALL charts of this side
(`Traced`, almost sure for the auxiliary field), so also in the moved chart, where the moved lift has the old trace. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open S10 P205
open P1897 (af afH af_conf bk mvP)

/-- On the bounded sides the trace of the lift holds in all measurable charts. -/
def Traced (J : AuxiliaryField) : Prop := ∀ W, Occurs (walls false J) W → ∀ s, Bornology.IsBounded (points (sideWindow W s)) →
  P1194.CellEvent (sideWindow W s) (W.datum s) (restrictField (sideWindow W s) (liftAtWall J W))

theorem bounded_disk {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side} (h : Bornology.IsBounded (points (sideWindow W s))) :
    S43.BoundedDisk (sideWindow W s) := P1206.side_disk hW (P211.bounded_no_pole hW h) hp

theorem measurable_test : MeasurableSet {y : Window × ℝ × PlaneField | Bornology.IsBounded (points y.1) → P1194.CellEvent y.1 y.2.1 (restrictField y.1 y.2.2)} := by
  have h1 : MeasurableSet {y : Window × ℝ × PlaneField | Bornology.IsBounded (points y.1)} :=
    P1206.measurableSet_bounded.preimage (f := fun y : Window × ℝ × PlaneField => ((y.2.2,y.1,y.2.1) : P1206.Rd)) (by fun_prop)
  have h2 : MeasurableSet {y : Window × ℝ × PlaneField | y.1 ≤ ⊤ ∧ P1194.CellEvent y.1 y.2.1 (restrictField y.1 y.2.2)} := P1194.measurableLocal_cellEvent ⊤
  have e : {y : Window × ℝ × PlaneField | Bornology.IsBounded (points y.1) → P1194.CellEvent y.1 y.2.1 (restrictField y.1 y.2.2)} =
      {y | Bornology.IsBounded (points y.1)}ᶜ ∪ {y | y.1 ≤ ⊤ ∧ P1194.CellEvent y.1 y.2.1 (restrictField y.1 y.2.2)} := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, le_top, true_and, imp_iff_not_or]
  rw [e]; exact h1.compl.union h2

/-- **Almost every auxiliary field is traced.** -/
theorem traced_ae (hb : U6_1b) (hh : U6_1h) : ∀ᵐ J ∂auxiliaryLaw, Traced J := by
  have h1 := P201.U6_1a_new
  let OK : AuxiliaryField → S10.Wall → Prop := fun J W => ∀ s, Bornology.IsBounded (points (P211.sideNode J W s).domain) →
    P1194.CellEvent (P211.sideNode J W s).domain ((P211.sideNode J W s).mean * heightGap) (P211.sideNode J W s).field
  have hd : ∀ (J : AuxiliaryField) W s, (P211.sideNode J W s).mean * heightGap = W.datum s := fun J W s => by
    show baseMean W s * heightGap = _
    unfold baseMean; exact div_mul_cancel₀ _ P202.heightGap_pos'.ne'
  have : Countable Side := Finite.to_countable
  have h3 : ∀ᵐ x ∂P202.cam false, OK x.1.1 x.2 := by
    have h2 : ∀ᵐ x ∂P202.cam false, ∀ s, pole ∉ x.2.loop.trace →
        P223.SideAt (fun V c T => Bornology.IsBounded (points V) → P1194.CellEvent V c T) s x.2 (liftAtWall x.1.1 x.2) :=
      ae_all_iff.2 fun s => P223.ae_sides (𝒱 := fun V => Bornology.IsBounded (points V) → S43.BoundedDisk V) hb false s
        (fun W hW hp h => bounded_disk hW hp h) measurable_test (fun V hV c => by
          by_cases h : Bornology.IsBounded (points V)
          · exact (P1194.ae_cellEvent (hV h) c).mono fun T hT _ => hT
          · exact ae_of_all _ fun T h' => absurd h' h)
    filter_upwards [h2, P209.ae_no_pole h1 hb false] with x hx hp s
    rw [hd]
    exact hx s hp
  have h1' : ∀ᵐ x ∂preliminaryLaw false, ∀ W, Occurs (walls false x.1) W → OK x.1 W := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => OK x.1.1 x.2).1 h3, (hh false).1.2.1] with x hx hs W hW s
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    rw [← (P211.sideNode_same (J := x.1) hVW s).1]
    exact hx V hV s
  have hK : IsMarkovKernel (wallKernel false) := (hb false).2.2.1
  rw [← (hb false).2.1.2] at h1'
  filter_upwards [Measure.ae_ae_of_ae_compProd h1'] with J hJ W hW s hB
  obtain ⟨S, hS⟩ := hJ.exists
  have := hS W hW s hB
  rwa [hd] at this

/-! ### The similarity -/

variable {z a : ℂ}

theorem back_ext (z : ℂ) (ha : a ≠ 0) {f : SphereMap} {V : Region} (hf : Extended f disc V) :
    Extended ((P1917.aff z a ha).symm ∘ f) disc ((P1917.aff z a ha).symm '' V) := by
  refine Lib.N23_1.extended_postcompose hf fun w _ => ?_
  have h : (value ∘ (P1917.aff z a ha).symm ∘ pt) = (afH z ha).symm := by
    funext w; exact congrArg value (P1897.symm_pt z ha w)
  show DifferentiableAt ℂ (value ∘ (P1917.aff z a ha).symm ∘ pt) w
  rw [h]; exact P1897.symm_diff z ha w

theorem af_deriv (z a w : ℂ) : HasDerivAt (af z a) a w := by
  have h0 := ((hasDerivAt_id w).const_mul a).const_add z
  rw [mul_one] at h0; exact h0

theorem back_mem (z : ℂ) (ha : a ≠ 0) {V : Region} {w : ℂ} : pt w ∈ (P1917.aff z a ha).symm '' V ↔ pt (af z a w) ∈ V := by
  rw [Homeomorph.image_symm, mem_preimage, P1917.aff_pt]; rfl

/-- Coordinates of the moved chart. -/
theorem back_coord (z : ℂ) (ha : a ≠ 0) {f : SphereMap} {V : Region} (hf : Extended f disc V) {w : ℂ} (hw : pt (af z a w) ∈ V) :
    coord ((P1917.aff z a ha).symm ∘ f) w = coord f (af z a w) ∧ deriv (coord ((P1917.aff z a ha).symm ∘ f)) w = deriv (coord f) (af z a w) * a := by
  have hF := back_ext z ha hf
  have key : ∀ y : ℂ, pt (af z a y) ∈ V → coord ((P1917.aff z a ha).symm ∘ f) y = coord f (af z a y) := fun y hy => by
    obtain ⟨h1, h2⟩ := coord_spec hf hy
    refine coord_eq hF h1 ?_
    rw [Function.comp_apply, h2, Homeomorph.symm_apply_eq, P1917.aff_pt]; rfl
  refine ⟨key w hw, ?_⟩
  have ho : IsOpen (af z a ⁻¹' flat V) := (flat_open hf.1.2.1.1).preimage (P1897.af_cont z a)
  have hev : coord ((P1917.aff z a ha).symm ∘ f) =ᶠ[𝓝 w] coord f ∘ af z a := by
    filter_upwards [ho.mem_nhds hw] with y hy using key y hy
  rw [hev.deriv_eq]
  exact (((coord_diff hf).differentiableAt ((flat_open hf.1.2.1.1).mem_nhds hw)).hasDerivAt.comp w (af_deriv z a w)).deriv

/-- **Traces move with the similarity.** -/
theorem trace_back (z : ℂ) (ha : a ≠ 0) {f : SphereMap} {V : Region} (hf : Extended f disc V) {h : PlaneField} {c : ℝ} (hc : AngularTrace h f c) :
    AngularTrace (S03F1.comp ⊤ (af z a) h) ((P1917.aff z a ha).symm ∘ f) c := by
  have hF := back_ext z ha hf
  intro θ ψ hψ
  refine (hc θ ψ hψ).congr' ?_
  filter_upwards [P1085.transportedSleeve_formula hf θ hψ, P1085.transportedSleeve_formula hF θ hψ] with n h1 h2
  refine (S06P3.comp_eval (af_conf z ha) (φ := transportedSleeve ⊤ ((P1917.aff z a ha).symm ∘ f) θ n ψ) ⟨fun y hy => ?_, fun w _ => ?_⟩ h).symm
  · exact absurd ⟨(afH z ha).symm y, trivial, (afH z ha).apply_symm_apply y⟩ hy
  · rw [h1, h2]
    dsimp only
    rw [image_disc hf, image_disc hF, (af_deriv z a w).deriv]
    by_cases hw : pt (af z a w) ∈ V
    · obtain ⟨e1, e2⟩ := back_coord z ha hf hw
      rw [ite_eq_left hw, ite_eq_left ((back_mem z ha).2 hw), e1, e2, norm_mul]; ring
    · rw [ite_eq_right hw, ite_eq_right fun h => hw ((back_mem z ha).1 h), zero_mul]

/-- One side of a wall off the pole is bounded. -/
theorem some_side {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) : ∃ s, S43.BoundedDisk (sideWindow W s) ∧ pole ∉ W.side s := by
  by_cases h : pole ∈ W.side .left
  · have h2 := P209.sides hW .left
    have h' : pole ∉ W.side .right := fun h3 => (disjoint_left.1 h2.disj h) h3
    exact ⟨_, P1206.side_disk hW h' hp, h'⟩
  · exact ⟨_, P1206.side_disk hW h hp, h⟩

/-- **No period**: the canonical lifts of two walls which correspond are the same field, moved. -/
theorem no_period (ha : a ≠ 0) {J K : AuxiliaryField} (hK : K = P1915.pull z a J) {W X : S10.Wall} (hW : W.Valid) (hX : X.Valid) (oX : Occurs (walls false K) X)
    (M : P1897.Mate (P1917.aff z a ha) W X) (hd : ∀ s, X.datum s = W.datum s) (pX : pole ∉ X.loop.trace)
    (l : LiftAtWall J W (liftAtWall J W)) (l' : LiftAtWall K X (liftAtWall K X)) (t : Traced K) :
    liftAtWall K X = mvP z a 0 (liftAtWall J W) := by
  obtain ⟨k, hk⟩ := P1897.lift_mate (z := z) ha (J := J) (K := K) (j := 0) (by rw [hK, Int.cast_zero, zero_mul, P1897.shift_nil]) l.1 l'.1
  obtain ⟨s, b, ps⟩ := some_side hX pX
  have hs : (P1917.aff z a ha).symm '' W.side s = X.side s := by rw [← P1897.mate_side M s, image_image]; simp
  have f1 := (sideChart_spec hW s).1
  have f2 := back_ext z ha f1
  rw [hs] at f2
  have t1 : AngularTrace (liftAtWall K X) ((P1917.aff z a ha).symm ∘ sideChart W s) (X.datum s) :=
    P1206.cell_trace b (t X oX s b.2) (by rw [P1206.sphere_side ps]; exact f2)
  have t2 := trace_shift f2 (trace_back z ha f1 (l.2 s)) (k * heightGap)
  rw [hk] at t1
  have e := trace_unique t1 (show AngularTrace (mvP z a k (liftAtWall J W)) _ _ from t2)
  rw [hd s] at e
  have : (k : ℝ) = 0 := by
    have hg := P202.heightGap_pos'
    have h0 : (k : ℝ) * heightGap = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_right hg.ne'
  rw [hk, this]

end CriticalFK.P2055
#print axioms CriticalFK.P2055.traced_ae
#print axioms CriticalFK.P2055.no_period
