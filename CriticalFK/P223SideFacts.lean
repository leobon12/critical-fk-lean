import CriticalFK.P223InvSweep
import CriticalFK.P223Sides
import CriticalFK.P211Walls
import CriticalFK.P209Pole
import CriticalFK.P220SideLaw
import CriticalFK.P220Nest

/-! P223: for almost every field, on all sides of all walls: the drawn half-layers stay in the full layer, and no live
node has a child which contains a neighbourhood of a rim point of the node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 P214

/-- The two facts, for a field with an integer mean. -/
def GoodW (V : Window) (d : ℝ) (T : Fld V) : Prop :=
  ∀ z : ℤ, d = z * heightGap → Inn V z T ∧ ∀ n, T ∉ ev bad z n V z

def NiceW (V : Window) : Prop :=
  IsDirichletDomain V ∧ ∀ c : ℝ, ∀ᵐ T ∂gffLaw V (fun _ => c * heightGap), Inn V c T

theorem good_ae (h1 : U6_1a) (V : Window) (hV : NiceW V) (d : ℝ) : ∀ᵐ T ∂gffLaw V (fun _ => d), GoodW V d T := by
  refine ae_all_iff.2 fun z => ?_
  by_cases h : d = z * heightGap
  · subst h
    have h2 : ∀ n, ∀ᵐ T ∂gffLaw V (fun _ => (z : ℝ) * heightGap), T ∉ ev bad z n V z := fun n =>
      ev_null h1 measurable_bad (fun E hE m => bad_null h1 E hE m) z n V hV.1 z
    filter_upwards [hV.2 z, ae_all_iff.2 h2] with T a b _ using ⟨a, b⟩
  · exact ae_of_all _ fun T h' => absurd h' h

theorem measurable_good (h1 : U6_1a) (U : Window) :
    MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U ∧ GoodW y.1 y.2.1 (restrictField y.1 y.2.2)} := by
  have hs := famMeas_of h1
  have mle : MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U} := measurable_fst (Lib.N25_1.measurableSet_le_window U)
  let V : Window × ℝ × Fld U → Window := fun y => if y.1 ≤ U then y.1 else ⊥
  have mV : Measurable V := Measurable.ite mle measurable_fst measurable_const
  have hVU : ∀ y, V y ≤ U := fun y => by
    by_cases h : y.1 ≤ U
    · show (if _ then _ else _) ≤ U; rw [ite_eq_left h]; exact h
    · show (if _ then _ else _) ≤ U; rw [ite_eq_right h]; exact bot_le
  have mT : Measurable fun y : Window × ℝ × Fld U => y.2.2 := measurable_snd.comp measurable_snd
  have me : ∀ (Z : Set (Window × Layer)), MeasurableSet Z → ∀ (z : ℤ) (n : ℕ),
      MeasurableSet {y : Window × ℝ × Fld U | restrictField (V y) y.2.2 ∈ ev Z z n (V y) z} := fun Z hZ z n =>
    measurable_ev (Ω := Window × ℝ × Fld U) (U := U) hs hZ z (V := V) (d := fun _ => (z : ℝ)) (h := fun y => y.2.2)
      mV measurable_const mT hVU n
  have mf : ∀ (z : ℤ) (k : ℕ), MeasurableSet {y : Window × ℝ × Fld U |
      ((fullLayer (V y) z (restrictField (V y) y.2.2)).trace ∩ (P201.bl k : Set ℂ)).Nonempty} := fun z k => by
    have h2 := (hs U).comp (mV.prodMk ((measurable_const (a := (z : ℝ) * heightGap)).prodMk
      ((measurable_const (a := 2 * heightGap)).prodMk ((measurable_const (a := 2 * heightGap)).prodMk mT))))
    have h3 := h2 (P202.measurable_layer_hit (P201.bl k).isOpen)
    convert h3 using 1
    ext y
    show _ ↔ ((if V y ≤ U then _ else emptyLayer : Layer).trace ∩ _).Nonempty
    rw [ite_eq_left (hVU y)]; rfl
  have e : {y : Window × ℝ × Fld U | y.1 ≤ U ∧ GoodW y.1 y.2.1 (restrictField y.1 y.2.2)} =
      {y | y.1 ≤ U} ∩ ⋂ z : ℤ, ({y | y.2.1 = z * heightGap}ᶜ ∪
        ((⋂ n : ℕ, ⋂ k : ℕ, ({y | restrictField (V y) y.2.2 ∈ ev (hitZ (P201.bl k)) z n (V y) z}ᶜ ∪
          {y | ((fullLayer (V y) z (restrictField (V y) y.2.2)).trace ∩ (P201.bl k : Set ℂ)).Nonempty})) ∩
        ⋂ n : ℕ, {y | restrictField (V y) y.2.2 ∈ ev bad z n (V y) z}ᶜ)) := by
    ext y
    by_cases h : y.1 ≤ U
    · have hV : V y = y.1 := ite_eq_left h
      simp only [mem_ofPred_eq, mem_inter_iff, h, true_and, mem_iInter, mem_union, mem_compl_iff, GoodW, Inn,
        ← imp_iff_not_or]
      rw [hV]
    · simp [h]
  rw [e]
  refine mle.inter (MeasurableSet.iInter fun z => MeasurableSet.union ?_ (MeasurableSet.inter ?_ ?_))
  · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).compl
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      (me _ (measurable_hitZ (P201.bl k).isOpen) z n).compl.union (mf z k)
  · exact MeasurableSet.iInter fun n => (me _ measurable_bad z n).compl

/-- Every side of a valid wall off the pole is a window of the class. -/
theorem side_nice (h1 : U6_1a) (s : Side) (W : Wall) (hW : W.Valid) (hp : pole ∉ W.loop.trace) :
    NiceW (sideWindow W s) := by
  refine ⟨P220.sideWindow_dirichlet hW hp s, fun c => ?_⟩
  by_cases hs : pole ∈ W.side s
  · have h2 := P220.opp_sides hW s
    obtain ⟨x, hx⟩ := h2.symm.connA.nonempty
    obtain ⟨w, hw⟩ : ∃ w : ℂ, pt w ∈ W.side (P220.opp s) := by
      induction x using OnePoint.rec with
      | infty => exact absurd hs fun h => h2.disj.le_bot ⟨h, hx⟩
      | coe w => exact ⟨w, hx⟩
    have hw2 : pt w ∉ closure (W.side s) := fun h =>
      (h2.disj.closure_left (P209.side_open hW _)).le_bot ⟨h, hw⟩
    obtain ⟨F, hF, h0, e⟩ := side_image hW hs hw2
    rw [e]; exact inn_image h1 hF h0 c
  · exact inn_jordan h1 (P220.disk_jordan hW hp hs) c

def NodeOK (N : HalfNode) : Prop := GoodW N.domain (N.mean * heightGap) N.field

theorem ae_nodeOK (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → pole ∉ W.loop.trace ∧ ∀ s, NodeOK (P211.sideNode J W s) := by
  have : Countable Side := Finite.to_countable
  have h0 : ∀ᵐ x ∂P202.cam p, pole ∉ x.2.loop.trace ∧ ∀ s, NodeOK (P211.sideNode x.1.1 x.2 s) := by
    have h2 : ∀ᵐ x ∂P202.cam p, ∀ s, pole ∉ x.2.loop.trace →
        SideAt GoodW s x.2 (liftAtWall x.1.1 x.2) := ae_all_iff.2 fun s =>
      ae_sides (G := GoodW) (𝒱 := NiceW) hb p s (fun W hW hp => side_nice h1 s W hW hp) (by
        have h := measurable_good h1 ⊤
        convert h using 1
        ext y; exact ⟨fun h => ⟨le_top, h⟩, fun h => h.2⟩)
        (good_ae h1)
    filter_upwards [h2, P209.ae_no_pole h1 hb p] with x hx hp
    refine ⟨hp, fun s => ?_⟩
    show GoodW _ (baseMean x.2 s * heightGap) _
    unfold baseMean
    rw [div_mul_cancel₀ _ P202.heightGap_pos'.ne']
    exact hx s hp
  have h1' : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W →
      pole ∉ W.loop.trace ∧ ∀ s, NodeOK (P211.sideNode x.1 W s) := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => pole ∉ x.2.loop.trace ∧
      ∀ s, NodeOK (P211.sideNode x.1.1 x.2 s)).1 h0, (hh p).1.2.1] with x hx hs W hW
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    refine ⟨by rw [← hVW.1]; exact (hx V hV).1, fun s => ?_⟩
    rw [← (P211.sideNode_same (J := x.1) hVW s).1]
    exact (hx V hV).2 s
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at h1'
  filter_upwards [Measure.ae_ae_of_ae_compProd h1'] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

end CriticalFK.P223
