import CriticalFK.P221Pole
import CriticalFK.P221DirichletReaders
import CriticalFK.P221PlaneFrame
import CriticalFK.P221BoundedNice

/-! Transfer of the closed Gaussian regularity results to canonical wall
callers. The preliminary coupling and its canonical determination are the
only wall-law inputs; the obsolete S10.U6_1a is not used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem wall_rawProperty_new (hb : U6_1b) (hh : U6_1h)
    {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q) (h0 : ScalarPropertyAE Q)
    (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s : Side,
      rawProperty Q (P211.sideNode J W s) := by
  let G : (V : Window) → ℝ → Fld V → Prop := fun V d T =>
    rawProperty Q (rootNode V (d / heightGap) T)
  have hm : MeasurableSet {y : Window × ℝ × PlaneField |
      G y.1 y.2.1 (restrictField y.1 y.2.2)} := by
    apply meas_rawProperty hQ P201.U6_1a_new.1 (measurable_snd.comp measurable_snd)
    exact ⟨measurable_fst, (measurable_fst.comp measurable_snd).div_const _,
      measurable_const, measurable_const, fun _ => le_top, fun _ => rfl⟩
  have hG : ∀ V, IsDirichletDomain V → ∀ d,
      ∀ᵐ T ∂gffLaw V (fun _ => d), G V d T := by
    intro V hV d
    simpa only [div_mul_cancel₀ _ heightGap_pos.ne'] using
      raw_property_ae P201.U6_1a_new.1 hQ h0 V hV (d / heightGap)
  let OK : AuxiliaryField → S10.Wall → Prop := fun J W =>
    ∀ s : Side, rawProperty Q (P211.sideNode J W s)
  have hcam : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), OK x.1.1 x.2 := by
    have : Countable Side := Finite.to_countable
    have hside := ae_all_iff.mpr fun s : Side =>
      P223.ae_sides (G := G) (𝒱 := IsDirichletDomain) hb p s
        (fun W hW hp => P220.sideWindow_dirichlet hW hp s) hm hG
    filter_upwards [hside, walls_avoid_pole_of hb p] with x hx hp s
    exact hx s hp
  have hpre : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → OK x.1 W := by
    filter_upwards [(P208.ae_wallCampbell_iff _
      (fun x : PalmSample => OK x.1.1 x.2)).mp hcam, (hh p).1.2.1]
      with x hx hs W hW s
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    rw [← (P211.sideNode_same (J := x.1) hVW s).1]
    exact hx V hV s
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at hpre
  filter_upwards [Measure.ae_ae_of_ae_compProd hpre] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

theorem caller_rawProperty_new (hb : U6_1b) (hh : U6_1h)
    {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q) (h0 : ScalarPropertyAE Q) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      rawProperty Q C.node := by
  filter_upwards [ae_all_iff.mpr fun p => wall_rawProperty_new hb hh hQ h0 p]
    with J hJ d root C hC
  obtain ⟨n, s, a, W, hW, _, _, rfl, _⟩ := hC
  obtain ⟨p, hp⟩ := (occurs_comparisonWalls_iff J W).mp ⟨n, hW⟩
  have hr : rawProperty Q (callerFrom d J root n s a).root := by
    rw [callerFrom_root d J root n s a W hW]
    exact hJ p W hp s
  exact rawProperty_restart hr a

theorem caller_raw_readers_new (hb : U6_1b) (hh : U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      RawDirichletReads C.node := by
  filter_upwards [caller_rawProperty_new hb hh scalar_dirichlet_meas scalar_dirichlet_ae,
    caller_rawProperty_new hb hh (scalar_frame_meas P201.U6_1a_new.1)
      (scalar_frame_ae P201.U6_1a_new.1),
    caller_rawProperty_new hb hh scalar_reads_meas scalar_reads_ae]
    with J hd hf hr d root C hC a ha
  exact ⟨hd d root C hC a ha, hf d root C hC a ha, hr d root C hC a ha⟩

theorem wall_raw_planeTwo_new (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s : Side,
      ∀ a : List ℕ,
        (points (sweepNode (P211.sideNode J W s).domain
          (P211.sideNode J W s).mean (P211.sideNode J W s).field a).domain).Nonempty →
        PlaneTwo (sweepNode (P211.sideNode J W s).domain
          (P211.sideNode J W s).mean (P211.sideNode J W s).field a) := by
  filter_upwards [wall_rawProperty_new hb hh scalar_planeTwo_meas scalar_planeTwo_ae p]
    with J hJ W hW s a ha
  exact ⟨(hJ W hW s a ha).A, (hJ W hW s a ha).F⟩

theorem wall_raw_nice_new (hb : U6_1b) (hh : U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) → RawNice (P211.sideNode J W s) := by
  refine ae_all_iff.mpr fun p => ?_
  exact P211.walls_all
    (fun Ω _ V h N hfield hV hN => meas_rawNice P201.U6_1a_new.1 hfield hV hN)
    (fun V hV c => Bounded.raw_nice_ae hV c) hb hh p

end CriticalFK.P221
