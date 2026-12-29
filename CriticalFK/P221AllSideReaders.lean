import CriticalFK.P221RawTransfer
import CriticalFK.P221WallReaders
import CriticalFK.P223Sides
import CriticalFK.P220SideLaw

/-! Raw mean readers on every wall side, with exterior sides included.
The upstream family and Palm inputs remain explicit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem wall_rawProperty_of (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h)
    {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q) (h0 : ScalarPropertyAE Q)
    (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s : Side,
      rawProperty Q (P211.sideNode J W s) := by
  let G : (V : Window) → ℝ → Fld V → Prop := fun V d T =>
    rawProperty Q (rootNode V (d / heightGap) T)
  have hm : MeasurableSet {y : Window × ℝ × PlaneField |
      G y.1 y.2.1 (restrictField y.1 y.2.2)} := by
    apply meas_rawProperty hQ h1.1 (measurable_snd.comp measurable_snd)
    exact ⟨measurable_fst, (measurable_fst.comp measurable_snd).div_const _,
      measurable_const, measurable_const, fun _ => le_top, fun _ => rfl⟩
  have hG : ∀ V, IsDirichletDomain V → ∀ d,
      ∀ᵐ T ∂gffLaw V (fun _ => d), G V d T := by
    intro V hV d
    simpa only [div_mul_cancel₀ _ heightGap_pos.ne'] using
      raw_property_ae h1.1 hQ h0 V hV (d / heightGap)
  let OK : AuxiliaryField → S10.Wall → Prop := fun J W =>
    ∀ s : Side, rawProperty Q (P211.sideNode J W s)
  have hcam : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), OK x.1.1 x.2 := by
    have : Countable Side := Finite.to_countable
    have hside := ae_all_iff.mpr fun s : Side =>
      P223.ae_sides (G := G) (𝒱 := IsDirichletDomain) hb p s
        (fun W hW hp => P220.sideWindow_dirichlet hW hp s) hm hG
    filter_upwards [hside, P209.ae_no_pole h1 hb p] with x hx hp s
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

theorem caller_rawProperty_of (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h)
    {Q : ScalarProperty} (hQ : ScalarPropertyMeas Q) (h0 : ScalarPropertyAE Q) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      rawProperty Q C.node := by
  filter_upwards [ae_all_iff.mpr fun p => wall_rawProperty_of h1 hb hh hQ h0 p]
    with J hJ d root C hC
  obtain ⟨n, s, a, W, hW, _, _, rfl, _⟩ := hC
  obtain ⟨p, hp⟩ := (occurs_comparisonWalls_iff J W).mp ⟨n, hW⟩
  have hr : rawProperty Q (callerFrom d J root n s a).root := by
    rw [callerFrom_root d J root n s a W hW]
    exact hJ p W hp s
  exact rawProperty_restart hr a

theorem scalar_reads_meas :
    ScalarPropertyMeas (fun E m h => P211.Reads E (m * heightGap) h) := by
  intro U
  have hm : MeasurableSet {y : Window × ℝ × Fld U |
      ambientReads y.1 (y.2.1 * heightGap) y.2.2} :=
    (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).mul_const _).prodMk
      (measurable_snd.comp measurable_snd))) (measurableSet_ambientReads U)
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter hm using 1
  ext y
  exact and_congr_right fun hle => (ambientReads_iff hle _ _).symm

theorem scalar_reads_ae :
    ScalarPropertyAE (fun E m h => P211.Reads E (m * heightGap) h) :=
  fun E hE m => P211.ae_reads (P202.admissible_of_dirichlet hE) (m * heightGap)

/-- Simultaneous mean readers for all restarted callers and all of their
raw descendants. There is no bounded-side or live-node hypothesis. -/
theorem all_caller_raw_means_of (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      ∀ a : List ℕ,
        (points (sweepNode C.node.domain C.node.mean C.node.field a).domain).Nonempty →
          P211.Reads (sweepNode C.node.domain C.node.mean C.node.field a).domain
            ((sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap)
            (sweepNode C.node.domain C.node.mean C.node.field a).field :=
  caller_rawProperty_of h1 hb hh scalar_reads_meas scalar_reads_ae

end CriticalFK.P221
