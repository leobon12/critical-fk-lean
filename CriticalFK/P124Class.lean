import CriticalFK.P124Wit
import CriticalFK.P124Base
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N22_1PlaneSplit
import MoT.S03S2B
import MoT.S03F2D
import MoT.Anc3Def
import LQGMetric.Prob.PolishContinuousMap

/-! P124, part 5. For every law in the class `LocGFF` almost every field is good. The fields
`(h₀ + f)|_V` with `h₀` in a full Borel set and `f` continuous form an analytic set; it is invariant
under continuous additions, so the dependence between the free field and the addition is harmless. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric IGBlueprint
open LQGMetric.DFGPS LQGMetric.DFGPS.T12
open InteractingSLE.GFF (restrictDist)
open scoped ENNReal
namespace CriticalFK.P124

variable {G : LocalFun} {D : DistC → ContMetric} {U V W : Window}

/-- What `exists_universal` gives. -/
def Universal (D : DistC → ContMetric) (G : LocalFun) : Prop :=
  (∀ U, Measurable (G U)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
      IsNormalizedWPGFF h P → ∀ᵐ ω ∂P, ∀ f : C(ℂ, ℝ),
        (D (addFun (h ω) f)).IsLength ∧ ∀ (U : Window) (z w : ℂ),
          G U (restrictTo U (addFun (h ω) f)) z w = (D (addFun (h ω) f)).internal U z w

/-- The fields for which the functional is right after every continuous addition. -/
def Full (D : DistC → ContMetric) (G : LocalFun) : Set DistC :=
  {h | ∀ f : C(ℂ, ℝ), (D (addFun h f)).IsLength ∧ ∀ (U : Window) (z w : ℂ),
    G U (restrictTo U (addFun h f)) z w = (D (addFun h f)).internal U z w}

def img (S : Set DistC) (V : Window) : Set (Fld V) :=
  {T | ∃ h ∈ S, ∃ f : C(ℂ, ℝ), T = restrictField V (addFun h f)}

/-- One Borel set of full measure for all normalized fields. -/
theorem exists_core (H : Universal D G) : ∃ S : Set DistC, MeasurableSet S ∧ S ⊆ Full D G ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC},
      IsNormalizedWPGFF h P → ∀ᵐ ω ∂P, h ω ∈ S := by
  obtain ⟨Ω₀, _, P₀, _, h₀, hh₀⟩ := GFFExist.exists_normalizedWPGFF
  have : IsProbabilityMeasure (P₀.map h₀) :=
    ⟨by rw [Measure.map_apply hh₀.1.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hid : IsNormalizedWPGFF id (P₀.map h₀) :=
    isNormalizedWPGFF_of_map_eq measurable_id hh₀ Measure.map_id
  have h1 : ∀ᵐ h ∂P₀.map h₀, h ∈ Full D G := H.2 (P₀.map h₀) id hid
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  refine ⟨Nᶜ, hNm.compl, fun h hh => by by_contra hc; exact hh (hN hc), fun {Ω _ P _ h} hh => ?_⟩
  have e : P.map h = P₀.map h₀ := (GM.normGFFLaw_eq hh).symm.trans (GM.normGFFLaw_eq hh₀)
  refine ae_of_ae_map hh.1.measurable.aemeasurable ?_
  rw [e]
  exact compl_mem_ae_iff.2 h0

/-- The image of a Borel set is measurable for every finite measure (Lusin). -/
theorem ae_map_image {X E Ω : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {g : X → E} (hg : Measurable g)
    {A : Set X} (hA : MeasurableSet A) {f : Ω → E} (hf : AEMeasurable f P) (h : ∀ᵐ ω ∂P, f ω ∈ g '' A) :
    ∀ᵐ T ∂P.map f, T ∈ g '' A := by
  let _ := upgradeStandardBorel E
  have ha : AnalyticSet (g '' A) := hA.analyticSet_image hg
  have hn : NullMeasurableSet (g '' A) (P.map f) := Lib.N36_3.nullMeasurableSet_of_analytic _ ha
  rw [ae_iff]
  show P.map f (g '' A)ᶜ = 0
  rw [Measure.map_apply₀ hf hn.compl]
  exact ae_iff.1 h

/-- **An almost sure event of this kind passes to the image law.** -/
theorem ae_map_img {S : Set DistC} (hS : MeasurableSet S) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → Fld V} (hf : AEMeasurable f P) (h : ∀ᵐ ω ∂P, f ω ∈ img S V) :
    ∀ᵐ T ∂P.map f, T ∈ img S V := by
  have : PolishSpace C(ℂ, ℝ) := polishSpace_continuousMap _ _
  have hm : Measurable fun p : DistC × C(ℂ, ℝ) => restrictField V (addFun p.1 p.2) :=
    (Lib.N2_3R.measurable_restrictField le_top).comp measurable_addFun
  have he : img S V = (fun p : DistC × C(ℂ, ℝ) => restrictField V (addFun p.1 p.2)) '' (S ×ˢ univ) := by
    ext T
    constructor
    · rintro ⟨h, hh, f, rfl⟩; exact ⟨(h, f), ⟨hh, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨h, f⟩, ⟨hh, -⟩, rfl⟩; exact ⟨h, hh, f, rfl⟩
  rw [he] at h ⊢
  exact ae_map_image hm (hS.prod MeasurableSet.univ) hf h

theorem rest_ofCont (V : Window) (f : C(ℂ, ℝ)) : restrictField V (ofCont f) = regular V f := by
  refine MoT.S03F2.eq_regular fun φ => ?_
  have h : LocallyIntegrableOn (⇑f) ((⊤ : Window) : Set ℂ) volume := f.continuous.locallyIntegrable.locallyIntegrableOn _
  rw [Lib.N2_3R.restrictField_apply le_top, ofCont, Distribution.ofFun_apply h]
  simp only [smul_eq_mul, mul_comm, MoT.S03F1.asTest_apply le_top]

/-- A continuous function near the closure of `V` is on `V` the restriction of one of the plane. -/
theorem exists_ext {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) (hVW : closure (points V) ⊆ points W) :
    ∃ f : C(ℂ, ℝ), regular V g = regular V f := by
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq (isClosed_closure (s := points V))
    (⟨(closure (points V)).domRestrict g, continuousOn_iff_continuous_domRestrict.1 (hg.mono hVW)⟩ : C(closure (points V), ℝ))
  refine ⟨f, MoT.S03S2.reg_congr fun z hz => ?_⟩
  exact (congrArg (fun k : C(closure (points V), ℝ) => k ⟨z, subset_closure hz⟩) hf).symm

theorem img_add {S : Set DistC} {T : Fld V} (hT : T ∈ img S V) (f : C(ℂ, ℝ)) : T + regular V f ∈ img S V := by
  obtain ⟨h, hh, g, rfl⟩ := hT
  refine ⟨h, hh, g + f, ?_⟩
  rw [← rest_ofCont, ← MoT.S03S2.rest_add le_top, ← addFun_addFun']
  rfl

/-- **The free field of a bounded window**, inside. -/
theorem zero_img {S : Set DistC} (hSm : MeasurableSet S)
    (hS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC},
      IsNormalizedWPGFF h P → ∀ᵐ ω ∂P, h ω ∈ S) (hW : Bornology.IsBounded (points W))
    (hVW : closure (points V) ⊆ points W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld W}
    (hZ : GFF P Z fun _ => 0) : ∀ᵐ ω ∂P, restrictField V (Z ω) ∈ img S V := by
  have hle : V ≤ W := fun z hz => hVW (subset_closure hz)
  obtain ⟨hP, hZ0⟩ := MoT.S03S2.gff_iff_zb.1 hZ
  obtain ⟨Ω', _, P', _, h, Z', K, hh, hZm, -, hZ', -, hK, hs⟩ := Lib.N25_2.exists_plane_split hW
  obtain ⟨h₀, g, hh₀, -, hd⟩ := isGFFPlusCont_decomp (isGFFPlusCont_of_wp' hh)
  have mR := Lib.N2_3R.measurable_restrictField hle
  have h1 : ∀ᵐ ω ∂P', restrictField V (Z' ω) ∈ img S V := by
    filter_upwards [hS hh₀, hK] with ω h0 ⟨u, hu, hr⟩
    have hc : ContinuousOn u (points W) := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
    have eK : K ω = regular W u := MoT.S03F2.eq_regular fun φ => hr φ φ.tsupport_subset
    obtain ⟨f, hf⟩ := exists_ext hc hVW
    have h2 := congrArg (restrictField V) (hs ω)
    rw [MoT.S03S2.rest_add hle, eK, MoT.S03S2.rest_reg hle (MoT.S03S2.loc_cont hc), hf] at h2
    have h3 : restrictField V (restrictDist W (h ω)) = restrictField V (h ω) := by
      rw [← IGBlueprint.Lib.N25_2.restrictField_eq le_top, MoT.S03S2.rest_rest hle le_top]
    rw [h3, hd ω] at h2
    have h4 : restrictField V (Z' ω) = restrictField V (addFun (h₀ ω) (g ω)) + regular V (-f : C(ℂ, ℝ)) := by
      have h5 : regular V f + regular V (-f : C(ℂ, ℝ)) = 0 := by
        rw [← MoT.S03S2.reg_add (f.continuous.locallyIntegrable.locallyIntegrableOn _)
          ((-f).continuous.locallyIntegrable.locallyIntegrableOn _), ← Lib.N25_2.regular_zero V]
        exact MoT.S03S2.reg_congr fun z _ => by simp
      rw [h2, add_assoc, h5, add_zero]
    rw [h4]
    exact img_add ⟨_, h0, _, rfl⟩ _
  have e : P.map (fun ω => restrictField V (Z ω)) = P'.map fun ω => restrictField V (Z' ω) := by
    have := congrArg (Measure.map (restrictField V)) (hZ0.map_eq hZ')
    rwa [Measure.map_map mR hZ0.measurable, Measure.map_map mR hZm] at this
  refine ae_of_ae_map (mR.comp hZ0.measurable).aemeasurable (f := fun ω => restrictField V (Z ω)) ?_
  rw [e]
  exact ae_map_img hSm (mR.comp hZm).aemeasurable h1

theorem dom_img {S : Set DistC} (hSm : MeasurableSet S)
    (hS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC},
      IsNormalizedWPGFF h P → ∀ᵐ ω ∂P, h ω ∈ S) (hW : Bornology.IsBounded (points W))
    (hVW : closure (points V) ⊆ points W) {μ : Measure (Fld W)} (hμ : MoT.Anc.DomGFF W μ) :
    ∀ᵐ k ∂μ, restrictField V k ∈ img S V := by
  have hle : V ≤ W := fun z hz => hVW (subset_closure hz)
  obtain ⟨Ω, _, P, Z, u, hZ, hu, hY, hac⟩ := hμ
  have hP := hZ.1
  have mR := Lib.N2_3R.measurable_restrictField hle
  refine hac.ae_le (ae_of_ae_map mR.aemeasurable ?_)
  rw [AEMeasurable.map_map_of_aemeasurable mR.aemeasurable hY]
  refine ae_map_img hSm (mR.comp_aemeasurable hY) ?_
  filter_upwards [zero_img hSm hS hW hVW hZ] with ω h1
  obtain ⟨f, hf⟩ := exists_ext (hu ω) hVW
  show restrictField V (Z ω + regular W (u ω)) ∈ _
  rw [MoT.S03S2.rest_add hle, MoT.S03S2.rest_reg hle (MoT.S03S2.loc_cont (hu ω)), hf]
  exact img_add h1 f

/-- A field which is on a ball the restriction of a full field has a witness there. -/
def Wit.ofImg {k : Fld U} {c : ℂ} {ρ : ℝ} (h : DistC) (hh : h ∈ Full D G) (f : C(ℂ, ℝ))
    (hs : Metric.ball c ρ ⊆ points U)
    (hk : restrictField (MoT.Anc.ballW c ρ) k = restrictField (MoT.Anc.ballW c ρ) (addFun h f)) : Wit G k where
  c := c
  ρ := ρ
  M := D (addFun h f)
  sub := hs
  len := (hh f).1
  read W hW x y := by
    have h1 : W ≤ MoT.Anc.ballW c ρ := hW
    rw [← MoT.S03S2.rest_rest h1 hs, hk, MoT.S03S2.rest_rest h1 le_top, MoT.S03F2.restrictField_eq_restrictTo]
    exact (hh f).2 W x y

/-- **Almost every field of the class is good.** -/
theorem ae_good (H : Universal D G) {μ : Measure (Fld U)} (hμ : MoT.Anc.LocGFF U μ) : ∀ᵐ k ∂μ, Good G k := by
  obtain ⟨S, hSm, hSF, hS⟩ := exists_core H
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hle : ∀ i, MoT.Anc.ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i (n : ℕ), ∀ᵐ k ∂μ, restrictField (MoT.Anc.ballW (z i) (r i - 1 / (n + 1))) k ∈
      img S (MoT.Anc.ballW (z i) (r i - 1 / (n + 1))) := by
    intro i n
    have hlt : r i - 1 / ((n : ℝ) + 1) < r i := sub_lt_self _ (by positivity)
    have hcl : closure (points (MoT.Anc.ballW (z i) (r i - 1 / ((n : ℝ) + 1)))) ⊆ points (MoT.Anc.ballW (z i) (r i)) :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hlt)
    have h2 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hle i)).aemeasurable
      (dom_img hSm hS (show Bornology.IsBounded (points (MoT.Anc.ballW (z i) (r i))) from Metric.isBounded_ball) hcl (hd i))
    filter_upwards [h2] with k hk
    rwa [MoT.S03S2.rest_rest (fun x hx => hcl (subset_closure hx)) (hle i)] at hk
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)] with k hk x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (Metric.mem_ball.1 hi))
  obtain ⟨h, hh, f, he⟩ := hk i n
  refine ⟨Wit.ofImg h (hSF hh) f ((Metric.ball_subset_ball (sub_le_self _ (by positivity))).trans (hle i)) he, ?_⟩
  show x ∈ Metric.ball (z i) (r i - 1 / ((n : ℝ) + 1))
  rw [Metric.mem_ball]; linarith

/-- The same for whole-plane fields: every ball of `U` is good, with the metric of the plane. -/
theorem ae_plane (H : Universal D G) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsGFFPlusCont h P) : ∀ᵐ ω ∂P, (D (h ω)).IsLength ∧ ∀ (U : Window) (z w : ℂ),
      G U (restrictTo U (h ω)) z w = (D (h ω)).internal U z w := by
  obtain ⟨h₀, g, hh₀, -, hd⟩ := isGFFPlusCont_decomp hh
  filter_upwards [H.2 P h₀ hh₀] with ω h1
  rw [hd ω]
  exact h1 (g ω)

end CriticalFK.P124
