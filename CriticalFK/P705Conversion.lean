import CriticalFK.P705Coupling
import CriticalFK.P701Defs

/-! P705: `I01.OrdinaryKernelConversion` from the pieces (E), (W), (L), (B) of `P705Defs`, the companion surfaces, the
conversion for free surfaces and Proposition 8.7. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

instance readKernel_finite {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)]
    (T : CostUnits) (G : PassageProfiles → PassageProfiles) : IsFiniteKernel (readKernel y T G) := by
  unfold readKernel
  infer_instance

/-- The second clause of the conversion, for given companion surfaces ym and yi of the offsets m and i. -/
theorem moved_kernel_local (hE : BothColours) (hW : WallsLocal) (hB : MovedCompact)
    (hconv : P701.U8_2_conversion_repaired) (h87 : I01.P8_7_actual) (h6 : S10.U6_1b) (hC : S02.CLE4SphereLaw)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {ξ : ℝ} {m i : ℤ} [IsFiniteMeasure (ordinaryFieldLaw x)] {z a : ℂ} {K : Set ℂ} {c : ℂ} {R : ℝ} (ha : a ≠ 0)
    (hKc : IsCompact K) (hD : FreeDisk z a c R) (hKR : K ⊆ Metric.ball c R)
    {ym yi : RawSurfaceData Ω'} {r : ℕ → ℕ} (hr : StrictMono r) {w : MarkedTarget → ℝ≥0∞} (hw : Measurable w)
    (hym : IsSurface .free ym) (hyi : IsSurface .free yi)
    (hms : IsSharedInput (inputLaw ym)) (his : IsSharedInput (inputLaw yi)) (hT : (ordinaryUnits x ξ i r).Positive)
    (hlm : HasSurfaceLimits ym (ordinaryUnits x ξ m r)) (hli : HasSurfaceLimits yi (ordinaryUnits x ξ i r))
    (hsm : ym.primary.scale = x.perimeter m ∘ r) (hsi : yi.primary.scale = x.perimeter i ∘ r)
    (hidm : x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ m ω)) =
      (ym.primary.law.map (fun ω => (markedTarget (ym.sphere ω) (ym.height ω),
        surfacePassage .marks ym (ordinaryUnits x ξ m r) ω))).withDensity fun v => w v.1)
    (hidi : x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =
      (yi.primary.law.map (fun ω => (markedTarget (yi.sphere ω) (yi.height ω),
        surfacePassage .marks yi (ordinaryUnits x ξ i r) ω))).withDensity fun v => w v.1)
    {Q0 : Kernel (S15.LocalPair ⟨Metric.ball c R,Metric.isOpen_ball⟩) PassageProfiles}
    (hloc : ∀ᵐ ω ∂ordinaryFieldLaw x, Enclosed K ⟨Metric.ball c R,Metric.isOpen_ball⟩ (ordinaryFields x ω) →
      condDistrib (fun ω : OrdinaryFieldSample Ω => readTests K (ordinaryProfiles x ξ i ω.1)) (ordinaryFields x)
        (ordinaryFieldLaw x) (ordinaryFields x ω) = Q0 (S16.localFields _ (ordinaryFields x ω))) :
    ∀ᵐ ω ∂ordinaryFieldLaw x,
      Enclosed K ⟨Metric.ball c R,Metric.isOpen_ball⟩
        (zoomFields z a (((i:ℝ) - m) * Real.log 2) (ordinaryFields x ω)) →
      condDistrib (fun ω : OrdinaryFieldSample Ω => readMoved z a K (ENNReal.ofReal (S18.weight ξ (i - m)))
        (ordinaryProfiles x ξ m ω.1)) (ordinaryFields x) (ordinaryFieldLaw x) (ordinaryFields x ω) =
        Q0 (S16.localFields _ (zoomFields z a (((i:ℝ) - m) * Real.log 2) (ordinaryFields x ω))) := by
  set U : Window := ⟨Metric.ball c R,Metric.isOpen_ball⟩
  have hK := P513.FieldCompanionExtension_of hC h6
  have hlp : 0 < S18.weight ξ (i - m) := Real.rpow_pos_of_pos two_pos _
  have hres := ordinary_rescaled x ξ m i r
  have hlm' := limits_rescaled hlp hres hlm
  have hg := P589.gaugeTarget_measurable
  have := (P589.surfaceLaw_properties hK hg .free ym hym .marks).1
  have := (P589.surfaceLaw_properties hK hg .free yi hyi .marks).1
  obtain ⟨K', hK'c, hK'⟩ := hB z a K ha hKc
  have hki : ReadsKernel yi (ordinaryUnits x ξ i r) (readTests K)
      (fun s => restrictProfiles K (surfaceProfiles .marks yi (ordinaryUnits x ξ i r) s.1)) :=
    readsKernel_of hK h87 hyi his hT hli hKc measurable_id rfl rfl
  have hkm : ReadsKernel ym (ordinaryUnits x ξ m r) (readMoved z a K (ENNReal.ofReal (S18.weight ξ (i - m))))
      (fun s => movedProfiles z a K (surfaceProfiles .marks ym (ordinaryUnits x ξ i r) s.1)) :=
    readsKernel_of hK h87 hym hms hT hlm' hK'c (readCompact_measurable z a K K')
      (funext fun s => compact_reading fun l q => hK' Ω' ym _ .marks s.1 l q)
      (funext fun s => (moved_reading hlp hres ym z a K s.1).symm)
  obtain ⟨hti, -⟩ := transfer_offset hK hx hyi hli hw hidi (readTests_measurable K) hki.1
  obtain ⟨htm, hacm⟩ := transfer_offset hK hx hym hlm hw hidm (readMoved_measurable z a K _) hkm.1
  have haci := fields_ac hC h6 hE hx hyi
  have hF : Measurable (ordinaryFields x) := P519.fields_measurable x hx
  obtain ⟨E, hEm, hE'⟩ := hW.2.2 K U hKc
  obtain ⟨G, hG, hGw⟩ := hW.2.1 U
  have hZf := zoomFields_measurable hW z ha (((i:ℝ) - m) * Real.log 2)
  have hzaux {p : S10.AuxiliaryField → Prop} (hp : ∀ᵐ J ∂S10.auxiliaryLaw, p J) :
      ∀ᵐ f ∂(surfaceLaw .marks ym).map (surfaceFields ym), p (zoomFields z a (((i:ℝ) - m) * Real.log 2) f).2 := by
    rw [← (hW.1 z a ha).2] at hp
    exact auxiliary_ae hC h6 hym (ae_of_ae_map (hW.1 z a ha).1.aemeasurable hp)
  have hloc1 := local_on_surface hx (ki := readKernel yi (ordinaryUnits x ξ i r) (readTests K)) hEm hloc
    (hacm.ae_le (auxiliary_ae hC h6 hym hE')) hti
  have hscale : Tendsto (fun j => yi.primary.scale j / ym.primary.scale j) atTop (𝓝 ((2 : ℝ) ^ (m - i))) := by
    rw [hsm, hsi]
    exact perimeter_ratio x hx.1 m i hr
  obtain ⟨Qc, q1, q2, q3, q4⟩ := hconv Ω' Ω' ym yi _ ((2 : ℝ) ^ (m - i)) hym hyi hT hlm' hli (by positivity) hscale
    z a K c R ha hKc hKR hD
  rw [log_ratio] at q4
  have back := coupled_local hEm hGw q1 q2 q3 hZf (ki := readKernel yi (ordinaryUnits x ξ i r) (readTests K))
    (km := readKernel ym (ordinaryUnits x ξ m r) (readMoved z a K (ENNReal.ofReal (S18.weight ξ (i - m)))))
    q4 hki.2 hkm.2 (on_input hK hyi (haci.ae_le hloc1)) (on_input hK hyi (auxiliary_ae hC h6 hyi (hE'.and hG)))
    (on_input hK hym (hzaux (hE'.and hG)))
  have h9 : (fieldInputLaw .marks ym).map (inputFields .marks) = (surfaceLaw .marks ym).map (surfaceFields ym) :=
    AEMeasurable.map_map_of_aemeasurable inputFields_marks_measurable.aemeasurable (fieldInput_aemeasurable hK hym)
  rw [h9] at back
  filter_upwards [ae_of_ae_map hF.aemeasurable (hacm.ae_le back), ae_of_ae_map hF.aemeasurable (hacm.ae_le (hzaux hE')),
    ae_of_ae_map hF.aemeasurable htm] with ω h1 h2 h3 h4
  exact h3.trans (h1 ((h2 _).1 h4))

/-- Only the chart of the marks is used, so the repaired text of P701 is enough. -/
theorem OrdinaryKernelConversion_of_repaired (hE : BothColours) (hW : WallsLocal) (hL : CompactLocality)
    (hB : MovedCompact) (hcomp : I01.OrdinarySurfaceCompanion) (hconv : P701.U8_2_conversion_repaired)
    (h87 : I01.P8_7_actual) (h6 : S10.P6_1) (hC : S02.CLE4SphereLaw) : I01.OrdinaryKernelConversion := by
  intro Ω _ x ξ m i _ z a K c R ha hKc hD U μ F Z u Y X
  obtain ⟨Q0, _, hloc⟩ := hL Ω x ξ i K U hKc
  refine ⟨Q0.comap Prod.fst measurable_fst, inferInstance, ?_, ?_⟩
  · filter_upwards [hloc] with ω h wall side hw
    exact h ⟨wall,side,hw⟩
  by_cases hKR : K ⊆ Metric.ball c R
  swap
  · exact ae_of_all _ fun ω wall side hw => absurd (enclosed_subset ⟨wall,side,hw⟩) hKR
  let e : ℕ → ℤ := fun e => Nat.casesOn e m fun _ => i
  obtain ⟨Ω', _, y, r, w, hr, hy, hw, hid⟩ := hcomp (fun _ => Ω) (fun _ => x.val) ξ e fun _ => x.2.1
  have h := moved_kernel_local hE hW hB hconv h87 h6.1 hC x.2.1 (ξ := ξ) (m := m) (i := i) ha hKc hD hKR hr hw
    (hy 0).1 (hy 1).1 (hid 0).2.1 (hid 1).2.1 (hy 1).2.1 (hy 0).2.2.1 (hy 1).2.2.1 (hid 0).1 (hid 1).1 (hid 0).2.2 (hid 1).2.2 hloc
  filter_upwards [h] with ω h1 wall side hw
  exact h1 ⟨wall,side,hw⟩

theorem marks_conversion (h : I01.U8_2_conversion_actual) : P701.U8_2_conversion_repaired := h

theorem OrdinaryKernelConversion_of_pieces (hE : BothColours) (hW : WallsLocal) (hL : CompactLocality)
    (hB : MovedCompact) (hcomp : I01.OrdinarySurfaceCompanion) (hconv : I01.U8_2_conversion_actual)
    (h87 : I01.P8_7_actual) (h6 : S10.P6_1) (hC : S02.CLE4SphereLaw) : I01.OrdinaryKernelConversion :=
  OrdinaryKernelConversion_of_repaired hE hW hL hB hcomp (marks_conversion hconv) h87 h6 hC

end CriticalFK.P705
