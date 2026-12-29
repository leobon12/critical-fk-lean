import CriticalFK.P466CfgMk
import CriticalFK.P466ChartLoops
import CriticalFK.P466Move

/-!
# The conclusion on almost every fibre

Given the past the field in the remaining domain, in its chart, is a free field, and the rest of the path is its exploration.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10 P25
open S07 (SignedRecord signedStopPast geometricMarks)
open S05 (parentTrace)
open P110 (Mo Mi)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.WholeField InteractingSLE.Coupling InteractingSLE.Sec7
open IGBlueprint.Lib.N29_8Fin (Run runPath hcurve)
local notation "QH" => QuantumZipper.H

variable {c : ℝ} {x y : ℂ} {τ : SignedRecord → ℝ≥0}

/-- `Q13_chart` for one pair of marks. -/
theorem ae_chart (h5 : Q13_chart) (c : ℝ) {p q : ℂ} (hd : GoodMarks p q) : ∀ᵐ J ∂levelLaw c,
    {r : Set ℂ × ℝ | ∃ n, CellIndex dWin (loopLayer (chordField c p q J)) n ∧
      r = (localCoord (S05.parentChart (geometricMarks p q)) '' filling (chordField c p q J) n, (loopLayer (chordField c p q J)).label n + c)} =
      {r | ∃ n, CellIndex dWin (TW dWin c J) n ∧ r = (points (cell dWin (TW dWin c J) n), (TW dWin c J).label n)} := by
  have ec : c / S10.heightGap * S10.heightGap = c := div_mul_cancel₀ _ S10.heightGap_pos.ne'
  have h := h5 (c / S10.heightGap) (Measure.dirac (p, q)) ⟨inferInstance, by rw [ae_dirac_eq]; exact hd⟩
  rw [ec, Measure.dirac_prod] at h
  have h2 := ae_of_ae_map (by fun_prop) h
  filter_upwards [h2] with J hJ
  have := hJ.2
  unfold fullLayer at this
  rw [ec] at this
  exact this

theorem ae_compact (h1 : P201.TV) (c : ℝ) : ∀ᵐ J ∂levelLaw c, IsCompact (TW dWin c J).trace := by
  have hg := P201.gap_pos
  have h2 := P201.tv_rev round_isJordanWindow.2
    (h1.2 dWin round_isDirichletDomain c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1
  filter_upwards [h2.reg] with J hJ
  exact round_isJordanWindow.2.isCompact_closure.of_isClosed_subset (TW dWin c J).closed.isClosed hJ.2.1

/-- The two readings of the field of the rest. -/
theorem fl_rest (hd : GoodMarks x y) {g : S05.Geometry} (hg : P106.Gen g) (s : ℝ≥0) (k : HField) :
    fl (rmap x y g s) k = chordField c (restTip x y g s) (restEnd x y g s) (pullAdd dWin (restChart x y g s) (fun _ => 0) (back c x y k)) := by
  have hr := (rest_marks hd hg s).1
  have H := rest_cht hd hg s
  have hU := rest_sub hd hg s
  have m1 := mi_bij hd
  have m2 := mo_bij hr
  have m3 : MapsTo (restChart x y g s) (points dWin) (points dWin) := by rw [ptsD]; exact H.bij.mapsTo.mono_right hU
  have d3 : DifferentiableOn ℂ (restChart x y g s) (points dWin) := by rw [ptsD]; exact H.diff
  have i3 : InjOn (restChart x y g s) (points dWin) := by rw [ptsD]; exact H.bij.injOn
  rw [chord_eq c hr]
  unfold back fl
  rw [Lib.N4_6FieldCompose.pullAdd_comp m1.1 m1.2.injOn m1.2.mapsTo continuousOn_const d3 i3 m3 continuousOn_const,
    Lib.N4_6FieldCompose.pullAdd_comp (m1.1.comp d3 m3) (m1.2.injOn.comp i3 m3) (m1.2.mapsTo.comp m3) continuousOn_const m2.1 m2.2.injOn m2.2.mapsTo continuousOn_const]
  congr 1
  funext z
  simp

/-- The window of the rest. -/
theorem rest_window (hd : GoodMarks x y) {g : S05.Geometry} (hg : P106.Gen g) (s : ℝ≥0) :
    ∃ V : Window, V ≤ dWin ∧ points V = S05.targetComponent (geometricMarks x y) g s ∧
      IsConformalBijection (restChart x y g s) (points dWin) (points V) := by
  have H := rest_cht hd hg s
  have ho : IsOpen (S05.targetComponent (geometricMarks x y) g s) := by
    rw [← H.bij.image_eq]
    exact SmallGammaGeodesics.CC.isOpen_image_conf Metric.isOpen_ball H.diff H.bij.injOn
  refine ⟨⟨_, ho⟩, ?_, rfl, ?_⟩
  · intro z hz
    have : z ∈ points dWin := by rw [ptsD]; exact rest_sub hd hg s hz
    exact this
  · rw [ptsD]; exact ⟨H.diff, H.bij⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **The conclusion on the fibres.** -/
theorem ae_fibre (h1 : P201.TV) (h5 : Q13_chart) (hT : Q13_transport) (hd : GoodMarks x y) (hτ : Measurable τ) (hL : LocalAt c x y τ)
    (hs : ∀ᵐ k ∂zeroLaw, Hs k (crit k)) (C : Coupled P X h 𝓕 B)
    (hf : ∀ᵐ k ∂zeroLaw, ¬ InTour (crit k) (tim c x y τ k) ∧ ¬ StartsTour (crit k) (tim c x y τ k)) :
    ∀ᵐ ω₀ ∂P, (condExpKernel P (past c x y τ h) ω₀).map
        (fun ω => pullAdd dWin (restChart x y (crit (h ω₀)) (tim c x y τ (h ω₀))) (fun _ => 0) (back c x y (h ω))) = levelLaw c ∧
      ∀ᵐ ω ∂condExpKernel P (past c x y τ h) ω₀, Continues c (back c x y (h ω)) x y (crit (h ω)) (tim c x y τ (h ω))
        (restChart x y (crit (h ω)) (tim c x y τ (h ω))) (restTip x y (crit (h ω)) (tim c x y τ (h ω))) (restEnd x y (crit (h ω)) (tim c x y τ (h ω))) ∧
        (restChart x y (crit (h ω)) (tim c x y τ (h ω)) = restChart x y (crit (h ω₀)) (tim c x y τ (h ω₀)) ∧
        Hs (h ω) (crit (h ω)) ∧ let J' := pullAdd dWin (restChart x y (crit (h ω)) (tim c x y τ (h ω))) (fun _ => 0) (back c x y (h ω))
          let k' := chordField c (restTip x y (crit (h ω)) (tim c x y τ (h ω))) (restEnd x y (crit (h ω)) (tim c x y τ (h ω))) J'
          Hs k' (crit k')) := by
  have toP : ∀ {p : HField → Prop}, (∀ᵐ k ∂zeroLaw, p k) → ∀ᵐ ω ∂P, p (h ω) := fun {p} hp => by
    rw [← C.law] at hp; exact ae_of_ae_map C.mh.aemeasurable hp
  have toJ : ∀ {p : Fld dWin → Prop}, (∀ᵐ J ∂levelLaw c, p J) → ∀ᵐ ω ∂P, p (back c x y (h ω)) := fun {p} hp => by
    rw [← back_law hT hd] at hp; exact toP (ae_of_ae_map (back_meas hd).aemeasurable hp)
  have hs' := toP hs
  obtain ⟨q, k1, k2⟩ := ae_trunk hT hd hτ hL hs C hf
  have hsJ : ∀ᵐ J ∂levelLaw c, Hs (chordField c x y J) (crit (chordField c x y J)) := by
    have := hs
    rw [show zeroLaw = _ from (hT.2.1 c x y hd).2.symm] at this
    exact ae_of_ae_map (hT.2.1 c x y hd).1.aemeasurable this
  have hA := rev_of hT hd hτ hL hsJ
  have hle := past_le (c := c) hT hd hτ C.mh
  have all := InteractingSLE.Sec7.Aux122Disint.ae_ae_condExpKernel hle
    (((toP hf).and k1).and (((toJ (ae_chart h5 c hd)).and (toJ (fill_rest h1 hA))).and ((toP (ae_lay hT hd hL hs)).and (toJ (ae_compact h1 c)))))
  filter_upwards [k2, all, chart_const (c := c) (τ := τ) hT hd hτ C.mh hs', hs'] with ω₀ ⟨hG, a1⟩ a2 a3 a4
  set κ := condExpKernel P (past c x y τ h) ω₀ with hκ
  have hg₀ : P106.Gen (crit (h ω₀)) := a4.tour.fine.gen
  set s₀ := tim c x y τ (h ω₀) with hs₀
  set f := restChart x y (crit (h ω₀)) s₀ with hfd
  set p₀ := restTip x y (crit (h ω₀)) s₀ with hp₀
  set q₀ := restEnd x y (crit (h ω₀)) s₀ with hq₀
  have hr : GoodMarks p₀ q₀ := (rest_marks hd hg₀ s₀).1
  set J' : Ω → Fld dWin := fun ω => pullAdd dWin f (fun _ => 0) (back c x y (h ω)) with hJ'
  have ef : ∀ ω, fl (rmap x y (crit (h ω₀)) s₀) (h ω) = chordField c p₀ q₀ (J' ω) := fun ω => fl_rest hd hg₀ s₀ (h ω)
  have eJ : J' = fun ω => back c p₀ q₀ (fl (rmap x y (crit (h ω₀)) s₀) (h ω)) := by
    funext ω; rw [ef, back_chord c hr]
  have lz : κ.map (fun ω => fl (rmap x y (crit (h ω₀)) s₀) (h ω)) = zeroLaw := by
    refine Lib.N37_3.map_eq_gffLaw ?_ hG
    exact locallyIntegrableOn_const _
  have lJ : κ.map J' = levelLaw c := by
    rw [eJ, ← back_law hT hr, ← lz, Measure.map_map (back_meas hr) hG.2.1]; rfl
  refine ⟨lJ, ?_⟩
  obtain ⟨V, hV, hVp, hχ⟩ := rest_window hd hg₀ s₀
  have mJ' : Measurable J' := by rw [eJ]; exact (back_meas hr).comp hG.2.1
  have fromJ : ∀ {p : Fld dWin → Prop}, (∀ᵐ J ∂levelLaw c, p J) → ∀ᵐ ω ∂κ, p (J' ω) := fun {p} hp => by
    rw [← lJ] at hp; exact ae_of_ae_map mJ'.aemeasurable hp
  have b1 : ∀ᵐ ω ∂κ, Hs (chordField c p₀ q₀ (J' ω)) (crit (chordField c p₀ q₀ (J' ω))) := by
    have := hs; rw [← lz] at this
    filter_upwards [ae_of_ae_map hG.2.1.aemeasurable this] with ω h
    rwa [ef] at h
  have b2 := chart_loops h1 hV hχ (J := fun ω => back c x y (h ω)) ((back_meas hd).comp C.mh) lJ
  filter_upwards [a1, a2, a3, b1, b2, fromJ (ae_chart h5 c hr), fromJ (ae_compact h1 c)] with ω c1 ⟨⟨⟨c2, c2'⟩, c3⟩, ⟨c4, c5⟩, ⟨c6, c7⟩⟩ ⟨c8, c9, c10, c11, c12, c13⟩ c14 c15 c16 c17
  have S := Hs.sam_crit (c := c) hd c8
  have S' : Sam' c p₀ q₀ (J' ω) (geo c p₀ q₀ (J' ω)) := Hs.sam hr c14
  have eg := geo_back (c := c) hd (h ω)
  have key := continues_of (c := c) (x := x) (y := y) (J := back c x y (h ω)) (s := tim c x y τ (h ω)) (by rw [eg]; exact S.toSam)
    (by rw [eg]; exact c2) (by rw [eg]; exact c2') (by rw [chord_back c hd]; exact c3.1) (by rw [eg]; exact c3.2.1) (by rw [eg]; exact c3.2.2)
  simp only [eg] at key
  rw [c11, c12, c13] at key ⊢
  refine ⟨key S' ?_ ?_, rfl, c8, c14⟩
  · refine c1.trans ?_
    rw [ef]
  have hU : S05.targetComponent (geometricMarks x y) (crit (h ω)) (tim c x y τ (h ω)) = points V := by
    rw [← (rest_cht hd c8.tour.fine.gen (tim c x y τ (h ω))).bij.image_eq, c11, hVp, ← (rest_cht hd hg₀ s₀).bij.image_eq]
  obtain ⟨n, n1, n2, n3⟩ := c6.cell hd
  have eV : P201.cel (P201.off dWin (lay c x y τ (back c x y (h ω)))) n = V := by
    refine TopologicalSpace.Opens.ext ?_
    ext z
    refine (P201.mem_cell (U := dWin) (A := lay c x y τ (back c x y (h ω)))).symm.trans ?_
    rw [n2, hU]; rfl
  have fr := c5 n ((P201.cellIndex_iff _ _ _).1 n1) n3
  rw [eV] at fr
  have cht := rest_cht hd hg₀ s₀
  rw [← hVp] at cht
  rw [hU]
  have mV : ∀ z ∈ IGBlueprint.D, f z ∈ V := fun z hz => cht.bij.mapsTo hz
  refine loo_move hd hr c4 c16 cht (hVp ▸ rest_sub hd hg₀ s₀) c7 c17 ?_ ?_ ?_
  · exact fun z hz => (fr (f z) (mV z hz)).1.trans (c15 z (by rw [ptsD]; exact hz)).1
  · exact fun z hz hn => (fr (f z) (mV z hz)).2.trans ((c15 z (by rw [ptsD]; exact hz)).2 hn)
  · rintro W k ⟨m, hm, rfl, -⟩
    exact (fill_disk hr (c14.inD m hm)).2.2

end CriticalFK.P466
