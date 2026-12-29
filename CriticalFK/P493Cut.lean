import CriticalFK.S48DefsLimit
import CriticalFK.P189Cut
import CriticalFK.P88Fields

/-! Chart independence for the length used in nearness off a piece. -/
noncomputable section
open Set MeasureTheory Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P493
open S04 S09 S48

def cutField (h : StripField) (φ : ℂ → ℂ) : StripField :=
  chg 2 quantumStrip (fun z => Complex.log (uncayley (φ (compactify z)))) h

theorem unitChart_cutField {φ : ℂ → ℂ} (hφ : Conf φ dWin dWin) (h : StripField) :
    unitChart (cutField h φ) = chg 2 dWin φ (unitChart h) := by
  change unitChart (chg 2 quantumStrip
    (fun z => ((fun w => Complex.log (uncayley w)) ∘ φ) (compactify z)) h) = _
  rw [P189.unitChart_chg (P189.conf_logUncayley.comp hφ)]
  exact (chg_comp 2 P189.conf_logUncayley hφ h).symm

theorem cutField_automorphism {φ ψ : ℂ → ℂ}
    (hφ : Conf φ dWin dWin) (hψ : Conf ψ dWin dWin)
    (he : φ '' Metric.ball 0 1 = ψ '' Metric.ball 0 1) (h : StripField) :
    ∃ a : DiskAut, unitChart (cutField h φ) = autField 2 a (unitChart (cutField h ψ)) := by
  have hd : DifferentiableOn ℂ φ (Metric.ball 0 1) := P189.points_disk ▸ hφ.diff
  have hd' : DifferentiableOn ℂ ψ (Metric.ball 0 1) := P189.points_disk ▸ hψ.diff
  have hi : InjOn φ (Metric.ball 0 1) := P189.points_disk ▸ hφ.inj
  have hi' : InjOn ψ (Metric.ball 0 1) := P189.points_disk ▸ hψ.inj
  let g : ℂ → ℂ := fun w => Function.invFunOn ψ (Metric.ball 0 1) (φ w)
  have hg (w) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      g w ∈ Metric.ball (0 : ℂ) 1 ∧ ψ (g w) = φ w := by
    have him : φ w ∈ ψ '' Metric.ball 0 1 := he ▸ ⟨w, hw, rfl⟩
    exact ⟨Function.invFunOn_mem him, Function.invFunOn_eq him⟩
  have hgi : InjOn g (Metric.ball 0 1) := fun w hw z hz h0 => by
    apply hi hw hz
    rw [← (hg w hw).2, ← (hg z hz).2, h0]
  have hgs : SurjOn g (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw => by
    obtain ⟨z, hz, hez⟩ := he.symm ▸ (show ψ w ∈ ψ '' Metric.ball 0 1 from ⟨w, hw, rfl⟩)
    exact ⟨z, hz, hi' (hg z hz).1 hw ((hg z hz).2.trans hez)⟩
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (Lib.N79_1Ring.differentiableOn_invFunOn Metric.isOpen_ball hd' hi').comp hd
      (fun w hw => he ▸ ⟨w, hw, rfl⟩)
  have hgb : BijOn g (Metric.ball 0 1) (Metric.ball 0 1) :=
    ⟨fun w hw => (hg w hw).1, hgi, hgs⟩
  obtain ⟨a, ha, ha0⟩ := hgs (Metric.mem_ball_self one_pos)
  obtain ⟨l, hl, hgl⟩ := Lib.N36_3.disk_automorphism hgd hgb ha ha0
  let A : DiskAut := ⟨(a, l), mem_ball_zero_iff.1 ha, hl⟩
  have cg : Conf g dWin dWin := ⟨by rwa [P189.points_disk], by rwa [P189.points_disk],
    by rw [P189.points_disk]; exact hgb.mapsTo⟩
  refine ⟨A, ?_⟩
  rw [unitChart_cutField hφ, unitChart_cutField hψ]
  change chg 2 dWin φ (unitChart h) = chg 2 dWin (autMap A) (chg 2 dWin ψ (unitChart h))
  have e : chg 2 dWin φ (unitChart h) = chg 2 dWin (ψ ∘ g) (unitChart h) :=
    S03S2.chg_congr' 2 (fun w hw => ((hg w (by rwa [P189.points_disk] at hw)).2).symm) _
  rw [e, ← chg_comp 2 hψ cg]
  refine S03S2.chg_congr' 2 (fun w hw => ?_) _
  rw [hgl w (by rwa [P189.points_disk] at hw)]
  exact (mul_div_assoc _ _ _).symm

theorem chart_mass_raw (h : StripField) :
    diskChartBoundary 2 (unitChart h) univ = ((stripLength 2 h).map compactify) univ := by
  have ec : chg 2 hWin S04.cayley (unitChart h) = chg 2 hWin Complex.log h := by
    unfold unitChart
    rw [chg_comp 2 P189.conf_logUncayley P189.conf_cayley]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) _
    exact congrArg Complex.log (QuantumZipper.CA.cayleyInv_cayley
      (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)))
  rw [Measure.map_apply P189.measurable_compactify MeasurableSet.univ, preimage_univ]
  unfold diskChartBoundary
  rw [Measure.map_apply (by unfold S04.cayley; fun_prop) MeasurableSet.univ, preimage_univ, ec]
  simp only [halfLength, stripLength, stripLengthInitial, stripBoundaryCritical, boundaryInitial,
    ite_true, Measure.smul_apply]
  rw [Measure.map_apply P189.measurable_stripBoundary MeasurableSet.univ, preimage_univ]

theorem good_state_mass {h : StripField} (hh : GoodReading h) :
    ((diskState 2 h).2.2 : Measure ℂ) univ = intrinsicDiskBoundary 2 (unitChart h) univ := by
  have hf : IsFiniteMeasure ((stripLength 2 h).map compactify) := by
    refine ⟨?_⟩
    rw [← chart_mass_raw, ← hh.2]
    exact hh.1.2.1.measure_univ_lt_top
  change (finiteVersion ((stripLength 2 h).map compactify) : Measure ℂ) univ = _
  rw [show finiteVersion ((stripLength 2 h).map compactify) = ⟨_, hf⟩ from dite_eq_left hf]
  exact (chart_mass_raw h).symm.trans (congrArg (fun μ : Measure ℂ => μ univ) hh.2.symm)

theorem cutField_mass_eq {φ ψ : ℂ → ℂ} (hφ : Conf φ dWin dWin) (hψ : Conf ψ dWin dWin)
    (he : φ '' Metric.ball 0 1 = ψ '' Metric.ball 0 1) {h : StripField}
    (hg : GoodReading (cutField h φ)) (hg' : GoodReading (cutField h ψ)) :
    ((diskState 2 (cutField h φ)).2.2 : Measure ℂ) univ =
      ((diskState 2 (cutField h ψ)).2.2 : Measure ℂ) univ := by
  obtain ⟨a, ha⟩ := cutField_automorphism hφ hψ he h
  rw [good_state_mass hg, good_state_mass hg']
  have hm := (P88.intrinsic_clauses (γ := 2) le_rfl).2.2 _ hg'.1 a
  rw [← ha] at hm
  rw [hm.2, Measure.map_apply (P189.measurable_autInv a) MeasurableSet.univ, preimage_univ]

theorem exists_good_aut {h : S04.DiskField} (hh : h ∈ intrinsicGood 2) :
    ∃ g : DiskAut, autField 2 g h ∈ intrinsicGood 2 ∧
      intrinsicDiskBoundary 2 (autField 2 g h) = diskChartBoundary 2 (autField 2 g h) := by
  obtain ⟨⟨hg, hf⟩, he⟩ := P88.intrinsic_to (γ := 2) le_rfl hh
  have ha : ∀ᵐ g ∂automorphismLaw,
      reconstructedBoundary 2 g h = intrinsicDiskBoundary 2 h := by
    filter_upwards [P88.ae_reading hg.1, hf] with g hg hf
    rw [← P88.reading_raw hf, hg, he]
  obtain ⟨g, hg⟩ := ha.exists
  have hc := (P88.intrinsic_clauses (γ := 2) le_rfl).2.2 _ hh g
  refine ⟨g, hc.1, hc.2.trans ?_⟩
  rw [← hg]
  unfold reconstructedBoundary
  rw [Measure.map_map (P88.measurable_autInv g) (P88.measurable_autMap g)]
  have hs : ∀ᵐ z ∂diskChartBoundary 2 (autField 2 g h), z ∈ boundaryCircle := by
    rw [ae_iff]; exact P88.chartBoundary_off _ _
  calc
    _ = (diskChartBoundary 2 (autField 2 g h)).map id := Measure.map_congr (by
      filter_upwards [hs] with z hz
      exact P88.autInv_autMap g (le_of_eq hz))
    _ = _ := Measure.map_id

theorem cutField_comp_aut (h : StripField) {φ : ℂ → ℂ} (hφ : Conf φ dWin dWin) (g : DiskAut) :
    unitChart (cutField h (φ ∘ autMap g)) = autField 2 g (unitChart (cutField h φ)) := by
  rw [unitChart_cutField (hφ.comp (P88.conf_aut g)), unitChart_cutField hφ]
  exact (chg_comp 2 hφ (P88.conf_aut g) _).symm

theorem autMap_image (g : DiskAut) : autMap g '' Metric.ball 0 1 = Metric.ball (0 : ℂ) 1 := by
  apply subset_antisymm
  · exact image_subset_iff.2 (by rw [← P189.points_disk]; exact (P88.conf_aut g).maps)
  · intro z hz
    refine ⟨autInv g z, ?_, P88.autMap_autInv g (le_of_lt (mem_ball_zero_iff.1 hz))⟩
    rw [P88.autInv_eq]
    exact mem_ball_zero_iff.2 (P88.autMap_lt _ (mem_ball_zero_iff.1 hz))

theorem exists_good_cutField {h : StripField} {φ : ℂ → ℂ} (hφ : Conf φ dWin dWin)
    (hh : unitChart (cutField h φ) ∈ intrinsicGood 2) :
    ∃ ψ : ℂ → ℂ, Conf ψ dWin dWin ∧ ψ '' Metric.ball 0 1 = φ '' Metric.ball 0 1 ∧
      GoodReading (cutField h ψ) := by
  obtain ⟨g, hg⟩ := exists_good_aut hh
  refine ⟨φ ∘ autMap g, hφ.comp (P88.conf_aut g), ?_, ?_⟩
  · rw [image_comp, autMap_image]
  · change unitChart (cutField h (φ ∘ autMap g)) ∈ intrinsicGood 2 ∧ _
    rw [cutField_comp_aut h hφ]; exact hg

def cutValue (h : StripField) (φ : ℂ → ℂ) : ℝ :=
  (((intrinsicGood 2).indicator (intrinsicDiskBoundary 2) (unitChart (cutField h φ))) univ).toReal

theorem cutValue_of_good {h : StripField} {φ ψ : ℂ → ℂ}
    (hφ : Conf φ dWin dWin) (hψ : Conf ψ dWin dWin)
    (he : φ '' Metric.ball 0 1 = ψ '' Metric.ball 0 1) (hh : GoodReading (cutField h ψ)) :
    cutValue h φ = (((diskState 2 (cutField h ψ)).2.2 : Measure ℂ) univ).toReal := by
  obtain ⟨g, hg⟩ := cutField_automorphism hφ hψ he h
  have hc := (P88.intrinsic_clauses (γ := 2) le_rfl).2.2 _ hh.1 g
  rw [← hg] at hc
  unfold cutValue
  rw [indicator_of_mem hc.1, hc.2,
    Measure.map_apply (P88.measurable_autInv g) MeasurableSet.univ, preimage_univ,
    good_state_mass hh]

theorem cut_conf {d d' : DiskState} {φ : ℂ → ℂ} (hc : CutDisk d φ d')
    {η : ST3.Loop} (he : (fun z => (OnePoint.some (φ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η)
    (hi : ST3.loopInterior η ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1) : Conf φ dWin dWin := by
  refine ⟨by rw [P189.points_disk]; exact hc.1,
    by rw [P189.points_disk]; exact hc.2.1, ?_⟩
  rw [P189.points_disk]
  intro z hz
  exact OnePoint.coe_injective.mem_set_image.1 (hi (he ▸ ⟨z, hz, rfl⟩))

theorem cutLength_eq_cutValue {d : DiskState} {η : ST3.Loop} {φ : ℂ → ℂ}
    (hφ : Conf φ dWin dWin)
    (he : (fun z => (OnePoint.some (φ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η)
    (hi : ST3.loopInterior η ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1) :
    cutLength d η = cutValue d.1 φ := by
  unfold cutLength
  split_ifs with H
  · let ψ := H.choose
    let d' := H.choose_spec.choose
    have hc : CutDisk d ψ d' := H.choose_spec.choose_spec.1
    have hg : GoodReading d'.1 := H.choose_spec.choose_spec.2.1
    have him := H.choose_spec.choose_spec.2.2
    have hψ := cut_conf hc him hi
    have e : φ '' Metric.ball 0 1 = ψ '' Metric.ball 0 1 := by
      apply OnePoint.coe_injective.image_injective
      rw [← image_comp, ← image_comp]
      exact he.trans him.symm
    have ef : d'.1 = cutField d.1 ψ := hc.2.2.1
    have eg : GoodReading (cutField d.1 ψ) := ef ▸ hg
    have ev := cutValue_of_good hφ hψ e eg
    change ((d'.2.2 : Measure ℂ) univ).toReal = cutValue d.1 φ
    rw [hc.2.2.2, ef]
    exact ev.symm
  · have hn : unitChart (cutField d.1 φ) ∉ intrinsicGood 2 := by
      intro hh
      obtain ⟨ψ, hψ, him, hg⟩ := exists_good_cutField hφ hh
      apply H
      refine ⟨ψ, diskState 2 (cutField d.1 ψ), ?_, hg, ?_⟩
      · exact ⟨by rw [← P189.points_disk]; exact hψ.diff,
          by rw [← P189.points_disk]; exact hψ.inj, rfl, rfl⟩
      · change (OnePoint.some ∘ ψ) '' Metric.ball 0 1 = _
        rw [image_comp, him, ← image_comp]
        exact he
    simp [cutValue, indicator_of_notMem hn]

#print axioms cutValue_of_good
#print axioms cutLength_eq_cutValue
end CriticalFK.P493
