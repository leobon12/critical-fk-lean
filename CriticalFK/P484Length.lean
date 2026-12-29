import CriticalFK.S48DefsLimit
import CriticalFK.P189Cut
import CriticalFK.P88Fields
import CriticalFK.P192Length
import CriticalFK.P39S08
import CriticalFK.P39Surrounding

/-! P484: the boundary length of a disk cut out by a loop is a Borel function of the field and the loop.
The normalized Riemann map is measurable in the loop, and the mass of the intrinsic boundary measure does
not see the chart. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S04 S09 S48

/-- Mass of the intrinsic boundary measure, zero for a bad field. -/
def mass (u : S04.DiskField) : ℝ :=
  (((S04.intrinsicGood 2).indicator (S04.intrinsicDiskBoundary 2) u) univ).toReal

theorem measurable_mass : Measurable mass :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (P88.intrinsic_clauses le_rfl).2.1).ennreal_toReal

theorem mass_good {u : S04.DiskField} (h : u ∈ S04.intrinsicGood 2) :
    mass u = (S04.intrinsicDiskBoundary 2 u univ).toReal := by
  unfold mass; rw [indicator_of_mem h]

theorem mass_bad {u : S04.DiskField} (h : u ∉ S04.intrinsicGood 2) : mass u = 0 := by
  unfold mass; rw [indicator_of_notMem h]; simp

theorem autField_back (a : DiskAut) (u : S04.DiskField) : autField 2 (P88.autI a) (autField 2 a u) = u := by
  unfold autField
  rw [MoT.chg_comp 2 (P88.conf_aut a) (P88.conf_aut _)]
  refine (MoT.S03S2.chg_congr' 2 (g := id) (fun z hz => ?_) u).trans (chg_id 2 _)
  exact P88.autMap_autI a (P88.mem_disk.1 hz).le

theorem mass_aut (a : DiskAut) (u : S04.DiskField) : mass (autField 2 a u) = mass u := by
  have H := (P88.intrinsic_clauses (γ := 2) le_rfl).2.2
  by_cases h : u ∈ S04.intrinsicGood 2
  · obtain ⟨h1, h2⟩ := H u h a
    rw [mass_good h1, mass_good h, h2, Measure.map_apply (P88.measurable_autInv a) MeasurableSet.univ, preimage_univ]
  · rw [mass_bad h, mass_bad]
    intro h1
    have := (H _ h1 (P88.autI a)).1
    rw [autField_back] at this
    exact h this

/-- Almost every automorphism gives a reading which is right. -/
theorem exists_reading {u : S04.DiskField} (h : u ∈ S04.intrinsicGood 2) :
    ∃ a : DiskAut, S04.intrinsicDiskBoundary 2 (autField 2 a u) = diskChartBoundary 2 (autField 2 a u) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := P88.intrinsic_to le_rfl h
  have hp : IsProbabilityMeasure automorphismLaw := P192.intrinsic_version_closed.1.1
  have h2' : ∀ᵐ g ∂automorphismLaw, diskChartBoundary 2 (autField 2 g u) univ < ⊤ := h2
  obtain ⟨a, ha, hf⟩ := ((P88.ae_reading h1.1).and h2').exists
  refine ⟨a, ?_⟩
  rw [P88.reading_raw hf, ← h3] at ha
  rw [((P88.intrinsic_clauses (γ := 2) le_rfl).2.2 u h a).2, ← ha]
  unfold S04.reconstructedBoundary
  rw [Measure.map_map (P88.measurable_autInv a) (P88.measurable_autMap a)]
  conv_rhs => rw [← Measure.map_id (μ := diskChartBoundary 2 (autField 2 a u))]
  refine Measure.map_congr ?_
  have hc : ∀ᵐ z ∂diskChartBoundary 2 (autField 2 a u), z ∈ boundaryCircle := by
    rw [ae_iff]; exact P88.chartBoundary_off 2 _
  filter_upwards [hc] with z hz
  exact P88.autInv_autMap a (le_of_eq hz)

theorem strip_mass (h : StripField) :
    diskChartBoundary 2 (unitChart h) univ = ((stripLength 2 h).map compactify) univ := by
  have ec : chg 2 hWin S04.cayley (unitChart h) = chg 2 hWin Complex.log h := by
    unfold unitChart
    rw [chg_comp 2 P189.conf_logUncayley P189.conf_cayley]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) _
    exact congrArg Complex.log (QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)))
  rw [Measure.map_apply P189.measurable_compactify MeasurableSet.univ, preimage_univ]
  unfold diskChartBoundary
  rw [Measure.map_apply (by unfold S04.cayley; fun_prop) MeasurableSet.univ, preimage_univ, ec]
  simp only [halfLength, stripLength, stripLengthInitial, stripBoundaryCritical, boundaryInitial, ite_true, Measure.smul_apply]
  rw [Measure.map_apply P189.measurable_stripBoundary MeasurableSet.univ, preimage_univ]

theorem reading_mass {h : StripField} (g : GoodReading h) :
    (((diskState 2 h).2.2 : Measure ℂ) univ).toReal = mass (unitChart h) := by
  have hf : IsFiniteMeasure ((stripLength 2 h).map compactify) := by
    refine ⟨?_⟩
    rw [← strip_mass, ← g.2]
    exact g.1.2.1.measure_univ_lt_top
  rw [mass_good g.1, g.2, strip_mass]
  change ((finiteVersion ((stripLength 2 h).map compactify) : Measure ℂ) univ).toReal = _
  rw [show finiteVersion ((stripLength 2 h).map compactify) = ⟨_, hf⟩ from dite_eq_left hf]
  rfl

/-- Two conformal maps of the disk with one image differ by an automorphism. -/
theorem same_image {φ ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hi : InjOn φ (Metric.ball 0 1))
    (hd' : DifferentiableOn ℂ ψ (Metric.ball 0 1)) (hi' : InjOn ψ (Metric.ball 0 1))
    (h : φ '' Metric.ball 0 1 = ψ '' Metric.ball 0 1) :
    ∃ a : DiskAut, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = ψ (autMap a z) := by
  let g : ℂ → ℂ := fun w => Function.invFunOn ψ (Metric.ball 0 1) (φ w)
  have hg : ∀ w ∈ Metric.ball (0:ℂ) 1, g w ∈ Metric.ball (0:ℂ) 1 ∧ ψ (g w) = φ w := fun w hw => by
    have h1 : φ w ∈ ψ '' Metric.ball 0 1 := h ▸ ⟨w, hw, rfl⟩
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hgi : InjOn g (Metric.ball 0 1) := fun w hw z hz h0 => by
    refine hi hw hz ?_
    rw [← (hg w hw).2, ← (hg z hz).2, h0]
  have hgs : SurjOn g (Metric.ball 0 1) (Metric.ball 0 1) := fun w' hw' => by
    obtain ⟨w, hw, e1⟩ : ψ w' ∈ φ '' Metric.ball 0 1 := h ▸ ⟨w', hw', rfl⟩
    refine ⟨w, hw, hi' (hg w hw).1 hw' ?_⟩
    rw [(hg w hw).2, e1]
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (Lib.N79_1Ring.differentiableOn_invFunOn Metric.isOpen_ball hd' hi').comp hd
      fun w hw => h ▸ ⟨w, hw, rfl⟩
  obtain ⟨a, ha, ha0⟩ := hgs (Metric.mem_ball_self one_pos)
  obtain ⟨l, hl, hgl⟩ := Lib.N36_3.disk_automorphism hgd ⟨fun w hw => (hg w hw).1, hgi, hgs⟩ ha ha0
  refine ⟨⟨(a, l), mem_ball_zero_iff.1 ha, hl⟩, fun z hz => ?_⟩
  rw [← (hg z hz).2, hgl z hz]
  congr 1
  exact (mul_div_assoc _ _ _).symm

theorem unitChart_cut {φ : ℂ → ℂ} (cφ : Conf φ dWin dWin) (h : StripField) :
    unitChart (chg 2 quantumStrip (fun z => Complex.log (uncayley (φ (compactify z)))) h) =
      chg 2 dWin φ (unitChart h) := by
  have h1 := P189.unitChart_chg (P189.conf_logUncayley.comp cφ) h
  refine Eq.trans h1 ?_
  unfold unitChart
  rw [chg_comp 2 P189.conf_logUncayley cφ]

/-- **The length in any chart.** -/
theorem cutLength_eq (d : DiskState) {η : ST3.Loop} {ψ : ℂ → ℂ} (cψ : Conf ψ dWin dWin)
    (hψ : (fun z => (OnePoint.some (ψ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η) :
    cutLength d η = mass (chg 2 dWin ψ (unitChart d.1)) := by
  have hD := P189.points_disk
  have dψ := cψ.diff
  have iψ := cψ.inj
  rw [hD] at dψ iψ
  have him : ∀ {φ : ℂ → ℂ}, (fun z => (OnePoint.some (φ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η →
      φ '' Metric.ball 0 1 = ψ '' Metric.ball 0 1 := fun {φ} h => by
    refine OnePoint.coe_injective.image_injective (?_ : OnePoint.some '' _ = OnePoint.some '' _)
    rw [image_image, image_image]; exact h.trans hψ.symm
  unfold cutLength
  by_cases H : ∃ (φ : ℂ → ℂ) (d' : S04.DiskState), CutDisk d φ d' ∧ S09.GoodReading d'.1 ∧
    (fun z => (OnePoint.some (φ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η
  · rw [dite_eq_left H]
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := H.choose_spec.choose_spec
    set φ := H.choose
    set d' := H.choose_spec.choose
    obtain ⟨a, ha⟩ := same_image h1 h2 dψ iψ (him h6)
    have cφ : Conf φ dWin dWin := by
      refine ⟨by rwa [hD], by rwa [hD], fun z hz => ?_⟩
      rw [hD] at hz
      rw [ha z hz]
      exact cψ.maps ((P88.conf_aut a).maps (by rwa [hD]))
    rw [h4, reading_mass h5, h3, unitChart_cut cφ,
      ← mass_aut a (chg 2 dWin ψ (unitChart d.1))]
    congr 1
    unfold autField
    rw [chg_comp 2 cψ (P88.conf_aut a)]
    exact S03S2.chg_congr' 2 (fun z hz => ha z (by rwa [hD] at hz)) _
  · rw [dite_eq_right H]
    by_contra hne
    have hu : chg 2 dWin ψ (unitChart d.1) ∈ S04.intrinsicGood 2 := by
      by_contra h; exact hne (mass_bad h).symm
    obtain ⟨a, ha⟩ := exists_reading hu
    have cφ := cψ.comp (P88.conf_aut a)
    have ea : autField 2 a (chg 2 dWin ψ (unitChart d.1)) = chg 2 dWin (ψ ∘ autMap a) (unitChart d.1) := by
      unfold autField; exact chg_comp 2 cψ (P88.conf_aut a) _
    refine H ⟨ψ ∘ autMap a, diskState 2 (chg 2 quantumStrip
      (fun z => Complex.log (uncayley ((ψ ∘ autMap a) (compactify z)))) d.1), ⟨?_, ?_, rfl, rfl⟩, ?_, ?_⟩
    · have := cφ.diff; rwa [hD] at this
    · have := cφ.inj; rwa [hD] at this
    · unfold S09.GoodReading
      have e : unitChart (diskState 2 (chg 2 quantumStrip
        (fun z => Complex.log (uncayley ((ψ ∘ autMap a) (compactify z)))) d.1)).1 =
          autField 2 a (chg 2 dWin ψ (unitChart d.1)) := (unitChart_cut cφ d.1).trans ea.symm
      rw [e]
      exact ⟨((P88.intrinsic_clauses (γ := 2) le_rfl).2.2 _ hu a).1, ha⟩
    · rw [← hψ]
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨autMap a z, mem_ball_zero_iff.2 (P88.autMap_lt a (mem_ball_zero_iff.1 hz)), rfl⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨autMap (P88.autI a) z, mem_ball_zero_iff.2 (P88.autMap_lt _ (mem_ball_zero_iff.1 hz)), ?_⟩
        simp only [Function.comp_apply, P88.autMap_autI a (mem_ball_zero_iff.1 hz).le]

end CriticalFK.P484
