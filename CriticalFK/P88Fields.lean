import CriticalFK.P88HaarClass
import CriticalFK.P88Repair
import CriticalFK.P88Canon
import MoT.S03J2C
import MoT.S03A2M
import MoT.S05M6
import MoT.SrfGroup

/-! P88, part C: the action of the disk automorphisms on fields and on readings;
the good set is Borel, saturated, and the common value is Borel and equivariant. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

/-! ### The fixed charts -/

theorem mem_disk {z : ℂ} : z ∈ points dWin ↔ ‖z‖ < 1 := by
  have hD : points dWin = Metric.ball (0 : ℂ) 1 := IGBlueprint.Lib.N21_1Pair.points_diskWin
  rw [hD]; simp

theorem conf_uncayley : Conf uncayley dWin hWin := MoT.S03J2.disk_cay.conf

theorem ne_one_of {w : ℂ} (hw : ‖w‖ < 1) : w ≠ 1 := fun h => by rw [h, norm_one] at hw; exact lt_irrefl _ hw

theorem uncayley_cayley {z : ℂ} (hz : 0 ≤ z.im) : uncayley (S04.cayley z) = z :=
  QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz)

theorem cayley_uncayley {w : ℂ} (hw : w ≠ 1) : S04.cayley (uncayley w) = w := QuantumZipper.CA.cayley_cayleyInv hw

theorem conf_cayley : Conf S04.cayley hWin dWin where
  diff z hz := by
    have h0 : z + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z - Complex.I) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z + Complex.I) z := by fun_prop
    exact (h1.div h2 h0).differentiableWithinAt
  inj z hz w hw h := by
    rw [← uncayley_cayley (le_of_lt hz), ← uncayley_cayley (le_of_lt hw), h]
  maps z hz := by
    have := QuantumZipper.CA.cayley_mem_ball hz
    rw [mem_disk]
    exact mem_ball_zero_iff.1 this

theorem cayley_real (x : ℝ) : ‖S04.cayley (x : ℂ)‖ = 1 := by
  unfold S04.cayley
  have h : ‖(x:ℂ) + Complex.I‖ = ‖(x:ℂ) - Complex.I‖ := by
    rw [← RCLike.norm_conj ((x:ℂ) - Complex.I)]; simp
  rw [norm_div, h]
  refine div_self (norm_ne_zero_iff.2 fun h0 => ?_)
  have := congrArg Complex.im h0
  simp at this

theorem measurable_cayley : Measurable S04.cayley := by unfold S04.cayley; fun_prop

theorem conf_aut (g : DiskAut) : Conf (autMap g) dWin dWin where
  diff := by
    have hD : points dWin = Metric.ball (0 : ℂ) 1 := IGBlueprint.Lib.N21_1Pair.points_diskWin
    rw [hD]; exact autMap_diff g
  inj z hz w hw h := by
    rw [← autInv_autMap g (mem_disk.1 hz).le, ← autInv_autMap g (mem_disk.1 hw).le, h]
  maps z hz := mem_disk.2 (autMap_lt g (mem_disk.1 hz))

theorem measurable_autMap2 : Measurable fun p : DiskAut × ℂ => autMap p.1 p.2 := by
  have hc : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
  have a1 : Measurable fun p : DiskAut × ℂ => p.1.1.1 := measurable_fst.subtype_val.fst
  have a2 : Measurable fun p : DiskAut × ℂ => p.1.1.2 := measurable_fst.subtype_val.snd
  exact (a2.mul (measurable_snd.sub a1)).div (measurable_const.sub ((hc.comp a1).mul measurable_snd))

theorem measurable_autMap (g : DiskAut) : Measurable (autMap g) :=
  measurable_autMap2.comp (measurable_const.prodMk measurable_id)

theorem measurable_autInv (g : DiskAut) : Measurable (autInv g) := by
  rw [show autInv g = autMap (autI g) from funext (autInv_eq g)]; exact measurable_autMap _

/-! ### The action on fields -/

theorem autField_mul (γ : ℝ) (a g : DiskAut) (h : S04.DiskField) :
    autField γ g (autField γ a h) = autField γ (autM a g) h := by
  unfold autField
  rw [MoT.chg_comp γ (conf_aut a) (conf_aut g)]
  exact MoT.S03S2.chg_congr' γ (fun z hz => (autM_map a g (mem_disk.1 hz).le).symm) h

theorem measurable_autField (γ : ℝ) : Measurable fun p : DiskAut × S04.DiskField => autField γ p.1 p.2 := by
  have h1 := MoT.S05M6.measurable_chg_family (Ω := DiskAut) γ (U := dWin) (V := dWin) (F := fun g => autMap g) conf_aut
    fun z _ => (measurable_autMap2.comp (f := fun g : DiskAut => (g, z)) (measurable_id.prodMk measurable_const) : Measurable fun g : DiskAut => autMap g z)
  exact Measurable.comp (g := fun p : S04.DiskField × DiskAut => chg γ dWin (autMap p.2) p.1) (f := Prod.swap) h1 measurable_swap

/-! ### The measure read in one chart -/

theorem flat_half {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J :=
  ⟨hJ, fun x _ => ⟨1, one_pos, by rw [inter_comm]; rfl⟩⟩

theorem measurable_halfLength (γ : ℝ) : Measurable (halfLength γ) :=
  measurable_smul_measure (measurable_boundaryInitial γ (flat_half isOpen_compl_singleton)) _

theorem measurable_circleMap : Measurable fun x : ℝ => S04.cayley x := measurable_cayley.comp Complex.measurable_ofReal

theorem measurable_chartBoundary (γ : ℝ) : Measurable (diskChartBoundary γ) :=
  (Measure.measurable_map _ measurable_circleMap).comp ((measurable_halfLength γ).comp (MoT.measurable_chg γ conf_cayley))

theorem meas_circle : MeasurableSet boundaryCircle := measurableSet_eq_fun measurable_norm measurable_const

theorem chartBoundary_off (γ : ℝ) (h : S04.DiskField) : diskChartBoundary γ h boundaryCircleᶜ = 0 := by
  unfold diskChartBoundary
  rw [Measure.map_apply measurable_circleMap meas_circle.compl]
  convert measure_empty (μ := halfLength γ (chg γ hWin S04.cayley h))
  ext x
  simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
  exact cayley_real x

theorem chartFinite_eq (γ : ℝ) (h : S04.DiskField) :
    chartFinite γ h = if diskChartBoundary γ h univ < ⊤ then diskChartBoundary γ h else 0 := by
  unfold chartFinite S04.finiteVersion
  by_cases H : IsFiniteMeasure (diskChartBoundary γ h)
  · rw [ite_eq_left H.measure_univ_lt_top]; simp only [H, ↓reduceDIte]; rfl
  · rw [ite_eq_right fun h1 => H ⟨h1⟩]; simp only [H, ↓reduceDIte]; rfl

theorem measurable_chartFinite (γ : ℝ) : Measurable (chartFinite γ) := by
  rw [show chartFinite γ = _ from funext (chartFinite_eq γ)]
  exact measurable_finite_part.comp (measurable_chartBoundary γ)

theorem chartFinite_off (γ : ℝ) (h : S04.DiskField) : chartFinite γ h boundaryCircleᶜ = 0 := by
  rw [chartFinite_eq]
  split_ifs
  · exact chartBoundary_off γ h
  · simp

instance finite_chart (γ : ℝ) (h : S04.DiskField) : IsFiniteMeasure (chartFinite γ h) := by
  unfold chartFinite; infer_instance

theorem measurable_moved_chart (γ : ℝ) :
    Measurable fun p : DiskAut × S04.DiskField => chartFinite γ (autField γ p.1 p.2) :=
  Measurable.comp (g := chartFinite γ) (f := fun p : DiskAut × S04.DiskField => autField γ p.1 p.2)
    (measurable_chartFinite γ) (measurable_autField γ)

theorem measurable_autMap3 : Measurable fun p : (DiskAut × S04.DiskField) × ℂ => autMap p.1.1 p.2 :=
  Measurable.comp (g := fun q : DiskAut × ℂ => autMap q.1 q.2) (f := fun p : (DiskAut × S04.DiskField) × ℂ => (p.1.1, p.2))
    measurable_autMap2 (measurable_fst.fst.prodMk measurable_snd)

theorem measurable_reading (γ : ℝ) : Measurable fun p : DiskAut × S04.DiskField => reading γ p.1 p.2 := by
  have h := measurable_map_family (κ := fun p : DiskAut × S04.DiskField => chartFinite γ (autField γ p.1 p.2))
    (φ := fun (p : DiskAut × S04.DiskField) (z : ℂ) => autMap p.1 z) (measurable_moved_chart γ) (fun _ => inferInstance)
    measurable_autMap3
  exact h

theorem measurable_reading1 (γ : ℝ) (h : S04.DiskField) : Measurable fun g => reading γ g h :=
  Measurable.comp (g := fun p : DiskAut × S04.DiskField => reading γ p.1 p.2) (f := fun g : DiskAut => (g, h))
    (measurable_reading γ) (measurable_id.prodMk measurable_const)

instance finite_reading (γ : ℝ) (g : DiskAut) (h : S04.DiskField) : IsFiniteMeasure (reading γ g h) := by
  unfold reading; infer_instance

/-! ### The good set -/

theorem measurable_essential (γ : ℝ) : MeasurableSet (essential γ) ∧ Measurable (intrinsic γ) :=
  measurable_common (m := automorphismLaw) (R := reading γ) (measurable_reading γ) fun _ _ => inferInstance

theorem ae_reading {γ : ℝ} {h : S04.DiskField} (hh : h ∈ essential γ) :
    ∀ᵐ g ∂automorphismLaw, reading γ g h = intrinsic γ h := by
  have H : ∃ ν : Measure ℂ, automorphismLaw.map (fun g => reading γ g h) = Measure.dirac ν := hh
  have e : intrinsic γ h = H.choose := by unfold intrinsic; exact dite_eq_left H
  rw [e]
  exact ae_common (measurable_reading1 γ h) (fun _ => inferInstance) H.choose_spec

theorem of_ae_reading {γ : ℝ} {h : S04.DiskField} {ν : Measure ℂ} (hh : ∀ᵐ g ∂automorphismLaw, reading γ g h = ν) :
    h ∈ essential γ ∧ intrinsic γ h = ν := by
  have H : ∃ ν : Measure ℂ, automorphismLaw.map (fun g => reading γ g h) = Measure.dirac ν := ⟨ν, map_eq_dirac hh⟩
  refine ⟨H, ?_⟩
  unfold intrinsic
  rw [dite_eq_left H]
  exact choose_eq hh H

theorem measurable_good (γ : ℝ) : MeasurableSet (good γ) := by
  obtain ⟨h1, h2⟩ := measurable_essential γ
  have e : good γ = essential γ ∩ ({h | intrinsic γ h univ < ⊤} ∩ {h | intrinsic γ h boundaryCircleᶜ = 0}) := by
    ext h
    exact and_congr Iff.rfl (and_congr (isFiniteMeasure_iff _) Iff.rfl)
  rw [e]
  exact h1.inter ((((Measure.measurable_coe MeasurableSet.univ).comp h2) measurableSet_Iio).inter
    (((Measure.measurable_coe meas_circle.compl).comp h2) (measurableSet_singleton 0)))

/-- The readings of the moved field are the moved readings of the field. -/
theorem reading_mul (γ : ℝ) (a g : DiskAut) (h : S04.DiskField) :
    reading γ g (autField γ a h) = (reading γ (autM a g) h).map (autInv a) := by
  unfold reading
  rw [autField_mul, Measure.map_map (measurable_autInv a) (measurable_autMap _)]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ z ∂chartFinite γ (autField γ (autM a g) h), z ∈ boundaryCircle := by
    rw [ae_iff]; exact chartFinite_off γ _
  filter_upwards [h1] with z hz
  have hz' : ‖z‖ ≤ 1 := le_of_eq hz
  rw [Function.comp_apply, autM_map a g hz', autInv_autMap a (autMap_le g hz')]

theorem good_move {γ : ℝ} {h : S04.DiskField} (hh : h ∈ good γ) (a : DiskAut) :
    autField γ a h ∈ good γ ∧ intrinsic γ (autField γ a h) = (intrinsic γ h).map (autInv a) := by
  obtain ⟨h1, h2, h3⟩ := hh
  have h4 : ∀ᵐ g ∂automorphismLaw, reading γ g (autField γ a h) = (intrinsic γ h).map (autInv a) := by
    filter_upwards [(qmp_left a).ae (ae_reading h1)] with g hg
    rw [reading_mul, hg]
  obtain ⟨h5, h6⟩ := of_ae_reading h4
  refine ⟨⟨h5, ?_, ?_⟩, h6⟩
  · rw [h6]; infer_instance
  · rw [h6, Measure.map_apply (measurable_autInv a) meas_circle.compl]
    have hs : autInv a ⁻¹' boundaryCircleᶜ ⊆ boundaryCircleᶜ := by
      intro z hz hc
      refine hz ?_
      show ‖autInv a z‖ = 1
      rw [autInv_eq]; exact autMap_circle _ hc
    exact measure_mono_null hs h3

/-! ### The statement's own good set -/

/-- Almost all readings are finite. -/
def finSet (γ : ℝ) : Set S04.DiskField := {h | ∀ᵐ g ∂automorphismLaw, diskChartBoundary γ (autField γ g h) univ < ⊤}

theorem measurable_finSet (γ : ℝ) : MeasurableSet (finSet γ) := by
  have h1 : Measurable fun p : DiskAut × S04.DiskField => diskChartBoundary γ (autField γ p.1 p.2) univ :=
    Measurable.comp (g := fun k => diskChartBoundary γ k univ) (f := fun p : DiskAut × S04.DiskField => autField γ p.1 p.2)
      ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_chartBoundary γ)) (measurable_autField γ)
  have h2 : MeasurableSet {p : S04.DiskField × DiskAut | ¬ diskChartBoundary γ (autField γ p.2 p.1) univ < ⊤} :=
    ((h1.comp measurable_swap) measurableSet_Iio).compl
  exact measurable_measure_prodMk_left (ν := automorphismLaw) h2 (measurableSet_singleton 0)

theorem finSet_move {γ : ℝ} {h : S04.DiskField} (hh : h ∈ finSet γ) (a : DiskAut) : autField γ a h ∈ finSet γ := by
  show ∀ᵐ g ∂automorphismLaw, _
  filter_upwards [(qmp_left a).ae hh] with g hg
  rw [autField_mul]; exact hg

theorem reading_raw {γ : ℝ} {g : DiskAut} {h : S04.DiskField} (hf : diskChartBoundary γ (autField γ g h) univ < ⊤) :
    reading γ g h = S04.reconstructedBoundary γ g h := by
  unfold reading S04.reconstructedBoundary
  rw [chartFinite_eq, ite_eq_left hf]

/-- The raw readings are a Borel function of the automorphism, for every field. -/
theorem measurable_raw {γ : ℝ} (hγ : γ ≤ 2) (h : S04.DiskField) : Measurable fun g => S04.reconstructedBoundary γ g h := by
  have hκ : Measurable fun g : DiskAut => halfLength γ (chg γ hWin S04.cayley (autField γ g h)) :=
    Measurable.comp (g := fun k => halfLength γ (chg γ hWin S04.cayley k)) (f := fun g : DiskAut => autField γ g h)
      ((measurable_halfLength γ).comp (MoT.measurable_chg γ conf_cayley))
      (Measurable.comp (g := fun p : DiskAut × S04.DiskField => autField γ p.1 p.2) (f := fun g : DiskAut => (g, h))
        (measurable_autField γ) (measurable_id.prodMk measurable_const))
  have h1 := measurable_map_local (I := {0}ᶜ) isOpen_compl_singleton hκ
    (fun g => fin_smul (initial_fin hγ {0}ᶜ _) ENNReal.ofReal_ne_top) (φ := fun (g : DiskAut) (x : ℝ) => autMap g (S04.cayley x))
    (Measurable.comp (g := fun q : DiskAut × ℂ => autMap q.1 q.2) (f := fun p : DiskAut × ℝ => (p.1, S04.cayley p.2))
      measurable_autMap2 (measurable_fst.prodMk (measurable_circleMap.comp measurable_snd)))
  convert h1 using 1
  funext g
  unfold S04.reconstructedBoundary diskChartBoundary
  rw [Measure.map_map (measurable_autMap g) measurable_circleMap]
  rfl

theorem value_eq {γ : ℝ} {h : S04.DiskField} {ν : Measure ℂ}
    (hh : ∀ᵐ g ∂automorphismLaw, S04.reconstructedBoundary γ g h = ν) :
    h ∈ S04.essentialBoundarySet γ automorphismLaw ∧ S04.intrinsicDiskBoundary γ h = ν := by
  have H : ∃ ν : Measure ℂ, automorphismLaw.map (fun g => S04.reconstructedBoundary γ g h) = Measure.dirac ν :=
    ⟨_, map_eq_dirac hh⟩
  refine ⟨H, ?_⟩
  unfold S04.intrinsicDiskBoundary S04.intrinsicBoundary
  rw [dite_eq_left H]
  exact choose_eq hh H

theorem intrinsic_to {γ : ℝ} (hγ : γ ≤ 2) {h : S04.DiskField} (hh : h ∈ S04.intrinsicGood γ) :
    (h ∈ good γ ∧ h ∈ finSet γ) ∧ S04.intrinsicDiskBoundary γ h = intrinsic γ h := by
  obtain ⟨H, h2, h3⟩ := hh
  have H' : ∃ ν : Measure ℂ, automorphismLaw.map (fun g => S04.reconstructedBoundary γ g h) = Measure.dirac ν := H
  have e : S04.intrinsicDiskBoundary γ h = H'.choose := by
    unfold S04.intrinsicDiskBoundary S04.intrinsicBoundary; exact dite_eq_left H'
  have hs : automorphismLaw.map (fun g => S04.reconstructedBoundary γ g h) =
      Measure.dirac (S04.intrinsicDiskBoundary γ h) := by rw [e]; exact H'.choose_spec
  have hf : h ∈ finSet γ := by
    show ∀ᵐ g ∂automorphismLaw, _
    filter_upwards [ae_value (measurable_raw hγ h) hs MeasurableSet.univ] with g hg
    unfold S04.reconstructedBoundary at hg
    rw [Measure.map_apply (measurable_autMap g) MeasurableSet.univ, preimage_univ] at hg
    rw [hg]; exact h2.measure_univ_lt_top
  have hr : (fun g => reading γ g h) =ᵐ[automorphismLaw] fun g => S04.reconstructedBoundary γ g h :=
    Filter.Eventually.mono hf fun g hg => reading_raw hg
  have h4 := ae_common (measurable_reading1 γ h) (fun _ => inferInstance) ((Measure.map_congr hr).trans hs)
  obtain ⟨h5, h6⟩ := of_ae_reading h4
  exact ⟨⟨⟨h5, by rw [h6]; exact h2, by rw [h6]; exact h3⟩, hf⟩, h6.symm⟩

theorem intrinsic_from {γ : ℝ} {h : S04.DiskField} (hh : h ∈ good γ) (hf : h ∈ finSet γ) :
    h ∈ S04.intrinsicGood γ ∧ S04.intrinsicDiskBoundary γ h = intrinsic γ h := by
  have h1 : ∀ᵐ g ∂automorphismLaw, S04.reconstructedBoundary γ g h = intrinsic γ h := by
    filter_upwards [ae_reading hh.1, hf] with g h2 h3
    rw [← reading_raw h3]; exact h2
  obtain ⟨h2, h3⟩ := value_eq h1
  exact ⟨⟨h2, by rw [h3]; exact hh.2.1, by rw [h3]; exact hh.2.2⟩, h3⟩

/-- The first two and the last clause of the statement for one parameter. -/
theorem intrinsic_clauses {γ : ℝ} (hγ : γ ≤ 2) :
    MeasurableSet (S04.intrinsicGood γ) ∧
    Measurable ((S04.intrinsicGood γ).indicator (S04.intrinsicDiskBoundary γ)) ∧
    ∀ h ∈ S04.intrinsicGood γ, ∀ g : DiskAut, autField γ g h ∈ S04.intrinsicGood γ ∧
      S04.intrinsicDiskBoundary γ (autField γ g h) = (S04.intrinsicDiskBoundary γ h).map (autInv g) := by
  have e : S04.intrinsicGood γ = good γ ∩ finSet γ :=
    subset_antisymm (fun h hh => (intrinsic_to hγ hh).1) fun h hh => (intrinsic_from hh.1 hh.2).1
  have hm : MeasurableSet (S04.intrinsicGood γ) := by rw [e]; exact (measurable_good γ).inter (measurable_finSet γ)
  refine ⟨hm, ?_, fun h hh g => ?_⟩
  · have e2 : (S04.intrinsicGood γ).indicator (S04.intrinsicDiskBoundary γ) = (S04.intrinsicGood γ).indicator (intrinsic γ) :=
      indicator_congr fun h hh => (intrinsic_to hγ hh).2
    rw [e2]; exact (measurable_essential γ).2.indicator hm
  · obtain ⟨⟨h1, h2⟩, h3⟩ := intrinsic_to hγ hh
    obtain ⟨h4, h5⟩ := good_move h1 g
    obtain ⟨h6, h7⟩ := intrinsic_from h4 (finSet_move h2 g)
    exact ⟨h6, by rw [h7, h5, h3]⟩

/-- The almost sure clause, from the equality of almost all readings with the reading in the given chart. -/
theorem good_of_ae {γ : ℝ} {h : S04.DiskField} (h0 : diskChartBoundary γ h univ < ⊤)
    (hh : ∀ᵐ g ∂automorphismLaw, S04.reconstructedBoundary γ g h = diskChartBoundary γ h) :
    h ∈ S04.intrinsicGood γ ∧ S04.intrinsicDiskBoundary γ h = diskChartBoundary γ h := by
  obtain ⟨h1, h2⟩ := value_eq hh
  exact ⟨⟨h1, by rw [h2]; exact ⟨h0⟩, by rw [h2]; exact chartBoundary_off γ h⟩, h2⟩

end CriticalFK.P88
