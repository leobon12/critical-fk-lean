import CriticalFK.P224Energy
import CriticalFK.P224Markov
import IGBlueprint.Lib.N22_1CutCore

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open InteractingSLE.GFF IGBlueprint.Lib IGBlueprint.Lib.N25_2
open IGBlueprint.Lib.N30_2EnergyDistribution IGBlueprint.Lib.N30_2MultiplierRiesz

namespace CriticalFK.P224

/-- Local domain change with an ambient buffer. The observed open set
may meet the boundary of the domain. -/
theorem zero_local_equiv {U A B : Window} (hU : ZBAdmissible U)
    (hAU : A ≤ U) (hAc : IsCompact (closure (points A)))
    (hAB : closure (points A) ⊆ points B) :
    Equivalent ((gffLaw U (fun _ => 0)).map (restrictDist A))
      ((gffLaw (U ⊓ B) (fun _ => 0)).map (restrictDist A)) := by
  let W := U ⊓ B
  have hWU : W ≤ U := inf_le_left
  have hW : ZBAdmissible W := zbAdmissible_mono hWU hU
  have hAW : A ≤ W := fun z hz => ⟨hAU hz, hAB (subset_closure hz)⟩
  let μ := gffLaw U (fun _ => 0)
  let ν := gffLaw W (fun _ => 0)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_gffLaw hW locallyIntegrableOn_zero
  change Equivalent (μ.map (restrictDist A)) (ν.map (restrictDist A))
  rcases (points A).eq_empty_or_nonempty with hAe | hAne
  · have h₁ : (restrictDist A : Fld U → Fld A) = fun _ => 0 :=
      funext fun T => distOn_eq_zero_of_eq_empty hAe _
    have h₂ : (restrictDist A : Fld W → Fld A) = fun _ => 0 :=
      funext fun T => distOn_eq_zero_of_eq_empty hAe _
    rw [h₁, h₂]
    simp only [Measure.map_const, measure_univ, one_smul]
    exact equivalent_refl _
  have hWne := hAne.mono hAW
  obtain ⟨ψ, hψ, hψK, hψB, hψ1⟩ := InteractingSLE.GFF.exists_cutoff hAc B.isOpen hAB
  obtain ⟨C, hC⟩ := (hψK.isCompact_range hψ.continuous).isBounded.exists_norm_le
  have hψC (z) : |ψ z| ≤ C := by simpa only [Real.norm_eq_abs] using hC (ψ z) (mem_range_self z)
  have hC0 : 0 ≤ C := (abs_nonneg (ψ 0)).trans (hψC 0)
  obtain ⟨G, hG, hGdec⟩ := exists_markovMap hWU hU
  have hh := isZeroBoundaryGFF_gffLaw_zero hU
  have hd := hGdec hh
  let H := fun T : Fld U => T - G T
  have hH : Measurable H := measurable_distOn_iff.mpr fun φ =>
    (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hG)
  let R : Fld U → Fld A := fun T => restrictDist A (restrictDist W T)
  have hR : Measurable R := (measurable_restrictDist A).comp (measurable_restrictDist W)
  let X := fun T => R (G T)
  let Y := fun T => R (H T)
  have hX : Measurable X := hR.comp hG
  have hY : Measurable Y := hR.comp hH
  have eX : μ.map X = ν.map (restrictDist A) := by
    change μ.map ((restrictDist A) ∘ (fun T => restrictDist W (G T))) = _
    have hm : Measurable (fun T => restrictDist W (G T)) :=
      (measurable_restrictDist W).comp hG
    have he : μ.map (fun T => restrictDist W (G T)) = ν :=
      map_eq_gffLaw_zero hW hd.isZeroBoundaryGFF
    rw [← Measure.map_map (measurable_restrictDist A) hm, he]
  have eXY : μ.map (fun T => X T + Y T) = μ.map (restrictDist A) := by
    congr 1
    funext T
    dsimp [X, Y, R, H]
    rw [← N25_2.restrictDist_add, ← N25_2.restrictDist_add,
      show G T + (T - G T) = T by abel,
      N25_2.restrictDist_restrictDist hAW hWU]
  haveI : MeasurableAdd₂ (Fld A) := measurableAdd₂_fld
  rw [← eXY, ← eX]
  refine equivalent_add_indep hX hY (hd.indepFun.comp hR hR) ?_
  have he := CutoffMarkovEnergy_of (Fld U) μ inferInstance U B hU hWne
    id G hh hd ψ hψ hψB (hψK.fderiv (𝕜 := ℝ)) C hC0 hψC
  filter_upwards [he] with T ⟨v, hv⟩
  have eY : Y T = restrictDist A (energyDist hWne hW v) := by
    apply fld_ext
    intro φ
    dsimp only [Y, R, H]
    change restrictDist W (T - G T) (testIncl A W φ) =
      ⟪testVector (testIncl A W φ), v⟫
    rw [hv]
    congr 1
    ext z
    change (testIncl A W φ) z = ψ z * (testIncl A W φ) z
    rw [coe_testIncl hAW]
    by_cases hz : z ∈ closure (points A)
    · rw [hψ1 hz]
      simp
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (subset_closure (φ.tsupport_subset h)))]
      simp
  rw [eY, eX, Measure.map_map (measurable_add_fld _) (measurable_restrictDist A)]
  have ec : (fun x : Fld W => restrictDist A x + restrictDist A (energyDist hWne hW v)) =
      (restrictDist A) ∘ (· + energyDist hWne hW v) := by
    funext x
    exact (N25_2.restrictDist_add _ _).symm
  rw [show (fun x => x + restrictDist A (energyDist hWne hW v)) ∘ restrictDist A =
      (restrictDist A) ∘ (· + energyDist hWne hW v) from ec,
    ← Measure.map_map (measurable_restrictDist A) (measurable_add_fld _)]
  have hcm := equivalent_shift_energy hW hWne (isZeroBoundaryGFF_gffLaw_zero hW) v
  rw [Measure.map_id] at hcm
  exact equivalent_map (measurable_restrictDist A) hcm

#print axioms zero_local_equiv

end CriticalFK.P224
