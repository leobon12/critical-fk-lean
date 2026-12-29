import CriticalFK.P474GeneralCharts
import CriticalFK.P474RegionFields
import MoT.S03F4D

/-! Constant-map fallbacks and measurable fields on component charts. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

theorem not_pullAdd_const {U V : Window} (hV : (points V).Nonempty)
    (a : ℂ) (g : ℂ → ℝ) (h : Fld U) (k : Fld V) :
    ¬ PullAdd (fun _ => a) g h k := by
  intro hk
  obtain ⟨φ, hφ⟩ := MoT.S03F4.exists_unit hV
  obtain ⟨ψ, -, he, -⟩ := hk φ
  have hz (z : ℂ) : φ z = 0 := by
    by_cases hv : z ∈ points V
    · simpa only [deriv_const, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        using (he z hv).symm
    · exact MoT.S03F1.test_off φ hv
  simp only [hz, integral_zero] at hφ
  exact zero_ne_one hφ

theorem pullAdd_const {U V : Window} (hV : (points V).Nonempty)
    (a : ℂ) (g : ℂ → ℝ) (h : Fld U) :
    pullAdd V (fun _ => a) g h = Classical.epsilon (fun _ : Fld V => False) := by
  unfold pullAdd
  congr 1
  funext k
  exact propext (iff_false_intro (not_pullAdd_const hV a g h k))

theorem pulledDisk_zero (γ : ℝ) (d : S04.DiskState) :
    pulledDisk γ d (fun _ => 0) = S04.diskState γ
      (Classical.epsilon (fun _ : Fld quantumStrip => False)) := by
  unfold pulledDisk chg
  congr 1
  apply pullAdd_const
  exact ⟨Complex.I, by
    apply MoT.S06O2.mem_strip.2
    simp only [Complex.I_im]
    exact ⟨one_pos, lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three⟩⟩

namespace ComponentSamples
variable {X : Type} [MeasurableSpace X] (V : ComponentSamples X)

theorem pulledDisk_meas (γ : ℝ) {d : X → S04.DiskState} (hd : Measurable d) :
    Measurable fun x => pulledDisk γ (d x) (componentChart (points (V.region x))) := by
  have hp := V.regularRegions.pulledDisk_meas γ (hd.comp measurable_subtype_coe)
  have hn : Measurable fun x : {x | ¬ V.regular x} =>
      pulledDisk γ (d x) (componentChart (points (V.region x))) := by
    convert (measurable_const (a := S04.diskState γ
      (Classical.epsilon (fun _ : Fld quantumStrip => False)))) using 1
    funext x
    rw [V.chart_zero x.property, pulledDisk_zero]
  exact measurable_of_restrict_of_restrict_compl V.regular_meas hp hn

end ComponentSamples
end CriticalFK.P474
