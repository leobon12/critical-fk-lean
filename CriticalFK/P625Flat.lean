import CriticalFK.P468BoundaryLaw
import CriticalFK.P223Length

/-! P625: critical boundary length under an onto flat-edge chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P625

/-- Continuity on a measurable set carrying the measure suffices for a pushforward. -/
theorem aem_supported {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {μ : Measure X} {A : Set X} (mA : MeasurableSet A)
    (hA : μ Aᶜ = 0) {f : X → Y} (hf : ContinuousOn f A) : AEMeasurable f μ := by
  have he : μ.restrict A = μ := Measure.restrict_eq_self_of_ae_mem
    (by simpa using measure_eq_zero_iff_ae_notMem.1 hA)
  simpa only [he] using (hf.aemeasurable (μ := μ) mA)

/-- An onto boundary chart pushes the chosen critical measure to the target measure. -/
theorem critical_map {U V : Window} {I J : Set ℝ} {ψ : ℂ → ℂ} {g : ℝ → ℝ}
    (hJ : FlatEdge U J) {h : Fld U} (H : P291.CG J h)
    (hψ : EdgeChart ψ V U I J g) (hs : g '' I = J) :
    (S04.boundaryCritical V I (chg 2 V ψ h)).map g =
      S04.boundaryCritical U J h := by
  obtain ⟨hG, hc⟩ := P291.cg_chart hJ H hψ
  have hI := hψ.2.1.1
  have h0 := (hG.spec hI).1
  have hg := S03A4.edge_cont hJ hψ
  have mg := aem_supported hI.measurableSet h0 hg
  apply Measure.ext
  intro B mB
  rw [Measure.map_apply_of_aemeasurable mg mB]
  calc
    _ = S04.boundaryCritical V I (chg 2 V ψ h) (g ⁻¹' B ∩ I) :=
      (measure_inter_conull h0).symm
    _ = S04.boundaryCritical U J h (g '' (g ⁻¹' B ∩ I)) :=
      hc _ inter_subset_right (by
        have hm := (hg.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hI.measurableSet) mB
        have he : g ⁻¹' B ∩ I = (I.piecewise g (fun _ => 0)) ⁻¹' B ∩ I := by
          ext x; by_cases hx : x ∈ I <;> simp [hx]
        rw [he]
        exact hm.inter hI.measurableSet)
    _ = S04.boundaryCritical U J h (B ∩ J) := by
      congr 1
      rw [image_preimage_inter, hs]
    _ = S04.boundaryCritical U J h B :=
      measure_inter_conull (H.spec hJ.1).1

/-- A disk-valued chart whose edge covers the circle minus 1. -/
theorem circle_edge {U : Window} {I : Set ℝ} {f : ℂ → ℂ}
    (hI : FlatEdge U I) (hf : Conf f U dWin)
    (hc : ∀ x ∈ I, ContinuousWithinAt f (points U) (x : ℂ))
    (hb : ∀ x ∈ I, ‖f (x : ℂ)‖ = 1 ∧ f (x : ℂ) ≠ 1) :
    EdgeChart (S04.uncayley ∘ f) U hWin I univ
      (fun x => (S04.uncayley (f x)).re) := by
  refine ⟨P88.conf_uncayley.comp hf, hI, fun x hx => ⟨mem_univ _, ?_⟩⟩
  rw [P223.unc_real (hb x hx).2 (hb x hx).1]
  exact ((P223.unc_cont (hb x hx).2).comp_continuousWithinAt (hc x hx)).tendsto

/-- The critical length in such a chart, transported to the circle. -/
theorem circle_map {U : Window} {I : Set ℝ} {f : ℂ → ℂ}
    (hI : FlatEdge U I) (hf : Conf f U dWin)
    (hc : ∀ x ∈ I, ContinuousWithinAt f (points U) (x : ℂ))
    (hb : ∀ x ∈ I, ‖f (x : ℂ)‖ = 1 ∧ f (x : ℂ) ≠ 1)
    (hs : (fun x : ℝ => f x) '' I = S04.boundaryCircle \ {1})
    {h : HField} (H : P291.CG univ h) :
    (S04.boundaryCritical U I (chg 2 U (S04.uncayley ∘ f) h)).map
      (fun x : ℝ => f x) =
      (S04.boundaryCritical hWin univ h).map (fun x : ℝ => S04.cayley x) := by
  let g : ℝ → ℝ := fun x => (S04.uncayley (f x)).re
  have hψ := circle_edge hI hf hc hb
  have hg : g '' I = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : S04.cayley (y : ℂ) ∈ S04.boundaryCircle \ {1} :=
      ⟨P88.cayley_real y, P88.cayley_ne_one y⟩
    rw [← hs] at hy
    obtain ⟨x, hx, he⟩ := hy
    refine ⟨x, hx, ?_⟩
    dsimp [g]
    change f (x : ℂ) = S04.cayley (y : ℂ) at he
    rw [he, P88.uncayley_cayley (by simp), Complex.ofReal_re]
  have hm := critical_map (P88.flat_half isOpen_univ) H hψ hg
  rw [← hm]
  have hG := (P291.cg_chart (P88.flat_half isOpen_univ) H hψ).1
  have mg := aem_supported hI.1.measurableSet (hG.spec hI.1).1
    (S03A4.edge_cont (P88.flat_half isOpen_univ) hψ)
  rw [AEMeasurable.map_map_of_aemeasurable P88.measurable_circleMap.aemeasurable mg]
  apply Measure.map_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hG.spec hI.1).1] with x hx
  have hx : x ∈ I := not_not.1 hx
  exact (congrArg S04.cayley (P223.unc_real (hb x hx).2 (hb x hx).1)).trans
    (P88.cayley_uncayley (hb x hx).2) |>.symm

#print axioms critical_map
#print axioms circle_map
end CriticalFK.P625
