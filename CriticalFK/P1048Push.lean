import CriticalFK.P891Plan
import IGBlueprint.Lib.ExtYuTower
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! P1048, part 2: reading a measurable family of finite measures through a measurable family of maps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical

namespace CriticalFK.P1048

/-- Sections of a Borel relation, where the measure is finite. -/
theorem measurable_section {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X]
    {μ : Q → Measure X} (hμ : Measurable μ) {S : Set (Q × X)} (hS : MeasurableSet S) :
    Measurable fun q => if μ q univ < ⊤ then μ q {x | (q, x) ∈ S} else 0 := by
  have hm : Measurable fun q => μ q univ := (Measure.measurable_coe MeasurableSet.univ).comp hμ
  let κ : Kernel Q X := ⟨fun q => (1 + μ q univ)⁻¹ • μ q, by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (measurable_const.add hm).inv.mul ((Measure.measurable_coe hB).comp hμ)⟩
  have hκ q : κ q = (1 + μ q univ)⁻¹ • μ q := rfl
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun q => by
    rw [hκ, Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)⟩
  have h1 : Measurable fun q => κ q {x | (q, x) ∈ S} := Kernel.measurable_kernel_prodMk_left hS
  have h2 : Measurable fun q => if μ q univ < ⊤ then
      (1 + μ q univ) * κ q {x | (q, x) ∈ S} else 0 :=
    Measurable.ite (measurableSet_lt hm measurable_const)
      ((measurable_const.add hm).mul h1) measurable_const
  convert h2 using 1
  funext q
  split_ifs with h
  · rw [hκ, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel, one_mul]
    · exact (add_pos_of_pos_of_nonneg one_pos (zero_le)).ne'
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h.ne⟩
  · rfl

/-- Two finite pushed measures are equal on a Borel set of parameters. -/
theorem measurable_push_eq {Q : Type*} [MeasurableSpace Q] {μ ν : Q → Measure ℝ}
    (hμ : Measurable μ) (hν : Measurable ν) {f g : Q → ℝ → ℂ}
    (hf : Measurable fun p : Q × ℝ => f p.1 p.2) (hg : Measurable fun p : Q × ℝ => g p.1 p.2) :
    MeasurableSet {q | μ q univ < ⊤ ∧ ν q univ < ⊤ ∧ (μ q).map (f q) = (ν q).map (g q)} := by
  obtain ⟨C, hC, hpi, hgen⟩ := InteractingSLE.Exist.Param12.exists_countable_isPiSystem_generate ℂ
  have hCm : ∀ s ∈ C, MeasurableSet s := fun s hs =>
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have mu (ρ : Q → Measure ℝ) (hρ : Measurable ρ) : MeasurableSet {q | ρ q univ < ⊤} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hρ) measurable_const
  have sec (ρ : Q → Measure ℝ) (hρ : Measurable ρ) (k : Q → ℝ → ℂ)
      (hk : Measurable fun p : Q × ℝ => k p.1 p.2) (s : Set ℂ) (hs : MeasurableSet s) :
      Measurable fun q => if ρ q univ < ⊤ then ρ q {x | k q x ∈ s} else 0 :=
    measurable_section hρ (hk hs)
  have he : {q | μ q univ < ⊤ ∧ ν q univ < ⊤ ∧ (μ q).map (f q) = (ν q).map (g q)} =
      {q | μ q univ < ⊤} ∩ {q | ν q univ < ⊤} ∩ ⋂ s ∈ insert univ C,
        {q | (if μ q univ < ⊤ then μ q {x | f q x ∈ s} else 0) =
          if ν q univ < ⊤ then ν q {x | g q x ∈ s} else 0} := by
    ext q
    have mf : Measurable (f q) := hf.comp measurable_prodMk_left
    have mg : Measurable (g q) := hg.comp measurable_prodMk_left
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    simp only [h1, h2, ite_true]
    have app {s : Set ℂ} (hs : MeasurableSet s) : ((μ q).map (f q) s = (ν q).map (g q) s) ↔
        μ q {x | f q x ∈ s} = ν q {x | g q x ∈ s} := by
      rw [Measure.map_apply mf hs, Measure.map_apply mg hs]; rfl
    constructor
    · intro h s hs
      rw [← app, h]
      rcases hs with rfl | hs
      exacts [MeasurableSet.univ, hCm s hs]
    · intro h
      have : IsFiniteMeasure ((μ q).map (f q)) := ⟨by
        rw [Measure.map_apply mf MeasurableSet.univ]; exact h1⟩
      refine ext_of_generate_finite C hgen hpi (fun s hs => (app (hCm s hs)).2 (h s (Or.inr hs))) ?_
      exact (app MeasurableSet.univ).2 (h univ (Or.inl rfl))
  rw [he]
  refine ((mu μ hμ).inter (mu ν hν)).inter (MeasurableSet.biInter (hC.insert _) fun s hs => ?_)
  have ms : MeasurableSet s := by
    rcases hs with rfl | hs
    exacts [MeasurableSet.univ, hCm s hs]
  exact measurableSet_eq_fun (sec μ hμ f hf s ms) (sec ν hν g hg s ms)

end CriticalFK.P1048

#print axioms CriticalFK.P1048.measurable_push_eq
