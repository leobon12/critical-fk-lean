import CriticalFK.P31HalfSums
import MoT.Pf.S02_B1b

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma leb_singleton (t : ℝ≥0) : MoT.Lev.leb {t} = 0 := by
  rw [MoT.Pf.S27_F1.leb_apply (measurableSet_singleton _)]
  refine measure_mono_null (t := {(t : ℝ)}) (fun x hx => ?_) Real.volume_singleton
  obtain ⟨h1, h2⟩ := hx
  rw [mem_preimage, mem_singleton_iff] at h1
  rw [mem_singleton_iff, ← h1, Real.coe_toNNReal x h2]

instance nullSingleton_leb : NullSingletonClass MoT.Lev.leb := ⟨leb_singleton⟩

lemma half_ae_marks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hκ : 0 < κ) (hr : 0 < r) (n : ℕ) :
    ∀ᵐ ω ∂P, ∃ (J : Set ℝ≥0) (m : ℝ≥0 → ℝ), J.Countable ∧
      (N ω).restrict (univ ×ˢ Ioi (cutoff n)) = MoT.Lev.markMeasure J m := by
  let a : ℝ≥0∞ := halfMeasure κ r (Ioi (cutoff n))
  have ha : a = ENNReal.ofReal (κ * cutoff n ^ (-r) / r) :=
    half_tail_mass hκ.le hr (cutoff_pos n)
  have hatop : a ≠ ⊤ := ha ▸ ENNReal.ofReal_ne_top
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact (ENNReal.ofReal_pos.mpr (div_pos
      (mul_pos hκ (Real.rpow_pos_of_pos (cutoff_pos n) _)) hr)).ne'
  have hfin : IsFiniteMeasure ((halfMeasure κ r).restrict (Ioi (cutoff n))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hatop.lt_top⟩
  let ν0 : Measure ℝ := a⁻¹ • (halfMeasure κ r).restrict (Ioi (cutoff n))
  have hprob : IsProbabilityMeasure ν0 := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ,
      show halfMeasure κ r (Ioi (cutoff n)) = a from rfl,
      smul_eq_mul, ENNReal.inv_mul_cancel ha0 hatop]⟩
  let μ : Measure ℝ≥0 := a.toNNReal • MoT.Lev.leb
  have hns : NullSingletonClass μ := ⟨fun t => by
    change (a.toNNReal • MoT.Lev.leb) {t} = 0
    rw [Measure.smul_apply, leb_singleton, smul_zero]⟩
  have hA : MeasurableSet (univ ×ˢ Ioi (cutoff n) : Set JumpSpace) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hint : (MoT.Lev.leb.prod (halfMeasure κ r)).restrict (univ ×ˢ Ioi (cutoff n)) =
      μ ⊗ₘ Kernel.const ℝ≥0 ν0 := by
    have he : (halfMeasure κ r).restrict (Ioi (cutoff n)) = a.toNNReal • ν0 := by
      dsimp [ν0]
      rw [ENNReal.smul_def, ENNReal.coe_toNNReal hatop, smul_smul,
        ENNReal.mul_inv_cancel ha0 hatop, one_smul]
    rw [← Measure.prod_restrict, Measure.restrict_univ, he, Measure.compProd_const]
    change MoT.Lev.leb.prod (a.toNNReal • ν0) = (a.toNNReal • MoT.Lev.leb).prod ν0
    rw [Measure.prod_smul_right, Measure.prod_smul_left]
  have he := MoT.POIA.isPoisson_restrict hN hA
  rw [hint] at he
  obtain ⟨J, m, -, -, hJ, -⟩ := MoT.Pf.S02_B1b.labels he
  filter_upwards [hJ] with ω hω
  exact ⟨J ω, fun v => m v ω, hω.1, hω.2⟩

end CriticalFK.P31
