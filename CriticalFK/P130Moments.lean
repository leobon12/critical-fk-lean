import CriticalFK.P130Field
import CriticalFK.S06StatementsBoundary
import CriticalFK.S04Statements4

/-! P130: all moments of the explicit access constant under the law of the disk (`S06.U4_10_moments`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P130
open CriticalFK.S04 CriticalFK.S06

/-- The oscillation around an integer, as a countable supremum. -/
theorem osc_eq {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) (hab : a < b) :
    sSup ((fun t => |f t - c|) '' Icc a b) = ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, |f q - c| := by
  have hg : Continuous fun t => |f t - c| := (hf.sub continuous_const).abs
  have hb : BddAbove ((fun t => |f t - c|) '' Icc a b) := (isCompact_Icc.image hg).bddAbove
  obtain ⟨q₀, h1, h2⟩ := exists_rat_btwn hab
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Icc a b} := ⟨⟨q₀, h1.le, h2.le⟩⟩
  have hb' : BddAbove (range fun q : {q : ℚ // (q : ℝ) ∈ Icc a b} => |f q - c|) :=
    hb.mono (by rintro _ ⟨q, rfl⟩; exact ⟨q, q.2, rfl⟩)
  refine le_antisymm (csSup_le ⟨_, ⟨q₀, ⟨h1.le, h2.le⟩, rfl⟩⟩ ?_) (ciSup_le fun q => le_csSup hb ⟨q, q.2, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  have hcl : IsClosed {t : ℝ | |f t - c| ≤ ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, |f q - c|} :=
    isClosed_le hg continuous_const
  have hsub : closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) ⊆
      {t : ℝ | |f t - c| ≤ ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, |f q - c|} := by
    refine hcl.closure_subset_iff.2 ?_
    rintro _ ⟨hq, q, rfl⟩
    exact le_ciSup hb' ⟨q, hq.1.le, hq.2.le⟩
  refine hsub ?_
  have h3 := (Rat.isDenseEmbedding_coe_real.dense : Dense (range ((↑) : ℚ → ℝ))).open_subset_closure_inter (isOpen_Ioo (a := a) (b := b))
  exact closure_minimal h3 isClosed_closure (closure_Ioo hab.ne ▸ ht)

theorem measurable_deficit (a t : ℝ) : Measurable fun w : TwoSided => radialDeficit a w t :=
  ((measurable_hat 2 a).comp (measurable_id.prodMk measurable_const)).neg

theorem hat_cont' (a : ℝ) : ∀ᵐ w ∂twoSided, Continuous (hat 2 a w) := by
  filter_upwards [S06O2.ae_goodTwo] with w hw
  exact (SRO3.hat_good zero_le_two a hw).1

theorem aem_factor (a d C : ℝ) {R : ℝ} (hR : 0 < R) (k : ℤ) :
    AEMeasurable (fun w => radialFactor a d C R w k) twoSided := by
  have h1 : AEMeasurable (fun w => radialOscillation a R w k) twoSided := by
    refine ⟨fun w => ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc ((k : ℝ) - R) (k + R)},
      |radialDeficit a w q - radialDeficit a w k|, ?_, ?_⟩
    · exact Measurable.iSup fun q => ((measurable_deficit a _).sub (measurable_deficit a _)).abs
    · filter_upwards [hat_cont' a] with w hw
      exact osc_eq (f := fun t => radialDeficit a w t) hw.neg _ _ _ (by linarith)
  unfold radialFactor
  exact (Real.measurable_exp.comp_aemeasurable
    (((measurable_deficit a k).const_mul (-d)).aemeasurable.add (h1.const_mul C))).ennreal_ofReal

end CriticalFK.P130
