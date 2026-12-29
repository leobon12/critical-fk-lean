import CriticalFK.P612TranslateMeasure

/-! P612: translation covariance at the critical parameter. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P612
open MoT.S03A2 S04

theorem chg_translate_parameter {U : Window} (γ δ c : ℝ) (h : Fld U) :
    chg γ (translatedWindow U c) (fun z : ℂ => z + c) h =
      chg δ (translatedWindow U c) (fun z : ℂ => z + c) h := by
  unfold chg
  rw [corr_translate γ c, corr_translate δ c]

theorem boundaryBelow_translate {U : Window} (γ c : ℝ) (h : Fld U)
    {I : Set ℝ} (hI : IsOpen I) :
    (boundaryBelow γ ((fun x : ℝ => x + c) ⁻¹' I)
      (chg 2 (translatedWindow U c) (fun z : ℂ => z + c) h)).map
        (fun x : ℝ => x + c) = boundaryBelow γ I h := by
  rw [chg_translate_parameter 2 γ c h]
  simp only [boundaryBelow]
  rw [Measure.map_smul _ (by fun_prop), edgeLen_translate γ c h hI]

theorem boundaryCritical_translate {U : Window} (c : ℝ) (h : Fld U)
    {I : Set ℝ} (hI : IsOpen I) :
    (boundaryCritical (translatedWindow U c) ((fun x : ℝ => x + c) ⁻¹' I)
      (chg 2 (translatedWindow U c) (fun z : ℂ => z + c) h)).map
        (fun x : ℝ => x + c) = boundaryCritical U I h := by
  let e := Homeomorph.addRight c
  let k := chg 2 (translatedWindow U c) (fun z : ℂ => z + c) h
  have he (n : ℕ) : (boundaryBelow (P291.sq n) (e ⁻¹' I) k).map e =
      boundaryBelow (P291.sq n) I h := boundaryBelow_translate _ c h hI
  have hi : IsOpen (e ⁻¹' I) := hI.preimage e.continuous
  have fw {μ : Measure ℝ} (H : BoundarySequenceLimit (e ⁻¹' I) P291.sq k μ) :
      BoundarySequenceLimit I P291.sq h (μ.map e) := by
    change Vg I (fun n => boundaryBelow (P291.sq n) I h) (μ.map e)
    have H' := vague_homeomorph H e
    simpa only [preimage_preimage, Function.comp_def, e.apply_symm_apply,
      preimage_id', he] using H'
  have bw {μ : Measure ℝ} (H : BoundarySequenceLimit I P291.sq h μ) :
      BoundarySequenceLimit (e ⁻¹' I) P291.sq k (μ.map e.symm) := by
    change Vg (e ⁻¹' I) (fun n => boundaryBelow (P291.sq n) (e ⁻¹' I) k) (μ.map e.symm)
    have H' := vague_homeomorph H e.symm
    have hh (n : ℕ) : (boundaryBelow (P291.sq n) I h).map e.symm =
        boundaryBelow (P291.sq n) (e ⁻¹' I) k := by
      rw [← he, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
      simp
    simpa only [Homeomorph.symm_symm, hh] using H'
  by_cases H : ∃ μ, BoundarySequenceLimit I P291.sq h μ
  · have hk := bw H.choose_spec
    have hke := P291.crit_eq hi hk
    rw [← hke] at hk
    exact (P291.crit_eq hI (fw hk)).symm
  · have Hk : ¬ ∃ μ, BoundarySequenceLimit (e ⁻¹' I) P291.sq k μ :=
      fun Hk => H ⟨_, fw Hk.choose_spec⟩
    change (boundaryCritical _ (e ⁻¹' I) k).map e = boundaryCritical U I h
    change (if H : ∃ μ, BoundarySequenceLimit (e ⁻¹' I) P291.sq k μ then H.choose else 0).map e =
      if H : ∃ μ, BoundarySequenceLimit I P291.sq h μ then H.choose else 0
    simp only [H, Hk, dite_false, Measure.map_zero]

end CriticalFK.P612
