import CriticalFK.P291Good
import CriticalFK.P88Canon

/-! Locality of a nonzero critical boundary measure, including fields for which
no global good-field event has yet been established. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P471
open S04 MoT.S03A2

theorem vague_eventually_ne_zero {I : Set ℝ} (hI : IsOpen I)
    {m : ℕ → Measure ℝ} {μ : Measure ℝ} (h : Vg I m μ) (hne : μ ≠ 0) :
    ∀ᶠ n in atTop, m n ≠ 0 := by
  have hex : ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧
      tsupport f ⊆ I ∧ ∫ x, f x ∂μ ≠ 0 := by
    by_contra! H
    apply hne
    apply Vg.unique hI (m := fun _ => μ)
      ⟨h.1, h.2.1, fun _ _ _ _ => tendsto_const_nhds⟩
    refine ⟨by simp, fun _ _ _ => by simp, fun f hf hs hi => ?_⟩
    simp only [H f hf hs hi, integral_zero_measure]
    exact tendsto_const_nhds
  obtain ⟨f, hf, hs, hi, hn⟩ := hex
  filter_upwards [(h.2.2 f hf hs hi).eventually (isOpen_compl_singleton.mem_nhds hn)] with n hn
  intro hz
  apply hn
  simp only [hz, integral_zero_measure, mem_singleton_iff]

theorem critical_spec_of_ne_zero {U : Window} {I : Set ℝ} {h : Fld U}
    (hn : boundaryCritical U I h ≠ 0) :
    BoundarySequenceLimit I P291.sq h (boundaryCritical U I h) := by
  have hex : ∃ μ, BoundarySequenceLimit I P291.sq h μ := by
    by_contra H
    apply hn
    exact dite_eq_right H
  unfold boundaryCritical
  change BoundarySequenceLimit I P291.sq h
    (if H : ∃ μ, BoundarySequenceLimit I P291.sq h μ then H.choose else 0)
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem critical_restrict_of_ne_zero {U : Window} {I J : Set ℝ}
    (hI : FlatEdge U I) (hJ : IsOpen J) (hIJ : I ⊆ J) {h : Fld U}
    (hn : boundaryCritical U J h ≠ 0) :
    boundaryCritical U I h = (boundaryCritical U J h).restrict I := by
  have H := critical_spec_of_ne_zero hn
  have hev := vague_eventually_ne_zero hJ H hn
  have he : ∀ᶠ n in atTop, boundaryBelow (P291.sq n) I h =
      (boundaryBelow (P291.sq n) J h).restrict I := by
    filter_upwards [hev] with n hn
    have hg : edgeLen (P291.sq n) J h ≠ 0 := by
      intro he
      apply hn
      simp only [boundaryBelow, he, smul_zero]
    have hl : QuantumZipper.IsVagueLimitOnR J (edgeSeq (P291.sq n) h)
        (edgeLen (P291.sq n) J h) := by
      have hex : ∃ μ, QuantumZipper.IsVagueLimitOnR J (edgeSeq (P291.sq n) h) μ := by
        by_contra hh
        apply hg
        exact dite_eq_right hh
      exact edgeLen_spec hex.choose_spec
    have hr := (S03A4.edge_restrict (W := U) le_rfl hI hIJ hl).2
    rw [Lib.N21_2.restrictField_self] at hr
    simp only [boundaryBelow, hr, Measure.restrict_smul]
  apply P291.crit_eq hI.1
  have hr := Vg.restrict H hI.1 hIJ
  refine ⟨hr.1, hr.2.1, fun f hf hs hi => ?_⟩
  apply (hr.2.2 f hf hs hi).congr'
  filter_upwards [he] with n hn
  rw [hn, integral_restrict_tsupport hi]

#print axioms critical_restrict_of_ne_zero

end CriticalFK.P471
